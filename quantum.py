"""Квантовая механика как линейная алгебра: состояние — вектор в C^N, гамильтониан — эрмитова матрица.

Любая задача, от кубита до частицы в потенциале, решается одним классом System: диагонализация даёт
стационарные состояния, а эволюция лишь вращает фазы в собственном базисе, поэтому она обратима.

Единицы: ħ = 1, масса = 1.
"""
from dataclasses import dataclass
from functools import cached_property

import numpy as np
from scipy.linalg import fractional_matrix_power
from scipy.sparse import diags, eye, kron
from scipy.sparse.linalg import expm_multiply

PAULI = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])


def normalized(amplitudes):
    return amplitudes / np.linalg.norm(amplitudes)


@dataclass(frozen=True)
class System:
    """Уравнение Шрёдингера i ∂ψ/∂t = Hψ с не зависящим от времени H."""
    hamiltonian: np.ndarray

    @cached_property
    def eigensystem(self):
        """(energies, eigenvectors): H = V · diag(E) · V†, собственные векторы лежат в столбцах V.

        Фаза собственного вектора физически произвольна; берём ту, при которой его последняя заметная
        компонента положительна, — для осциллятора это обычный знак полиномов Эрмита.
        """
        energies, vectors = np.linalg.eigh(self.hamiltonian)
        noticeable = np.abs(vectors) > 0.1 * np.abs(vectors).max(axis=0)
        last = len(vectors) - 1 - np.argmax(noticeable[::-1], axis=0)
        reference = vectors[last, np.arange(len(vectors))]
        return energies, vectors * (reference.conj() / np.abs(reference))

    @property
    def energies(self):
        return self.eigensystem[0]

    @property
    def eigenvectors(self):
        return self.eigensystem[1]

    def coordinates(self, state):
        """Проекции ⟨n|ψ⟩ на собственные векторы — координаты состояния в энергетическом базисе."""
        return self.eigenvectors.conj().T @ state

    def evolve(self, state, times):
        """ψ(t) = V · exp(−iEt) · V† ψ(0); строка результата — состояние в один момент времени."""
        phases = np.exp(-1j * np.outer(times, self.energies))
        return (phases * self.coordinates(state)) @ self.eigenvectors.T


@dataclass(frozen=True)
class Line:
    """Отрезок оси x, на котором функция ψ(x) становится вектором амплитуд √dx·ψ(xᵢ)."""
    start: float
    stop: float
    count: int

    @cached_property
    def positions(self):
        return np.linspace(self.start, self.stop, self.count)

    @property
    def spacing(self):
        return (self.stop - self.start) / (self.count - 1)

    def particle(self, potential):
        """H = p²/2 + V(x) в базисе sinc-DVR (Colbert, Miller 1992): для гладких V точность экспоненциальная."""
        index = np.arange(self.count)
        offset = index[:, None] - index
        distance_squared = np.where(offset == 0, 1, offset**2)
        kinetic = np.where(offset == 0, np.pi**2 / 3, 2 / distance_squared) * (-1.0) ** offset
        return System(kinetic / (2 * self.spacing**2) + np.diag(potential(self.positions)))

    def wave_packet(self, center, width, momentum):
        """Гауссов пакет; width — стандартное отклонение |ψ|² по x."""
        x = self.positions
        return normalized(np.exp(-((x - center) / (2 * width)) ** 2 + 1j * momentum * x))

    def derivative(self, states):
        """d/dx через преобразование Фурье; верно, пока у краёв отрезка функция равна нулю."""
        turning = 2j * np.pi * np.fft.fftfreq(self.count, self.spacing)
        return np.fft.ifft(turning * np.fft.fft(states))

    def current(self, states):
        """Поток вероятности |ψ|²·(градиент фазы) = Im(ψ* ∂ψ/∂x)."""
        return np.imag(np.conj(states) * self.derivative(states))

    def wave_function(self, state):
        """Обратно от вектора амплитуд к ψ(x)."""
        return state / np.sqrt(self.spacing)


def smooth_basis(positions, dimension):
    """Гладкая кривая e(s) из единичных векторов в пространстве нечётной размерности; строка — e(s) для одного s.

    Координаты берутся в базисе Фурье 1, √2·cos ks, √2·sin ks. В точках ring_positions(dimension) векторы
    e(s) взаимно ортогональны, то есть кривая проходит через весь ортобазис. Проекция ⟨e(s)|ψ⟩ = ψ(s)/√N.
    """
    waves = np.outer(positions, np.arange(1, dimension // 2 + 1))
    pairs = np.sqrt(2) * np.stack([np.cos(waves), np.sin(waves)], axis=2).reshape(len(positions), -1)
    return np.hstack([np.ones((len(positions), 1)), pairs]) / np.sqrt(dimension)


def ring_positions(count):
    return 2 * np.pi * np.arange(count) / count


def harmonic(x):
    return x**2 / 2


def double_well(x):
    return (x**2 - 4) ** 2 / 8


def smooth_barrier(height):
    """Барьер V = height / cosh²(x): прохождение через него известно точно (barrier_transmission)."""
    return lambda x: height / np.cosh(x) ** 2


def barrier_transmission(height, momentum):
    """Точная вероятность туннелирования плоской волны (Ландау, Лифшиц III, §25); верна при 8·height > 1."""
    incoming = np.sinh(np.pi * momentum) ** 2
    return incoming / (incoming + np.cosh(np.pi / 2 * np.sqrt(8 * height - 1)) ** 2)


def shadow_coordinates(overlaps, dimension):
    """Координаты векторов в dimension самых заметных направлениях по одним лишь перекрытиям ⟨ψᵢ|ψⱼ⟩.

    Комплексное пространство берётся как вещественное двойной размерности; центр сферы остаётся в нуле.
    """
    shares, directions = np.linalg.eigh(overlaps.real)
    return directions[:, ::-1][:, :dimension] * np.sqrt(np.maximum(shares[::-1][:dimension], 0))


def driven_qubit(detuning, drive):
    """Кубит в поле: вектор Блоха вращается вокруг оси (drive, 0, detuning)."""
    return System((drive * PAULI[0] + detuning * PAULI[2]) / 2)


def chain(length, energy, hopping):
    """Цепочка мест с одинаковой энергией, между соседями частица перескакивает с амплитудой hopping."""
    neighbours = np.eye(length, k=1) + np.eye(length, k=-1)
    return System(energy * np.eye(length) + hopping * neighbours)


# поляризации двух фотонов каскада J = 0 → 1 → 0, летящих в разные стороны: (|↔↔⟩ + |↕↕⟩)/√2
PHOTON_PAIR = np.array([1, 0, 0, 1]) / np.sqrt(2)


def density(state):
    """Матрица плотности |ψ⟩⟨ψ|: на диагонали вероятности, вне её разности фаз; общая фаза сокращается."""
    return np.outer(state, state.conj())


def without_phases(rho):
    """Те же вероятности, но разности фаз стёрты: обычная случайность, как у монет."""
    return np.diag(np.diag(rho))


def first_particle(rho):
    """Матрица плотности частицы A, если про B (кубит) забыть."""
    side = len(rho) // 2
    return np.einsum("abcb->ac", rho.reshape(side, 2, side, 2))


def shannon(chances):
    """Сколько бит неизвестно, если даны вероятности исходов."""
    possible = chances[chances > 1e-12]
    return -np.sum(possible * np.log2(possible))


def von_neumann(rho):
    """Тот же Шеннон, но в осях, где вне диагонали пусто: наименьший из всех осей."""
    return shannon(np.linalg.eigvalsh(rho))


def through_polarizers(pair, first_angle, second_angle):
    """Амплитуды исходов (++, +−, −+, −−) пары фотонов; «+» — фотон прошёл свой поляризатор."""
    turns = [np.array([[np.cos(angle), np.sin(angle)], [-np.sin(angle), np.cos(angle)]])
             for angle in (first_angle, second_angle)]
    return np.kron(*turns) @ pair


def linked_pair(positions, link):
    """ψ(b, a) двух частиц на прямой; link от 0 (независимы) до 1 (всегда рядом)."""
    a, b = np.meshgrid(positions, positions)
    return normalized(np.exp(-(a**2 + b**2 - 2 * link * a * b) / 4))


def clock_monitor(system, start, period, readings):
    """Неподвижное целое Пейджа — Вуттерса Σ |t⟩|ψ(t)⟩: строка — показание часов, столбец — место частицы.

    Энергия отсчитана от основного состояния: тогда у осциллятора за период фаза возвращается точно.
    """
    times = np.arange(readings) * period / readings
    return normalized(system.evolve(start, times) * np.exp(1j * system.energies[0] * times)[:, None])


def pixel_ring(count, weak):
    """Кольцо пикселей, где электроны прыгают к соседям; каждая вторая связь ослаблена до weak (1 — все равны)."""
    bonds = np.where(np.arange(count) % 2 == 0, 1, weak)
    hops = np.diag(bonds).astype(float) @ np.roll(np.eye(count), 1, axis=1)
    return System(-(hops + hops.T))


def piece_entanglement(ring, lengths):
    """Запутанность куска кольца с остальным, в битах: основное состояние, занята половина уровней.

    Для невзаимодействующих электронов хватает матрицы корреляций (Peschel 2003): каждое её собственное
    число внутри куска — вероятность, что соответствующая волна занята.
    """
    occupied = ring.eigenvectors[:, :len(ring.hamiltonian) // 2]
    correlations = occupied @ occupied.conj().T
    filled = [np.linalg.eigvalsh(correlations[:length, :length]) for length in lengths]
    return np.array([shannon(chances) + shannon(1 - chances) for chances in filled])


def arc_bits(count, lengths):
    """Длина кратчайшей дуги в искривлённом круге (Рю — Такаянаги), в битах запутанности.

    Длина даёт логарифм; постоянная 0.4950 — точная для этой цепочки (Jin, Korepin 2004), не подгонка.
    """
    return (np.log(2 * count / np.pi * np.sin(np.pi * lengths / count)) / 3 + 0.4950179) / np.log(2)


def three_part_cube(a, b, c):
    """Куб чисел трёх частей по три состояния: клетка (i, j, k), где k — номер слоя."""
    layers = np.array([[0, 2, 1], [2, 1, 0], [1, 0, 2]])
    numbers = np.array([[a, b, c], [c, a, b], [b, c, a]], dtype=float)
    return numbers[:, :, None] * np.eye(3)[layers]


def layer_determinant(cube, weights):
    """Определитель смеси слоёв с весами (x, y, z); его нули — кубическая кривая, портрет запутанности трёх."""
    return np.linalg.det(np.einsum("ijk,k...->...ij", cube, weights))


def real_table(openness, first_turn=np.pi / 5, second_turn=np.pi / 9):
    """Вещественная таблица 2×2 длины 1 с диагональю (cos, sin); openness: 0 — независимы, π/4 — пара Белла."""
    turns = [np.array([[np.cos(turn), -np.sin(turn)], [np.sin(turn), np.cos(turn)]])
             for turn in (first_turn, second_turn)]
    return turns[0] @ np.diag([np.cos(openness), np.sin(openness)]) @ turns[1]


def spin_turn(angle):
    """Поворот спина 1/2 вокруг оси z: в показателе половина угла, поэтому 360° дают −1."""
    return np.diag(np.exp([-0.5j * angle, 0.5j * angle]))


def cube_turn(turn):
    """Обычный поворот 3×3, который делает та же таблица: X ↦ U·X·U†. Знак U здесь сокращается."""
    return np.einsum("iab,bc,jcd,da->ij", PAULI, turn, PAULI, turn.conj().T).real / 2


def pixel_track(system, state, pixel, times):
    """Дорожка одного пикселя c(t): сумма нот, высота ноты — энергия. Неслышные ноты пропускаем."""
    loudness = system.coordinates(state) * system.eigenvectors[pixel]
    heard = np.abs(loudness) > 1e-14
    return np.exp(-1j * np.outer(times, system.energies[heard])) @ loudness[heard]


def events_seen(speed, positions, time):
    """События (x, t), которые летящий со скоростью speed относит к моменту time; скорость света 1."""
    stretch = 1 / np.sqrt(1 - speed**2)
    return stretch * (positions + speed * time), stretch * (time + speed * positions)


def comparison_rules(flux):
    """Правила сравнения соседних пикселей (вправо, вверх), при которых обход клетки даёт угол flux."""
    rows, columns = flux.shape
    collected = np.hstack([np.zeros((rows, 1)), np.cumsum(flux, axis=1)])
    return np.ones((rows + 1, columns), dtype=complex), np.exp(1j * collected)


def repaint(across, up, colours):
    """Те же правила после перекраски: каждый пиксель повернул свой круг цветов на свой угол."""
    return (colours[:, :-1] * across * colours[:, 1:].conj(), colours[:-1] * up * colours[1:].conj())


def loops(across, up):
    """Обход каждой клетки: вправо, вверх, влево, вниз. Не 1 — внутри клетки есть магнитное поле."""
    return across[:-1] * up[:, 1:] * across[1:].conj() * up[:, :-1].conj()


def two_ways_around(flux, depth=150, width=121, wall=40, screen=92, momentum=0.9):
    """Волна идёт сквозь две щели, а поле flux заперто внутри стенки между ними.

    Прыжки по сетке; стенка — вырезанные клетки, поэтому там, где есть поле, волна точно равна нулю.
    Возвращает снимок волны (глубина × ширина) и сколько вероятности побывало в каждой точке экрана.
    """
    middle = width // 2
    along, across = [values.ravel() for values in np.meshgrid(np.arange(depth), np.arange(width), indexing="ij")]
    slits = np.abs(np.abs(across - middle) - 7) <= 1
    free = (np.abs(along - wall) > 1) | slits
    # поле в одной клетке: правило сравнения сбито на flux на всех рёбрах сквозь стенку по одну сторону от неё
    turned = np.where((along[:-width] == wall) & (across[:-width] > middle), np.exp(-1j * flux), 1)
    # turned стоит над диагональю: прыжок из глубины wall + 1 обратно в wall
    forward = diags(turned, width)
    sideways = kron(eye(depth), diags(np.ones(width - 1), 1))
    keep = diags(free.astype(float))
    hamiltonian = -keep @ (forward + forward.conj().T + sideways + sideways.T) @ keep
    # вся волна вначале перед стенкой: за неё можно попасть только через щели
    start = normalized((along < wall - 1) * np.exp(-((along - 19) / 9) ** 2 - ((across - middle) / 16) ** 2 + 1j * momentum * along))
    film = expm_multiply(-1j * hamiltonian.tocsr(), start, start=0, stop=64, num=65)
    film = film.reshape(-1, depth, width)
    return film[48], np.sum(np.abs(film[:, screen]) ** 2, axis=0)


def linked_hypercube(turns, link):
    """Числа в вершинах гиперкуба: частицы стоят по кругу, соседи в состоянии 1 докручивают цвет на link.

    turns — на сколько каждая частица сама крутит цвет при щелчке 0 → 1; все вершины одинаково яркие.
    """
    corners = np.indices((2,) * len(turns))
    together = np.sum(corners * np.roll(corners, 1, axis=0), axis=0)
    return normalized(np.exp(1j * (np.tensordot(turns, corners, axes=1) + link * together)))


def turn_in_every_plane(angle, dimension):
    """Поворот на angle по очереди в каждой плоскости двух осей; в четырёх измерениях их шесть."""
    turn = np.eye(dimension)
    for first, second in zip(*np.triu_indices(dimension, 1)):
        plane = np.eye(dimension)
        plane[[first, first, second, second], [first, second, first, second]] = (
            np.cos(angle), -np.sin(angle), np.sin(angle), np.cos(angle))
        turn = plane @ turn
    return turn


def two_clocks_seen(first_phase, second_phase):
    """Яркость пикселя, где поровну сложились две волны с такими фазами: от 0 до 1."""
    return np.abs((np.exp(1j * first_phase) + np.exp(1j * second_phase)) / 2) ** 2


def pair_seen_by_turned_split(angle):
    """Таблица A×B одного и того же вектора (00 + 11)/√2, когда на angle повёрнуты оси 00 и 11.

    Вектор стоит; меняется только договорённость, что назвать частями A и B.
    """
    return np.diag([np.cos(np.pi / 4 - angle), np.sin(np.pi / 4 - angle)])


def skewed_axes(link):
    """Оси A и B (строки) на плоскости, где пятно linked_pair круглое; косинус угла между ними равен link.

    Координаты точки читаются тенью на ось: a = точка · ось A, b = точка · ось B.
    """
    half = np.arccos(link) / 2
    angles = np.pi / 4 + np.array([-half, half])
    return np.column_stack([np.cos(angles), np.sin(angles)]) / np.sqrt(1 - link**2)


def products_needed(pair):
    """Число Шмидта: сколько произведений a(x)·b(y) в среднем нужно сложить; ровно 1 — запутанности нет."""
    return 1 / np.sum(np.linalg.svd(pair, compute_uv=False) ** 4)


def depth_layers(pair):
    """Слои монитора вдоль глубины: каждый — одно произведение a(x)·b(y), от яркого к бледному; сумма равна pair."""
    first, shares, second = np.linalg.svd(pair)
    return np.einsum("bk,k,ka->kba", first, shares, second)


def turn_to_diagonal(pair, progress):
    """Разложение Шмидта как плавный поворот: оси A и B крутятся каждые сами по себе, пока не останется диагональ."""
    first, _, second = np.linalg.svd(pair)
    return np.array([fractional_matrix_power(first.conj().T, part) @ pair
                     @ fractional_matrix_power(second.conj().T, part) for part in progress])


def bloch_vector(states):
    """(⟨σx⟩, ⟨σy⟩, ⟨σz⟩) для каждой строки states."""
    return np.einsum("ti,aij,tj->ta", states.conj(), PAULI, states).real
