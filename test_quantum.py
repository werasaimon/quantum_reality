"""Численное решение против формул, у которых есть точный ответ."""
import numpy as np

import quantum
from quantum import Line

UP = np.array([1, 0], dtype=complex)


def test_harmonic_energies_are_half_integers():
    energies = Line(-12, 12, 240).particle(quantum.harmonic).energies
    np.testing.assert_allclose(energies[:20], np.arange(20) + 0.5, atol=1e-10)


def test_coherent_packet_swings_like_a_classical_pendulum():
    line, times = Line(-12, 12, 240), np.linspace(0, 7, 50)
    packet = line.wave_packet(center=3, width=np.sqrt(0.5), momentum=0)
    states = line.particle(quantum.harmonic).evolve(packet, times)
    np.testing.assert_allclose(np.abs(states) ** 2 @ line.positions, 3 * np.cos(times), atol=1e-9)


def test_evolution_is_reversible():
    system = quantum.driven_qubit(detuning=0.7, drive=1.3)
    later = system.evolve(UP, [5.0])[0]
    np.testing.assert_allclose(system.evolve(later, [-5.0])[0], UP, atol=1e-13)


def test_tunnelling_matches_exact_transmission():
    height, momentum, width = 2.0, 1.8, 6.0
    line = Line(-150, 150, 1200)
    packet = line.wave_packet(center=-40, width=width, momentum=momentum)
    final = line.particle(quantum.smooth_barrier(height)).evolve(packet, [45.0])[0]
    transmitted = np.sum(np.abs(final[line.positions > 0]) ** 2)

    momenta = np.linspace(momentum - 0.6, momentum + 0.6, 4001)
    weights = np.exp(-2 * (width * (momenta - momentum)) ** 2)
    expected = np.average(quantum.barrier_transmission(height, momenta), weights=weights)
    np.testing.assert_allclose(transmitted, expected, atol=1e-6)


def test_qubit_follows_rabi_formula():
    detuning, drive, times = 0.7, 1.3, np.linspace(0, 10, 100)
    states = quantum.driven_qubit(detuning, drive).evolve(UP, times)
    frequency = np.hypot(detuning, drive)
    expected = (drive / frequency * np.sin(frequency * times / 2)) ** 2
    np.testing.assert_allclose(np.abs(states[:, 1]) ** 2, expected, atol=1e-12)
    np.testing.assert_allclose(np.linalg.norm(quantum.bloch_vector(states), axis=1), 1, atol=1e-12)


def test_smooth_curve_passes_through_whole_orthonormal_basis():
    for dimension in (3, 5, 15, 101):
        basis = quantum.smooth_basis(quantum.ring_positions(dimension), dimension)
        np.testing.assert_allclose(basis @ basis.T, np.eye(dimension), atol=1e-12)
        between = quantum.smooth_basis(np.linspace(0, 7, 500), dimension)
        np.testing.assert_allclose(np.linalg.norm(between, axis=1), 1, atol=1e-12)


def test_chain_tracks_keep_total_volume_and_energy_tracks_are_pure_tones():
    system, times = quantum.chain(4, energy=3, hopping=0.3), np.linspace(0, 30, 200)
    sites = system.evolve(np.array([1, 0, 0, 0]), times)
    np.testing.assert_allclose(np.sum(np.abs(sites) ** 2, axis=1), 1, atol=1e-12)
    tones = np.array([system.coordinates(state) for state in sites])
    np.testing.assert_allclose(tones, tones[0] * np.exp(-1j * np.outer(times, system.energies)), atol=1e-12)


def test_product_of_independent_systems_evolves_as_product():
    first, second = quantum.chain(4, energy=3, hopping=0.3), quantum.driven_qubit(detuning=0.7, drive=1.3)
    joint = quantum.System(np.kron(first.hamiltonian, np.eye(2)) + np.kron(np.eye(4), second.hamiltonian))
    start = np.array([1, 0, 0, 0], dtype=complex)
    together = joint.evolve(np.kron(start, UP), [4.0])[0]
    np.testing.assert_allclose(together, np.kron(first.evolve(start, [4.0])[0], second.evolve(UP, [4.0])[0]),
                               atol=1e-12)


def test_ground_state_of_flat_monitor_is_symmetric_and_still():
    row = quantum.chain(3, energy=1, hopping=-0.4).hamiltonian
    monitor = quantum.System(np.kron(row, np.eye(3)) + np.kron(np.eye(3), row))
    states = monitor.evolve(monitor.eigenvectors[:, 0], np.linspace(0, 20, 50))
    expected = np.outer([1, 2, 1], [1, 2, 1]).ravel() / 16
    np.testing.assert_allclose(np.abs(states) ** 2, np.tile(expected, (50, 1)), atol=1e-12)
    np.testing.assert_allclose(np.angle(states / states[:, :1]), 0, atol=1e-12)


def test_phase_turning_speed_along_space_is_velocity():
    line, times, momentum = Line(-16, 16, 129), np.array([0, 1.5, 3.2]), 3
    free = line.particle(np.zeros_like)
    states = free.evolve(line.wave_packet(center=-4.8, width=1.1, momentum=momentum), times)
    np.testing.assert_allclose(np.abs(states) ** 2 @ line.positions, -4.8 + momentum * times, atol=1e-4)


def test_current_moves_probability_between_neighbours():
    line, step = Line(-16, 16, 257), 1e-3
    free, packet = line.particle(np.zeros_like), line.wave_packet(center=-3, width=1.1, momentum=3)
    before, now, after = free.evolve(packet, [1 - step, 1, 1 + step])
    brightening = (np.abs(after) ** 2 - np.abs(before) ** 2) / (2 * step)
    current = line.current(now)
    np.testing.assert_allclose(current.sum(), 3, atol=1e-6)
    np.testing.assert_allclose(brightening, -line.derivative(current).real, atol=1e-5)


def test_shadow_axes_keep_all_lengths_and_angles():
    states = quantum.chain(4, energy=3, hopping=0.3).evolve(np.array([1, 0, 0, 0]), np.linspace(0, 10, 40))
    overlaps = states.conj() @ states.T
    shadows = quantum.shadow_coordinates(overlaps, 8)
    np.testing.assert_allclose(shadows @ shadows.T, overlaps.real, atol=1e-10)


def test_photon_pair_agrees_at_every_common_angle_but_single_photon_is_random():
    pair, independent = quantum.PHOTON_PAIR, np.array([1, 0, 0, 0])
    for angle in np.linspace(0, np.pi, 13):
        chances = quantum.through_polarizers(pair, angle, angle) ** 2
        np.testing.assert_allclose(chances, [0.5, 0, 0, 0.5], atol=1e-12)
        both = quantum.through_polarizers(pair, 0, angle)[0] ** 2
        np.testing.assert_allclose(both, np.cos(angle) ** 2 / 2, atol=1e-12)
    # второе число Шмидта: ноль — состояние разбирается на два отдельных вектора
    np.testing.assert_allclose(np.linalg.svd(independent.reshape(2, 2))[1], [1, 0], atol=1e-12)
    np.testing.assert_allclose(np.linalg.svd(pair.reshape(2, 2))[1], [np.sqrt(0.5)] * 2, atol=1e-12)


def test_product_monitor_needs_one_product_and_diagonal_needs_many():
    x = np.linspace(-24, 24, 192)
    terms = [quantum.products_needed(quantum.linked_pair(x, link)) for link in (0, 0.5, 0.95)]
    np.testing.assert_allclose(terms[0], 1, atol=1e-12)
    # для гауссовой пары число Шмидта известно точно: 1/√(1 − link²)
    np.testing.assert_allclose(terms[1:], 1 / np.sqrt(1 - np.array([0.5, 0.95]) ** 2), rtol=1e-3)


def test_turning_axes_leaves_only_diagonal_and_keeps_entanglement():
    noise = np.random.default_rng(3).normal(size=(2, 4, 4))
    pair = quantum.normalized(noise[0] + 1j * noise[1])
    film = quantum.turn_to_diagonal(pair, np.linspace(0, 1, 9))
    np.testing.assert_allclose(film[0], pair, atol=1e-12)
    np.testing.assert_allclose(film[-1], np.diag(np.linalg.svd(pair)[1]), atol=1e-10)
    np.testing.assert_allclose([quantum.products_needed(frame) for frame in film], quantum.products_needed(pair))


def test_depth_layers_are_products_and_add_up_to_monitor():
    pair = quantum.linked_pair(np.linspace(-8, 8, 64), 0.9)
    layers = quantum.depth_layers(pair)
    np.testing.assert_allclose(layers.sum(axis=0), pair, atol=1e-12)
    np.testing.assert_allclose([quantum.products_needed(quantum.normalized(layer)) for layer in layers[:8]], 1)


def test_linked_pair_is_round_in_skewed_axes():
    a, b = np.random.default_rng(1).normal(scale=2, size=(2, 50))
    for link in (0, 0.5, 0.9):
        axes = quantum.skewed_axes(link)
        first, second = axes / np.linalg.norm(axes, axis=1, keepdims=True)
        np.testing.assert_allclose(first @ second, link, atol=1e-12)
        places = np.linalg.solve(axes, np.stack([a, b]))
        np.testing.assert_allclose(np.sum(places**2, axis=0), a**2 + b**2 - 2 * link * a * b, atol=1e-9)


def test_pair_is_projector_while_one_particle_and_coins_are_mixtures():
    pair = quantum.density(quantum.PHOTON_PAIR)
    coins, single = quantum.without_phases(pair), quantum.first_particle(pair)
    np.testing.assert_allclose(pair @ pair, pair, atol=1e-12)
    np.testing.assert_allclose(np.diag(coins), np.diag(pair))
    np.testing.assert_allclose(single, np.eye(2) / 2, atol=1e-12)
    np.testing.assert_allclose([np.trace(rho @ rho) for rho in (pair, coins, single)], [1, 0.5, 0.5], atol=1e-12)


def test_von_neumann_is_smallest_shannon_over_all_axes():
    noise = np.random.default_rng(5).normal(size=(2, 2, 2))
    mixed = quantum.first_particle(quantum.density(quantum.normalized(noise[0] + 1j * noise[1]).ravel()))
    superposition = quantum.density(np.array([1, 1]) / np.sqrt(2))
    half_of_bell = quantum.first_particle(quantum.density(quantum.PHOTON_PAIR))
    np.testing.assert_allclose([quantum.von_neumann(rho) for rho in (superposition, half_of_bell)], [0, 1], atol=1e-9)
    for rho in (mixed, superposition, half_of_bell):
        best_axes = np.linalg.eigh(rho)[1]
        shannon = [quantum.shannon(np.diag(axes.conj().T @ rho @ axes).real)
                   for axes in np.linalg.qr(np.random.default_rng(6).normal(size=(200, 2, 2, 2)) @ [1, 1j])[0]]
        assert min(shannon) >= quantum.von_neumann(rho) - 1e-9
        np.testing.assert_allclose(quantum.shannon(np.diag(best_axes.conj().T @ rho @ best_axes).real),
                                   quantum.von_neumann(rho), atol=1e-9)


def test_clock_and_particle_stand_still_as_whole_but_rows_move():
    line = quantum.Line(-8, 8, 64)
    system = line.particle(quantum.harmonic)
    start = line.wave_packet(3, np.sqrt(0.5), 0)
    whole = quantum.clock_monitor(system, start, 2 * np.pi, 64)
    np.testing.assert_allclose(np.linalg.norm(whole), 1)
    # общее время: стрелка сдвинулась на деление, частица прожила это же время — целое не изменилось
    step = 2 * np.pi / 64
    lived = np.array([system.evolve(row, [step])[0] for row in whole]) * np.exp(1j * system.energies[0] * step)
    later = np.roll(lived, 1, axis=0)
    np.testing.assert_allclose(later, whole, atol=1e-6)
    # а внутри: при показании t частица стоит там, где и положено маятнику
    chances = np.abs(whole) ** 2 * 64
    np.testing.assert_allclose(chances @ line.positions, 3 * np.cos(step * np.arange(64)), atol=1e-6)
    # частица с одной энергией с часами не запутана: все строки одинаковы, времени нет
    np.testing.assert_allclose(quantum.products_needed(
        quantum.clock_monitor(system, system.eigenvectors[:, 0], 2 * np.pi, 64)), 1)
    assert quantum.products_needed(whole) > 5


def test_entanglement_of_ring_piece_equals_length_of_arc_in_depth():
    lengths = np.arange(2, 65, 2)
    linked = quantum.piece_entanglement(quantum.pixel_ring(66, 1), lengths)
    # формула асимптотическая: точна для длинных кусков, крайние (2 пикселя) в неё не входят
    np.testing.assert_allclose(linked[1:-1], quantum.arc_bits(66, lengths)[1:-1], atol=2e-3)
    np.testing.assert_allclose(linked, linked[::-1], atol=1e-9)  # кусок и остаток запутаны одинаково
    broken = quantum.piece_entanglement(quantum.pixel_ring(66, 0), lengths)
    np.testing.assert_allclose(broken, 0, atol=1e-9)
    loose = quantum.piece_entanglement(quantum.pixel_ring(66, 0.4), lengths)
    np.testing.assert_allclose(loose[8:24], loose[16], atol=1e-3)  # глубина упёрлась в дно


def test_three_part_cube_gives_cubic_curve_while_every_shadow_stays_same():
    random = np.random.default_rng(8)
    x, y, z = random.normal(size=(3, 20))
    for a, b, c in ((1, 0, 0), (1, 0.4, 0.4), (1, 1, 2)):
        cube = quantum.three_part_cube(a, b, c)
        curve = quantum.layer_determinant(cube, np.stack([x, y, z]))
        np.testing.assert_allclose(curve, (a**3 + b**3 + c**3) * x * y * z - a * b * c * (x**3 + y**3 + z**3),
                                   atol=1e-10)
        # поворот осей A и B по отдельности кривую не трогает
        turns = np.linalg.qr(random.normal(size=(2, 3, 3)))[0]
        turned = np.einsum("ai,bj,ijk->abk", *turns, cube)
        np.testing.assert_allclose(np.abs(quantum.layer_determinant(turned, np.stack([x, y, z]))), np.abs(curve),
                                   atol=1e-10)
        # тень каждой части одна и та же при любых a, b, c: по 1/3 на диагонали
        for part in range(3):
            rows = np.moveaxis(quantum.normalized(cube.ravel()).reshape(3, 3, 3), part, 0).reshape(3, 9)
            np.testing.assert_allclose(rows @ rows.T, np.eye(3) / 3, atol=1e-12)


def test_table_turns_circle_into_ellipse_whose_area_is_determinant():
    circle = np.array([np.cos(np.linspace(0, 2 * np.pi, 2001)), np.sin(np.linspace(0, 2 * np.pi, 2001))])
    for openness in np.linspace(0, np.pi / 4, 7):
        table = quantum.real_table(openness)
        np.testing.assert_allclose(np.linalg.norm(table), 1)
        x, y = table @ circle
        area = abs(np.sum(x[:-1] * y[1:] - x[1:] * y[:-1])) / 2
        np.testing.assert_allclose(area, np.pi * abs(np.linalg.det(table)), atol=1e-4)
        np.testing.assert_allclose(abs(np.linalg.det(table)), np.sin(2 * openness) / 2, atol=1e-12)
    np.testing.assert_allclose(np.hypot(x, y), np.sqrt(0.5))  # Белл: круг остался кругом


def test_full_turn_returns_cube_but_flips_spin():
    quarter, full, double = [quantum.spin_turn(angle) for angle in (np.pi / 2, 2 * np.pi, 4 * np.pi)]
    np.testing.assert_allclose(full, -np.eye(2), atol=1e-12)
    np.testing.assert_allclose(double, np.eye(2), atol=1e-12)
    np.testing.assert_allclose(quantum.cube_turn(full), np.eye(3), atol=1e-12)
    np.testing.assert_allclose(quantum.cube_turn(quarter), [[0, -1, 0], [1, 0, 0], [0, 0, 1]], atol=1e-12)


def test_pixel_track_one_note_is_steady_and_two_notes_beat_with_energy_difference():
    line = quantum.Line(-7.5, 7.5, 101)
    system, times = line.particle(quantum.harmonic), np.linspace(0, 4 * np.pi, 400)
    ground, first = system.eigenvectors[:, 0], system.eigenvectors[:, 1]
    both = (ground + first) / np.sqrt(2)
    one, two = [np.abs(quantum.pixel_track(system, state, 55, times)) ** 2 for state in (ground, both)]
    np.testing.assert_allclose(one, ground[55] ** 2, atol=1e-12)
    np.testing.assert_allclose(two, (ground[55] ** 2 + first[55] ** 2) / 2 + ground[55] * first[55] * np.cos(times),
                               atol=1e-6)
    np.testing.assert_allclose(two, np.abs(system.evolve(both, times)[:, 55]) ** 2, atol=1e-12)


def test_uniform_colour_becomes_plane_wave_for_traveller():
    mass, speed, time = 4, 0.6, 0.7
    x = np.linspace(-4, 4, 50)
    place, moment = quantum.events_seen(speed, x, time)
    energy, momentum = 1.25 * mass, 1.25 * mass * speed
    np.testing.assert_allclose(mass * moment, energy * time + momentum * x, atol=1e-12)
    np.testing.assert_allclose(energy**2 - momentum**2, mass**2)
    np.testing.assert_allclose(moment**2 - place**2, time**2 - x**2, atol=1e-12)


def test_repainting_pixels_changes_rules_but_not_loops():
    flux = np.random.default_rng(2).uniform(-1, 1, size=(5, 6))
    colours = np.exp(1j * np.random.default_rng(4).uniform(0, 2 * np.pi, size=(6, 7)))
    across, up = quantum.comparison_rules(flux)
    np.testing.assert_allclose(quantum.loops(across, up), np.exp(1j * flux), atol=1e-12)
    repainted = quantum.repaint(across, up, colours)
    assert np.abs(repainted[0] - across).max() > 0.5
    np.testing.assert_allclose(quantum.loops(*repainted), np.exp(1j * flux), atol=1e-12)


def test_hidden_flux_shifts_stripes_though_wave_never_touches_it():
    (plain, seen), (half, dark), (_, again) = [quantum.two_ways_around(flux) for flux in (0, np.pi, 2 * np.pi)]
    assert np.abs(plain[39:42, 55:66]).max() == np.abs(half[39:42, 55:66]).max() == 0
    assert seen.argmax() == 60 and dark[60] < 1e-12 * seen[60]
    np.testing.assert_allclose(again, seen, atol=1e-12)


def test_hypercube_edges_agree_only_without_entanglement():
    turns = np.array([0.3, 1.7, 3.1, 4.9])
    for link, agree, bits in ((0, True, 0), (1, False, None), (np.pi, False, 1), (2 * np.pi, True, 0)):
        cube = quantum.linked_hypercube(turns, link)
        np.testing.assert_allclose(np.abs(cube), 1 / 4)  # яркость не меняется никогда
        for particle in range(4):
            off, on = np.moveaxis(cube, particle, 0)
            assert np.allclose(on / off, np.exp(1j * turns[particle])) == agree
            shadow = np.stack([off.ravel(), on.ravel()])
            if bits is not None:
                np.testing.assert_allclose(quantum.von_neumann(shadow @ shadow.conj().T), bits, atol=1e-9)


def test_turn_in_all_six_planes_is_rotation_and_closes():
    turn = quantum.turn_in_every_plane(0.7, 4)
    np.testing.assert_allclose(turn @ turn.T, np.eye(4), atol=1e-12)
    np.testing.assert_allclose(np.linalg.det(turn), 1)
    np.testing.assert_allclose(quantum.turn_in_every_plane(2 * np.pi, 4), np.eye(4), atol=1e-12)
    # малый поворот задействует все шесть плоскостей поровну
    small = (quantum.turn_in_every_plane(1e-6, 4) - np.eye(4)) / 1e-6
    np.testing.assert_allclose(np.abs(small[np.triu_indices(4, 1)]), 1, atol=1e-5)


def test_entanglement_of_one_vector_depends_on_the_split():
    bell = np.array([1, 0, 0, 1]) / np.sqrt(2)
    for degrees, bits in ((0, 1), (45, 0), (90, 1)):
        angle = np.radians(degrees)
        axes = np.eye(4)
        axes[np.ix_([0, 3], [0, 3])] = [[np.cos(angle), np.sin(angle)], [-np.sin(angle), np.cos(angle)]]
        table = quantum.pair_seen_by_turned_split(angle)
        np.testing.assert_allclose((axes @ bell).reshape(2, 2), table, atol=1e-12)
        np.testing.assert_allclose(quantum.von_neumann(table @ table.T), bits, atol=1e-9)


def test_only_frequency_difference_is_seen():
    time = np.linspace(0, 20, 200)
    seen = quantum.two_clocks_seen(2 * time, 3 * time)
    np.testing.assert_allclose(quantum.two_clocks_seen(2 * time, 2 * time), 1)
    np.testing.assert_allclose(quantum.two_clocks_seen(7 * time, 8 * time), seen, atol=1e-12)
    assert np.ptp(seen) > 0.99


def test_formulas_on_the_question_page():
    def entropy(state):
        table = state.reshape(2, 2)
        return quantum.von_neumann(table @ table.conj().T)

    for angle in np.linspace(0.1, 1.4, 7):  # S(θ) = h(cos²(π/4 − θ))
        chance = np.cos(np.pi / 4 - angle) ** 2
        table = quantum.pair_seen_by_turned_split(angle)
        np.testing.assert_allclose(entropy(table), quantum.shannon(np.array([chance, 1 - chance])), atol=1e-9)

    flip = np.diag([1, 1, 1, -1])
    quiet = np.kron(np.diag([0.3, 1.1]), np.eye(2)) + np.kron(np.eye(2), np.diag([0.7, 2.9]))
    np.testing.assert_allclose(flip @ quiet, quiet @ flip)
    plus = np.full(4, 0.5)
    np.testing.assert_allclose([entropy(plus), entropy(flip @ plus)], [0, 1], atol=1e-9)

    world = quantum.System(np.diag([1.0, 2.5, 4.0]))  # яркость = сумма по разностям энергий
    amplitudes = quantum.normalized(np.array([1, 2j, -1]))
    place = quantum.normalized(np.array([1, 1j, 2]))  # ⟨x|k⟩ для одного места x
    time = 1.7
    seen = np.abs(place @ world.evolve(amplitudes, [time])[0]) ** 2
    gaps = np.subtract.outer(world.energies, world.energies)
    terms = np.outer((amplitudes * place).conj(), amplitudes * place) * np.exp(1j * gaps * time)
    np.testing.assert_allclose(terms.sum(), seen, atol=1e-12)


def test_one_named_observable_fixes_the_cut_when_parts_do_not_interact():
    """Величина O названа «принадлежащей A»; закон сам достраивает из неё все величины A."""
    def grown_algebra(law, observable):
        """Размерность алгебры, которую порождают O, [H, O], [H, [H, O]], …"""
        generators = [np.eye(4), observable]
        for _ in range(6):
            grown = law @ generators[-1] - generators[-1] @ law
            generators.append(grown / max(np.linalg.norm(grown), 1e-12))
        products = generators
        for _ in range(3):
            words = np.array([left @ right for left in products for right in generators]).reshape(-1, 16)
            _, sizes, basis = np.linalg.svd(words, full_matrices=False)
            products = list(basis[sizes > 1e-8 * sizes[0]].reshape(-1, 4, 4))
        return len(products)

    generator = np.random.default_rng(1)

    def hermitian(size):
        raw = generator.normal(size=(size, size)) + 1j * generator.normal(size=(size, size))
        return raw + raw.conj().T

    one = np.eye(2)
    for _ in range(5):
        quiet = np.kron(hermitian(2), one) + np.kron(one, hermitian(2))
        observable = np.kron(hermitian(2), one)
        assert grown_algebra(quiet, observable) == 4  # ровно все величины A: M₂ ⊗ 1
        assert grown_algebra(quiet + np.kron(hermitian(2), hermitian(2)), observable) == 16  # весь мир
        # разрез с перевёрнутым знаком отпадает: в нём O уже не принадлежит одной A
        flip = np.diag([1, 1, 1, -1])
        seen = (flip @ observable @ flip).reshape(2, 2, 2, 2)
        only_a = np.einsum("ikjk->ij", seen) / 2
        assert np.linalg.norm(seen - np.einsum("ij,kl->ikjl", only_a, one)) > 0.1
