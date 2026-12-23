"""Рисует решения из quantum.py в одну автономную страницу quantum.html (работает без сети).

Запуск: python3 draw.py
"""
import json
from base64 import b64decode, b64encode
from functools import cache, partial
from io import BytesIO
from pathlib import Path

import contourpy
import numpy as np
import plotly.graph_objects as go
from plotly.io import to_html
from plotly.subplots import make_subplots
from scipy.io import wavfile

import quantum
from quantum import Line

INK, MUTED, GRID, SURFACE = "#191919", "#666666", "#e6e6e6", "#ffffff"
BLUE, ORANGE, AQUA = "#257de0", "#f47230", "#00b894"
PAGE = Path(__file__).with_name("quantum.html")


def styled(figure, height, **layout):
    figure.update_layout(
        height=height, paper_bgcolor=SURFACE, plot_bgcolor=SURFACE, font=dict(color=INK, size=13),
        margin=dict(l=50, r=20, t=40, b=50), legend=dict(orientation="h", y=1.02, yanchor="bottom"), **layout)
    figure.update_xaxes(gridcolor=GRID, zeroline=False)
    figure.update_yaxes(gridcolor=GRID, zeroline=False)
    return figure


def stems(roots, tips):
    """Отрезки корень → конец одной линией: пустая точка (None) разрывает её между отрезками."""
    points = np.stack([roots, tips, np.full(tips.shape, None)], axis=1).reshape(-1, 3)
    return dict(zip("xyz", points.T), mode="lines")


def animated(still, moving_at, moments, height, caption="t = {:.1f}", frame_ms=50, **layout):
    """Анимация с кнопкой и ползунком: still — неподвижные линии, moving_at(step) — линии одного кадра."""
    names = [caption.format(moment) for moment in moments]
    moving = [moving_at(step) for step in range(len(names))]
    indices = list(range(len(still), len(still) + len(moving[0])))
    frames = [go.Frame(data=traces, name=name, traces=indices) for traces, name in zip(moving, names)]
    figure = go.Figure(data=still + moving[0], frames=frames)

    def playback(duration, mode="immediate"):
        return dict(frame=dict(duration=duration, redraw=True), transition=dict(duration=0), mode=mode)

    buttons = [dict(label="▶ Пуск", method="animate", args=[None, playback(frame_ms) | dict(fromcurrent=True)]),
               dict(label="⏸ Пауза", method="animate", args=[[None], playback(0)])]
    steps = [dict(label=name, method="animate", args=[[name], playback(0)]) for name in names]
    styled(figure, height, uirevision="keep camera", **layout)
    figure.update_layout(
        margin_b=180,
        updatemenus=[dict(type="buttons", direction="left", buttons=buttons, showactive=False,
                          x=0, xanchor="left", y=0, yanchor="top", pad=dict(t=125))],
        sliders=[dict(steps=steps, x=0, len=1, y=0, pad=dict(t=45),
                      ticklen=0, minorticklen=0, font=dict(color="rgba(0,0,0,0)"),
                      currentvalue_font=dict(color=INK))])
    return figure


def scene(camera, **axes):
    plain = dict(backgroundcolor=SURFACE, gridcolor=GRID, zeroline=False)
    return dict(camera_eye=camera, **{name: plain | axis for name, axis in axes.items()})


def stationary_states():
    """Собственные функции, поднятые каждая на высоту своей энергии."""
    figure = make_subplots(cols=2, subplot_titles=["Осциллятор", "Двойная яма"],
                           horizontal_spacing=0.08)
    for column, (potential, reach) in enumerate([(quantum.harmonic, 4.2), (quantum.double_well, 3.6)], start=1):
        line = Line(-8, 8, 500)
        system = line.particle(potential)
        shown = np.abs(line.positions) <= reach
        x = line.positions[shown]
        figure.add_scatter(x=x, y=potential(x), line=dict(color=MUTED, width=2), name="V(x)",
                           showlegend=column == 1, col=column, row=1)
        for level in range(5):
            energy = system.energies[level]
            wave = line.wave_function(system.eigenvectors[:, level])[shown]
            figure.add_scatter(x=x, y=energy + 0.45 * wave, line=dict(color=BLUE, width=2),
                               name="ψₙ(x) на высоте Eₙ", showlegend=column == 1 and level == 0,
                               hovertemplate=f"n = {level}, E = {energy:.4f}<extra></extra>", col=column, row=1)
    figure.update_xaxes(title="x")
    figure.update_yaxes(range=[0, 5.4])
    figure.update_yaxes(title="энергия", col=1)
    styled(figure, 500)
    return figure.update_layout(margin_t=80, legend_y=1.1)


def tunnelling():
    """Пакет налетает на барьер выше своей энергии; часть вероятности проходит."""
    height, momentum = 2.0, 1.8
    line, times = Line(-60, 60, 600), np.linspace(0, 24, 97)
    packet = line.wave_packet(center=-18, width=2.5, momentum=momentum)
    states = line.particle(quantum.smooth_barrier(height)).evolve(packet, times)
    density = np.abs(line.wave_function(states)) ** 2
    passed = np.sum(np.abs(states[:, line.positions > 0]) ** 2, axis=1)
    shown = np.abs(line.positions) <= 40
    x = line.positions[shown]
    barrier = quantum.smooth_barrier(0.15)(x)

    still = [go.Scatter(x=x, y=barrier, line=dict(color=MUTED, width=2), name="барьер (форма)")]

    def moving_at(step):
        return [go.Scatter(x=x, y=density[step, shown], line=dict(color=BLUE, width=2), fill="tozeroy",
                           name=f"|ψ(x)|², справа от барьера {passed[step]:.1%}")]

    return animated(still, moving_at, times, 520, xaxis_title="x", yaxis=dict(title="|ψ|²", range=[0, 0.24]))


def hilbert_vector():
    """Когерентное состояние стрелками: у каждой оси |n⟩ своя комплексная координата cₙ = ⟨n|ψ⟩."""
    line, axes_shown = Line(-12, 12, 240), 12
    system = line.particle(quantum.harmonic)
    times = np.linspace(0, 4 * np.pi, 101)
    packet = line.wave_packet(center=2.5, width=np.sqrt(0.5), momentum=0)
    start = system.coordinates(packet)[:axes_shown]
    coordinates = np.exp(-1j * np.outer(times, system.energies[:axes_shown])) * start
    levels = np.arange(axes_shown)

    still = [go.Scatter3d(x=[0, axes_shown - 1], y=[0, 0], z=[0, 0], mode="lines", showlegend=False,
                          line=dict(color=MUTED, width=2), hoverinfo="skip")]

    def moving_at(step):
        c = coordinates[step]
        roots = np.stack([levels, 0 * levels, 0 * levels], axis=1)
        tips = np.stack([levels, c.real, c.imag], axis=1)
        return [go.Scatter3d(stems(roots, tips), line=dict(color=BLUE, width=7), showlegend=False,
                             hoverinfo="skip"),
                go.Scatter3d(x=levels, y=c.real, z=c.imag, mode="markers", marker=dict(color=BLUE, size=5),
                             name="cₙ = ⟨n|ψ⟩", customdata=np.abs(c) ** 2,
                             hovertemplate="n = %{x}<br>|cₙ|² = %{customdata:.3f}<extra></extra>")]

    square = dict(range=[-0.6, 0.6])
    return animated(still, moving_at, times, 600, scene=scene(
        dict(x=1.15, y=-2.3, z=1.1), xaxis=dict(title="n"), yaxis=square | dict(title="Re cₙ"),
        zaxis=square | dict(title="Im cₙ")) | dict(aspectmode="manual", aspectratio=dict(x=1.7, y=0.9, z=0.9)))


def tracks(names, coordinates, times):
    """Дорожки аудиоредактора: строка — ось базиса, волна — Re c(t), заливка — громкость ±|c(t)|."""
    figure = make_subplots(rows=len(names), shared_xaxes=True, vertical_spacing=0.03)
    for row, (name, track) in enumerate(zip(names, coordinates.T), start=1):
        volume = np.abs(track)
        common = dict(x=times, showlegend=row == 1, hoverinfo="skip")
        edge = common | dict(line=dict(width=0), legendgroup="volume")
        figure.add_scatter(**edge | dict(showlegend=False), y=-volume, row=row, col=1)
        figure.add_scatter(**edge, y=volume, fill="tonexty", fillcolor="rgba(244,114,48,0.3)",
                           name="громкость |c|", row=row, col=1)
        figure.add_scatter(**common, y=track.real, line=dict(color=BLUE, width=1.5), name="волна Re c",
                           row=row, col=1)
        figure.update_yaxes(title=name, row=row, col=1)
    figure.update_yaxes(range=[-1.05, 1.05], showticklabels=False)
    figure.update_xaxes(title="время", row=len(names), col=1)
    return styled(figure, 560)


def chain_tracks(as_tones):
    """Частица стартует на первом месте цепочки; те же ψ(t) в базисе мест или в базисе энергий."""
    system, times = quantum.chain(4, energy=3, hopping=0.3), np.linspace(0, 30, 900)
    sites = system.evolve(np.array([1, 0, 0, 0]), times)
    if as_tones:
        return tracks([f"E = {energy:.2f}" for energy in system.energies], sites @ system.eigenvectors.conj(), times)
    return tracks([f"|{site}⟩" for site in (1, 2, 3, 4)], sites, times)


def tracks_add_up():
    """ψ(x, t) = Σ cₙ(t)·φₙ(x): шесть дорожек осциллятора стоят на месте, а их сумма — бегающий горб."""
    line, count, spacing = Line(-8, 8, 257), 6, 0.8
    system, times = line.particle(quantum.harmonic), np.linspace(0, 4 * np.pi, 101)
    start = quantum.normalized(
        system.coordinates(line.wave_packet(center=1.6, width=np.sqrt(0.5), momentum=0))[:count])
    shown = np.abs(line.positions) <= 4.5
    x = line.positions[shown]
    shapes = start[:, None] * line.wave_function(system.eigenvectors[shown, :count]).T
    offsets = -spacing * np.arange(count)
    volume_fill = dict(fill="tonexty", fillcolor="rgba(244,114,48,0.3)")

    def edges(volume, offset, **options):
        edge = dict(x=x, line=dict(width=0), hoverinfo="skip") | options
        return [go.Scatter(edge | dict(showlegend=False), y=offset - volume),
                go.Scatter(edge | volume_fill, y=offset + volume, name="громкость")]

    still = [trace for number, (shape, offset) in enumerate(zip(shapes, offsets))
             for trace in edges(np.abs(shape), offset, showlegend=number == 0)]
    # один след на все дорожки: пропуск (nan) в конце каждой разрывает линию
    gapped_x = np.tile(np.append(x, np.nan), count)

    def moving_at(step):
        waves = np.exp(-1j * system.energies[:count] * times[step])[:, None] * shapes
        total = waves.sum(axis=0)
        gapped = np.column_stack([waves.real + offsets[:, None], np.full(count, np.nan)]).ravel()
        wave = dict(line=dict(color=BLUE, width=2), hoverinfo="skip")
        return [go.Scatter(wave, x=gapped_x, y=gapped, name="волна"),
                *edges(np.abs(total), 0, yaxis="y2", showlegend=False),
                go.Scatter(wave, x=x, y=total.real, yaxis="y2", showlegend=False)]

    return animated(still, moving_at, times, 860, frame_ms=80, xaxis=dict(title="x", anchor="y2"),
                    yaxis=dict(domain=[0.36, 1], range=[offsets[-1] - 0.5, 0.5], tickvals=offsets,
                               ticktext=[f"E={energy:.1f}" for energy in system.energies[:count]]),
                    yaxis2=dict(title="сумма ψ(x)", domain=[0, 0.31], range=[-0.85, 0.85], showticklabels=False))


def phase_colors(amplitudes):
    """Комплексное число → пиксель: яркость |c|, цвет — фаза по кругу (0 красный, π голубой); RGB 0–255."""
    sector = np.angle(amplitudes)[..., None] * 3 / np.pi
    hue = np.clip(np.abs((sector + [0, 4, 2]) % 6 - 3) - 1, 0, 1)
    return np.round(255 * hue * np.clip(np.abs(amplitudes), 0, 1)[..., None]).astype(np.uint8)


def monitor_film(side, times):
    """(system, states): свет стартует в первом пикселе монитора side×side и перетекает к соседям."""
    row = quantum.chain(side, energy=0.4, hopping=0.4).hamiltonian
    # разная энергия пикселей: иначе фазы соседей отличались бы только на четверть круга
    tilt = np.diag(np.linspace(0, 1, side**2))
    monitor = quantum.System(np.kron(row, np.eye(side)) + np.kron(np.eye(side), row) + tilt)
    return monitor, monitor.evolve(np.eye(side**2)[0], times)


def pixels(amplitudes, labels, **axes):
    """Квадратный монитор: яркость пикселя — длина числа, цвет — его фаза, поверх подписи."""
    side = int(np.sqrt(len(amplitudes)))
    pixel_y, pixel_x = np.divmod(np.arange(len(amplitudes)), side)
    colors = phase_colors(amplitudes)
    ink = np.where(colors @ [0.299, 0.587, 0.114] > 110, "#000000", "#ffffff")
    return [go.Image(z=colors.reshape(side, side, 3), hoverinfo="skip", **axes),
            go.Scatter(x=pixel_x, y=pixel_y, mode="text", text=labels, textfont=dict(color=ink, size=15),
                       showlegend=False, hoverinfo="skip", **axes)]


def screen(state, names, **axes):
    """Вектор как монитор: пиксель — ось базиса, подпись — вероятность |c|²."""
    # округление до 1e-9 убирает машинный шум: иначе равные вероятности подписывались бы по-разному
    chances = np.round(np.abs(state) ** 2, 9)
    labels = [f"<b>{name}</b><br>{chance:.1%}" for name, chance in zip(names, chances)]
    return pixels(state, labels, **axes)


def entangled_hypercube():
    """Гиперкуб четырёх частиц: цвет вершины — фаза, цвет ребра — на сколько она сбилась при щелчке частицы."""
    degrees = np.arange(0, 361, 5)
    cubes = [quantum.linked_hypercube(np.radians([0, 90, 180, 270]), np.radians(angle)) for angle in degrees]
    corners = np.array(list(np.ndindex(2, 2, 2, 2)))
    edges = [(tuple(corner), tuple(corner + step)) for step in np.eye(4, dtype=int) for corner in corners
             if corner @ step == 0]
    index = {tuple(corner): number for number, corner in enumerate(corners)}

    def seen_from_fourth(angle):
        """Поворот во всех шести плоскостях и перспектива: ближнее по четвёртой оси выглядит крупнее."""
        turned = (2 * corners - 1) @ quantum.turn_in_every_plane(angle, 4).T
        return turned[:, :3] * (2.4 / (3.4 - turned[:, 3:]))

    def paint(numbers):
        return ["rgb({},{},{})".format(*color) for color in phase_colors(0.9 * numbers / np.abs(numbers))]

    def one_particle_bits(cube):
        shadow = cube.reshape(2, -1)
        return quantum.von_neumann(shadow @ shadow.conj().T)

    bits = [one_particle_bits(cube) for cube in cubes]
    graph = dict(xaxis="x", yaxis="y", hoverinfo="skip", showlegend=False)
    still = [go.Scatter(x=degrees, y=bits, mode="lines", line=dict(color=ORANGE, width=3), **graph)]

    views = [seen_from_fourth(np.radians(angle)) for angle in degrees]

    def moving_at(step):
        cube, places = cubes[step], views[step]
        lines = np.array([point for off, on in edges for point in (places[index[off]], places[index[on]], [np.nan] * 3)])
        changes = np.repeat(np.array([cube[on] / cube[off] for off, on in edges]), 3)
        return [go.Scatter3d(x=lines[:, 0], y=lines[:, 1], z=lines[:, 2], mode="lines", showlegend=False,
                             line=dict(color=paint(changes), width=9), hoverinfo="skip"),
                go.Scatter3d(x=places[:, 0], y=places[:, 1], z=places[:, 2], mode="markers", showlegend=False,
                             marker=dict(color=paint(cube.ravel()), size=10, line=dict(color=INK, width=2)),
                             hoverinfo="skip"),
                go.Scatter(x=[degrees[step]], y=[bits[step]], mode="markers",
                           marker=dict(color=ORANGE, size=14, line=dict(color=INK, width=1)), **graph)]

    reach = 1.08 * np.abs(views).max()
    hidden = dict(range=[-reach, reach], visible=False)
    return animated(still, moving_at, degrees, 900, caption="время: {}°", frame_ms=90,
                    scene=scene(dict(x=0.8, y=-1.75, z=0.7), xaxis=hidden, yaxis=hidden, zaxis=hidden)
                    | dict(aspectmode="cube", domain=dict(x=[0, 1], y=[0.36, 1])),
                    xaxis=dict(title="время: на сколько связь сбила цвет", tickvals=[0, 180, 360], range=[-10, 370]),
                    yaxis=dict(title="биты у одной частицы", domain=[0, 0.28], range=[-0.06, 1.1]))


def ribbon(around, turned, across):
    """Точка ленты: место на круге around, поворот поперечины turned и отступ от середины across."""
    radius = 1 + across * np.sin(turned)
    return np.stack([radius * np.cos(around), radius * np.sin(around), across * np.cos(turned)])


def twisted_ribbon():
    """Лента, скрученная на любой угол: стрелка после одного и двух обходов; 180° — лента Мёбиуса."""
    degrees = np.arange(0, 361, 10)
    around, across = np.meshgrid(np.linspace(0, 2 * np.pi, 91), np.linspace(-0.32, 0.32, 5))
    hues = np.linspace(0, 1, 13)
    circle = [[hue, "rgb({},{},{})".format(*color)] for hue, color in
              zip(hues, phase_colors(0.9 * np.exp(2j * np.pi * hues)))]

    def moving_at(step):
        twist = np.radians(degrees[step])
        turned = twist * around / (2 * np.pi)
        x, y, z = ribbon(around, turned, across)
        traces = [go.Surface(x=x, y=y, z=z, surfacecolor=turned, cmin=0, cmax=2 * np.pi, colorscale=circle, opacity=0.7,
                             showscale=False, lighting=dict(ambient=1, diffuse=0, specular=0), hoverinfo="skip")]
        for edge in (0, -1):
            traces.append(go.Scatter3d(x=x[edge], y=y[edge], z=z[edge], mode="lines", showlegend=False,
                                       line=dict(color=INK, width=3), hoverinfo="skip"))
        for rounds, name, color, length in ((0, "старт", INK, 0.75), (1, "один обход", ORANGE, 0.65),
                                            (2, "два обхода", BLUE, 0.55)):
            x, y, z = ribbon(0, rounds * twist, np.array([0, length]))
            traces.append(go.Scatter3d(x=x, y=y, z=z, mode="lines+markers", name=name, hoverinfo="skip",
                                       line=dict(color=color, width=9), marker=dict(color=color, size=[0, 7])))
        return traces

    captions = [f"скрутка {angle}°, два обхода {2 * angle % 360}°" for angle in degrees]
    hidden = dict(range=[-1.5, 1.5], visible=False)
    return animated([], moving_at, captions, 700, caption="{}", frame_ms=130,
                    scene=scene(dict(x=0.55, y=-1.7, z=0.95), xaxis=hidden, yaxis=hidden, zaxis=hidden)
                    | dict(aspectmode="cube"))


def field_behind_the_wall():
    """Волна обходит с двух сторон поле, запертое в стенке, и полосы на экране сдвигаются."""
    degrees = np.arange(0, 361, 15)
    films = [quantum.two_ways_around(np.radians(angle)) for angle in degrees]
    first, last = 14, 106
    brightest = max(np.abs(snapshot[60:last]).max() for snapshot, _ in films)
    highest = max(seen.max() for _, seen in films)
    across = np.arange(121)
    still = [go.Scatter(x=across, y=films[0][1] / highest, mode="lines", line=dict(color="#9aa5b1", width=2, dash="dot"),
                        name="без поля", xaxis="x2", yaxis="y2", hoverinfo="skip")]

    def moving_at(step):
        snapshot, seen = films[step]
        picture = phase_colors(np.clip(np.abs(snapshot) / brightest, 0, 1) * np.exp(1j * np.angle(snapshot)))
        picture[39:42, np.abs(np.abs(across - 60) - 7) > 1] = 150
        return [go.Image(z=picture[first:last], y0=first, hoverinfo="skip"),
                go.Scatter(x=[60], y=[40], mode="markers", marker=dict(size=13, color=ORANGE, line=dict(color=INK, width=2)),
                           name="здесь заперто поле", hoverinfo="skip"),
                go.Scatter(x=across, y=seen / highest, mode="lines", line=dict(color=ORANGE, width=3),
                           name="с полем", xaxis="x2", yaxis="y2", hoverinfo="skip")]

    span = dict(range=[-0.5, 120.5])
    return animated(still, moving_at, degrees, 900, caption="поле в стенке: {}°", frame_ms=220,
                    xaxis=HIDDEN_AXIS | span, yaxis=HIDDEN_AXIS | dict(range=[first - 0.5, last - 0.5], scaleanchor="x",
                                                                     domain=[0.36, 1]),
                    xaxis2=span | dict(anchor="y2", showticklabels=False, title="место на экране"),
                    yaxis2=dict(anchor="x2", domain=[0, 0.28], range=[0, 1.08], showticklabels=False,
                                title="вероятность"))


def own_colour_in_every_pixel():
    """Перекраска меняет цвета пикселей и правила между ними, а обходы клеток остаются прежними."""
    side = 7
    centre = np.arange(side) - (side - 1) / 2
    flux = np.radians(120) * np.exp(-(centre**2 + centre[:, None] ** 2) / 4)
    rules = quantum.comparison_rules(flux)
    angles = np.random.default_rng(11).uniform(-np.pi, np.pi, size=(side + 1, side + 1))
    strengths = np.linspace(0, 1, 51)
    cell_x, cell_y = [values.ravel() for values in np.meshgrid(np.arange(side), np.arange(side))]

    def moving_at(step):
        colours = np.exp(1j * strengths[step] * angles)
        across, up = quantum.repaint(*rules, colours)
        # пиксели стоят в чётных клетках картинки, правила — между ними, углы клеток пустые
        board = np.full((2 * side + 1, 2 * side + 1, 3), 255, dtype=np.uint8)
        board[::2, ::2] = phase_colors(colours)
        board[::2, 1::2] = phase_colors(0.55 * across)
        board[1::2, ::2] = phase_colors(0.55 * up)
        around = quantum.loops(across, up)
        degrees = np.degrees(np.angle(around)).ravel().round(6)
        return [go.Image(z=board, hoverinfo="skip"),
                go.Image(z=phase_colors(0.8 * around), hoverinfo="skip", xaxis="x2", yaxis="y2"),
                go.Scatter(x=cell_x, y=cell_y, mode="text", text=[f"{degree:.0f}°" for degree in degrees],
                           textfont=dict(color="#ffffff", size=12), showlegend=False, hoverinfo="skip",
                           xaxis="x2", yaxis="y2")]

    return animated([], moving_at, 100 * strengths, 1060, caption="перекраска: {:.0f}%", frame_ms=90,
                    xaxis=HIDDEN_AXIS | dict(range=[-0.5, 2 * side + 0.5], title="пиксели и правила между ними"),
                    yaxis=HIDDEN_AXIS | dict(range=[-0.5, 2 * side + 0.5], domain=[0.54, 1], scaleanchor="x"),
                    xaxis2=HIDDEN_AXIS | dict(range=[-0.5, side - 0.5], anchor="y2", title="обход каждой клетки: поле"),
                    yaxis2=HIDDEN_AXIS | dict(range=[-0.5, side - 0.5], domain=[0, 0.46], scaleanchor="x2"))


def now_line():
    """Место × время, окрашенное стоячей частицей; наклон линии «сейчас» превращает ровный цвет в полосы."""
    mass, reach, speeds = 4, 7, np.linspace(0, 0.8, 41)
    around = np.linspace(-reach, reach, 211)
    step = around[1] - around[0]
    seen = np.linspace(-4, 4, 321)

    def colour(time):
        return np.exp(-1j * mass * time)

    world = phase_colors(0.9 * np.repeat(colour(around)[:, None], len(around), axis=1))
    still = [go.Image(z=world, x0=around[0], dx=step, y0=around[0], dy=step, hoverinfo="skip")] + [
        go.Scatter(x=[-reach, reach], y=[-side * reach, side * reach], mode="lines", showlegend=False,
                   line=dict(color="#ffffff", width=1.5, dash="dot"), hoverinfo="skip") for side in (-1, 1)]

    def moving_at(number):
        x, t = quantum.events_seen(speeds[number], seen, 0)
        ends = [0, -1]
        return [go.Scatter(x=x[ends], y=t[ends], mode="lines", line=dict(color=INK, width=9), showlegend=False,
                           hoverinfo="skip"),
                go.Scatter(x=x[ends], y=t[ends], mode="lines", line=dict(color="#ffffff", width=4), showlegend=False,
                           hoverinfo="skip"),
                go.Image(z=phase_colors(0.9 * colour(t))[None], x0=seen[0], dx=seen[1] - seen[0], hoverinfo="skip",
                         xaxis="x2", yaxis="y2")]

    captions = [f"скорость {speed:.2f}, импульс {mass * speed / np.sqrt(1 - speed**2):.1f}" for speed in speeds]
    span = HIDDEN_AXIS | dict(range=[-reach, reach], zeroline=False)
    return animated(still, moving_at, captions, 860, caption="{}", frame_ms=110,
                    xaxis=span | dict(title="место"), yaxis=span | dict(title="время", scaleanchor="x", domain=[0.3, 1]),
                    xaxis2=HIDDEN_AXIS | dict(range=[-4, 4], anchor="y2", title="монитор летящего «сейчас»"),
                    yaxis2=dict(showgrid=False, showticklabels=False, range=[-0.5, 0.5], anchor="x2",
                                domain=[0, 0.14]))


SOUND_RATE = 22050


@cache
def one_note_then_two():
    """Дорожка пикселя частицы в яме, секунды и амплитуда: одна энергия, пауза, две энергии."""
    # в точке x = 1/√2 обе ноты осциллятора одинаково громкие, и биения доходят до полной тишины
    line = Line(-5 * np.sqrt(2), 5 * np.sqrt(2), 101)
    system, pixel = line.particle(quantum.harmonic), 55
    ground, first = system.eigenvectors[:, 0], system.eigenvectors[:, 1]
    beats_per_second = 1.5
    parts = [quantum.pixel_track(system, state, pixel,
                                 2 * np.pi * beats_per_second * np.arange(seconds * SOUND_RATE) / SOUND_RATE)
             for state, seconds in ((ground, 4), ((ground + first) / np.sqrt(2), 6))]
    track = np.concatenate([parts[0], np.zeros(SOUND_RATE // 2), parts[1]])
    return np.arange(len(track)) / SOUND_RATE, track


def pixel_sound():
    """Проигрыватель: левый канал — вещественная часть, правый — мнимая."""
    seconds, track = one_note_then_two()
    # общий тон 300 Гц прибавлен ко всем энергиям: вероятности от него не меняются, зато ноты слышны
    heard = track * np.exp(-2j * np.pi * 300 * seconds)
    # края звука сглажены на 15 мс, иначе динамик щёлкает
    ramp = int(0.015 * SOUND_RATE)
    smooth = np.convolve(track != 0, np.ones(ramp) / ramp, mode="same")
    smooth[:ramp] *= np.linspace(0, 1, ramp)
    smooth[-ramp:] *= np.linspace(1, 0, ramp)
    channels = np.column_stack([heard.real, heard.imag]) * smooth[:, None]
    file = BytesIO()
    wavfile.write(file, SOUND_RATE, np.int16(channels / np.abs(track).max() * 0.6 * 32767))
    return file.getvalue()


def pixel_loudness():
    """Вероятность в пикселе во времени — громкость той же дорожки."""
    seconds, track = (values[::147] for values in one_note_then_two())
    chances = np.abs(track) ** 2
    figure = go.Figure(go.Scatter(x=seconds, y=chances / chances.max(), mode="lines", fill="tozeroy",
                                  line=dict(color=ORANGE, width=3), showlegend=False, hoverinfo="skip"))
    for middle, name in ((2, "одна нота"), (7.5, "две ноты")):
        figure.add_annotation(x=middle, y=1.12, text=name, showarrow=False)
    return styled(figure, 320, xaxis=dict(title="секунды", range=[0, 10.5]),
                  yaxis=dict(title="вероятность", range=[0, 1.25], showticklabels=False))


def cube_and_spin():
    """Один и тот же поворот от 0 до 720°: кубик возвращается за оборот, спин — только за два."""
    degrees = np.arange(0, 721, 10)
    turns = [quantum.spin_turn(np.radians(angle)) for angle in degrees]
    sideways = np.array([1, 1]) / np.sqrt(2)
    corners = np.array([[x, y, z] for x in (-1, 1) for y in (-1, 1) for z in (-1, 1)])
    # грань — четыре угла с одинаковой координатой, разрезанные на два треугольника
    faces = [np.flatnonzero(corners[:, axis] == side) for axis in range(3) for side in (-1, 1)]
    triangles = np.array([triangle for face in faces for triangle in (face[[0, 1, 2]], face[[1, 2, 3]])])
    paint = np.repeat(["#e34948", "#f2a600", "#2a78d6", "#1baf7a", "#8a5cd6", "#ffffff"], 2)
    edges = [(first, second) for first in range(8) for second in range(first)
             if np.sum(corners[first] != corners[second]) == 1]
    graph = dict(xaxis="x2", yaxis="y2", hoverinfo="skip")
    likeness = [("кубик", AQUA, np.cos(np.radians(degrees))),
                ("спин", ORANGE, [np.vdot(sideways, turn @ sideways).real for turn in turns])]
    still = [go.Scatter(x=degrees, y=curve, mode="lines", line=dict(color=color, width=3), name=name, **graph)
             for name, color, curve in likeness]

    def moving_at(step):
        turned = corners @ quantum.cube_turn(turns[step]).T
        frame = np.array([point for edge in edges for point in (*turned[list(edge)], [np.nan] * 3)])
        spin = turns[step] @ sideways
        return [go.Mesh3d(x=turned[:, 0], y=turned[:, 1], z=turned[:, 2], i=triangles[:, 0], j=triangles[:, 1],
                          k=triangles[:, 2], facecolor=paint, flatshading=True, hoverinfo="skip",
                          lighting=dict(ambient=1, diffuse=0, specular=0)),
                go.Scatter3d(x=frame[:, 0], y=frame[:, 1], z=frame[:, 2], mode="lines", showlegend=False,
                             line=dict(color=INK, width=4), hoverinfo="skip"),
                go.Image(z=phase_colors(spin * np.sqrt(2)).reshape(2, 1, 3), hoverinfo="skip"),
                *[go.Scatter(x=[degrees[step]], y=[curve[step]], mode="markers", showlegend=False,
                             marker=dict(color=color, size=13, line=dict(color=INK, width=1)), **graph)
                  for _, color, curve in likeness]]

    hidden = dict(range=[-1.5, 1.5], visible=False)
    return animated(still, moving_at, degrees, 880, caption="поворот: {}°", frame_ms=90,
                    scene=scene(dict(x=2.0, y=1.5, z=1.2), xaxis=hidden, yaxis=hidden, zaxis=hidden)
                    | dict(aspectmode="cube", domain=dict(x=[0, 0.58], y=[0.5, 1])),
                    xaxis=HIDDEN_AXIS | dict(domain=[0.68, 1], range=[-0.5, 0.5], title="электрон"),
                    yaxis=HIDDEN_AXIS | dict(domain=[0.55, 1], range=[1.5, -0.5], scaleanchor="x"),
                    xaxis2=dict(anchor="y2", range=[-15, 735], tickvals=[0, 180, 360, 540, 720],
                                title="поворот, градусы"),
                    yaxis2=dict(anchor="x2", domain=[0, 0.38], range=[-1.15, 1.15], tickvals=[-1, 0, 1],
                                title="похож на начало"))


def circle_through_table():
    """Круг единичных векторов до и после умножения на таблицу; площадь образа растёт вместе с запутанностью."""
    tables = [quantum.real_table(openness) for openness in np.linspace(0, np.pi / 4, 46)]
    around = np.linspace(0, 2 * np.pi, 49)
    circle = np.array([np.cos(around), np.sin(around)])
    colors = [f"rgb({red},{green},{blue})" for red, green, blue in phase_colors(0.85 * np.exp(1j * around))]
    share = [2 * abs(np.linalg.det(table)) for table in tables]
    bits = [quantum.shannon(np.linalg.svd(table, compute_uv=False) ** 2) for table in tables]
    graph = dict(xaxis="x3", yaxis="y3", hoverinfo="skip", showlegend=False)

    def ring(points, **where):
        return go.Scatter(x=points[0], y=points[1], mode="lines+markers", line=dict(color="#c3ccd6", width=2),
                          marker=dict(color=colors, size=8), showlegend=False, hoverinfo="skip", **where)

    still = [ring(circle), go.Scatter(x=share, y=bits, mode="lines", line=dict(color=ORANGE, width=3), **graph)]

    def moving_at(step):
        return [ring(tables[step] @ circle, xaxis="x2", yaxis="y2"),
                go.Scatter(x=[share[step]], y=[bits[step]], mode="markers",
                           marker=dict(color=ORANGE, size=14, line=dict(color=INK, width=1)), **graph)]

    captions = ["таблица {:.2f}, {:.2f} / {:.2f}, {:.2f}".format(*(table.ravel().round(9) + 0.0)) for table in tables]
    span = dict(range=[-1.12, 1.12], showticklabels=False, constrain="domain", zeroline=True, zerolinecolor=GRID)
    return animated(still, moving_at, captions, 860, caption="{}", frame_ms=110,
                    xaxis=span | dict(domain=[0, 0.47], title="круг до таблицы"),
                    yaxis=span | dict(domain=[0.55, 1], scaleanchor="x"),
                    xaxis2=span | dict(domain=[0.53, 1], anchor="y2", title="после таблицы"),
                    yaxis2=span | dict(domain=[0.55, 1], anchor="x2", scaleanchor="x2"),
                    xaxis3=dict(anchor="y3", range=[-0.04, 1.04], title="площадь, доля от наибольшей"),
                    yaxis3=dict(anchor="x3", domain=[0, 0.38], range=[-0.06, 1.1], title="биты"))


def lines_become_curve():
    """Нули определителя смеси слоёв куба 3×3×3: три прямые, которые при включении b = c гладко расходятся."""
    strengths = np.linspace(0, 0.96, 49)
    corners = np.exp(1j * (np.pi / 2 + 2 * np.pi * np.arange(3) / 3))
    across = np.linspace(-2.6, 2.6, 300)
    right, up = np.meshgrid(across, across)
    # веса слоёв с суммой 1: в углах треугольника включён только один слой
    weights = np.array([1 + 2 * (right * corner.real + up * corner.imag) for corner in corners]) / 3

    def moving_at(step):
        cube = quantum.three_part_cube(1, strengths[step], strengths[step])
        pieces = contourpy.contour_generator(across, across, quantum.layer_determinant(cube, weights)).lines(0)
        curve = np.concatenate([[*piece[:, 0] + 1j * piece[:, 1], np.nan] for piece in pieces])
        return [go.Scatter(x=curve.real, y=curve.imag, mode="lines", line=dict(color=BLUE, width=4),
                           showlegend=False, hoverinfo="skip")]

    sides = np.array([point for start, end in zip(corners, np.roll(corners, -1))
                      for point in (start + 3 * (start - end), end + 3 * (end - start), np.nan)])
    still = [go.Scatter(x=sides.real, y=sides.imag, mode="lines", line=dict(color="#9aa5b1", width=1.5, dash="dot"),
                        showlegend=False, hoverinfo="skip"),
             go.Scatter(x=corners.real, y=corners.imag, mode="markers+text", marker=dict(color=INK, size=8),
                        text=["слой 1", "слой 2", "слой 3"], textposition=["middle right", "top left", "top right"],
                        showlegend=False, hoverinfo="skip")]
    span = HIDDEN_AXIS | dict(range=[-2.4, 2.4], zeroline=False)
    return animated(still, moving_at, strengths, 800, caption="b = c = {:.2f}", frame_ms=110,
                    xaxis=span, yaxis=span | dict(scaleanchor="x"))


def depth_from_entanglement():
    """Пиксели на краю круга: дуга под куском тем глубже и длиннее, чем сильнее кусок запутан с остальными."""
    count = 66
    lengths = np.arange(2, count - 1, 2)
    rim = 1j * np.exp(2j * np.pi * np.arange(count) / count)
    linked, loose = [quantum.piece_entanglement(quantum.pixel_ring(count, weak), lengths) for weak in (1, 0.4)]
    along = 1j * np.tanh(np.linspace(-5, 5, 81))

    def arc(length):
        """Кратчайшая линия искривлённого круга: диаметр, сдвинутый движением самого круга к куску."""
        nearest = np.tan(np.pi / 4 - np.pi * length / count / 2)
        middle = 1j * np.exp(1j * np.pi * (length - 1) / count)
        return middle * (along + nearest) / (1 + nearest * along)

    circle = np.exp(1j * np.linspace(0, 2 * np.pi, 181))
    graph = dict(xaxis="x2", yaxis="y2", hoverinfo="skip")
    still = [go.Scatter(x=circle.real, y=circle.imag, mode="lines", fill="toself", fillcolor="#eef3f8",
                        line=dict(color=GRID, width=1), showlegend=False, hoverinfo="skip"),
             go.Scatter(x=lengths, y=quantum.arc_bits(count, lengths), mode="lines", name="длина дуги",
                        line=dict(color=INK, width=2), **graph),
             go.Scatter(x=lengths, y=linked, mode="markers", name="запутанность куска",
                        marker=dict(color=ORANGE, size=7), **graph),
             go.Scatter(x=lengths, y=loose, mode="lines+markers", name="если связи ослабить",
                        line=dict(color=AQUA, width=2), marker_size=5, **graph)]

    def moving_at(step):
        length = lengths[step]
        earlier = np.concatenate([[*arc(shorter), np.nan] for shorter in lengths[:step + 1]])
        current = arc(length)
        colors = np.where(np.arange(count) < length, ORANGE, "#9aa5b1")
        return [go.Scatter(x=earlier.real, y=earlier.imag, mode="lines", line=dict(color="#a9c4e4", width=1),
                           showlegend=False, hoverinfo="skip"),
                go.Scatter(x=current.real, y=current.imag, mode="lines", line=dict(color=BLUE, width=4),
                           showlegend=False, hoverinfo="skip"),
                go.Scatter(x=rim.real, y=rim.imag, mode="markers", marker=dict(color=colors, size=8),
                           showlegend=False, hoverinfo="skip"),
                go.Scatter(x=[length], y=[linked[step]], mode="markers", showlegend=False,
                           marker=dict(color=BLUE, size=14, line=dict(color=INK, width=1)), **graph)]

    span = HIDDEN_AXIS | dict(range=[-1.06, 1.06], zeroline=False)
    return animated(still, moving_at, lengths, 1000, caption="пикселей в куске: {}", frame_ms=220,
                    xaxis=span, yaxis=span | dict(scaleanchor="x", domain=[0.4, 1]),
                    xaxis2=dict(anchor="y2", title="пикселей в куске", range=[0, count]),
                    yaxis2=dict(anchor="x2", domain=[0, 0.3], range=[0, 2.9], title="биты"))


def clock_and_particle():
    """Целое «часы × частица» не меняется; ползунок выбирает строку — показание часов, и в строках частица качается."""
    line, readings = quantum.Line(-8, 8, 64), 64
    system = line.particle(quantum.harmonic)
    whole = quantum.clock_monitor(system, line.wave_packet(3, np.sqrt(0.5), 0), 2 * np.pi, readings)
    chances = np.abs(whole) ** 2
    pixel = np.arange(line.count)
    still = [go.Image(z=phase_colors(whole / np.abs(whole).max()), hoverinfo="skip")]

    def moving_at(step):
        return [go.Scatter(x=[-0.5, 63.5], y=[step, step], mode="lines", line=dict(color="#ffffff", width=3),
                           showlegend=False, hoverinfo="skip"),
                go.Scatter(x=pixel, y=chances[step] / chances.max(), mode="lines", fill="tozeroy",
                           line=dict(color=ORANGE, width=3), showlegend=False, hoverinfo="skip",
                           xaxis="x2", yaxis="y2")]

    span = dict(range=[-0.5, 63.5])
    return animated(still, moving_at, np.arange(readings), 960, caption="часы показывают: {}", frame_ms=70,
                    xaxis=HIDDEN_AXIS | span | dict(title="место частицы"),
                    yaxis=HIDDEN_AXIS | span | dict(title="показание часов", scaleanchor="x", domain=[0.36, 1]),
                    xaxis2=span | dict(anchor="y2", showticklabels=False, title="место частицы в этой строке"),
                    yaxis2=dict(anchor="x2", domain=[0, 0.26], range=[0, 1.15], title="вероятность",
                                showticklabels=False))


def shannon_and_von_neumann():
    """Крутим оси одной частицы: Шеннон меняется вместе с диагональю, фон Нейман — его наименьшее значение."""
    degrees = np.arange(0, 91, 1.5)
    states = [("суперпозиция", ORANGE, quantum.density(np.array([1, 1]) / np.sqrt(2))),
              ("частица из пары", AQUA, quantum.first_particle(quantum.density(quantum.PHOTON_PAIR)))]
    cos, sin = np.cos(np.radians(degrees)), np.sin(np.radians(degrees))
    turns = np.array([[cos, sin], [-sin, cos]]).transpose(2, 0, 1)
    films = [turns @ rho @ turns.transpose(0, 2, 1) for _, _, rho in states]
    bits = [[quantum.shannon(np.diag(rho)) for rho in film] for film in films]
    graph = dict(xaxis="x3", yaxis="y3", hoverinfo="skip")
    still = []
    for (name, color, rho), curve in zip(states, bits):
        still += [go.Scatter(x=degrees, y=curve, mode="lines", line=dict(color=color, width=3),
                             name=f"{name}: Шеннон", **graph),
                  go.Scatter(x=[0, 90], y=[quantum.von_neumann(rho)] * 2, mode="lines",
                             line=dict(color=color, width=2, dash="dash"), name=f"{name}: фон Нейман", **graph)]

    def moving_at(step):
        matrices = [trace for number, film in enumerate(films, start=1)
                    for trace in pixels(film[step].ravel().astype(complex),
                                        [f"{value:.2f}" for value in film[step].ravel().round(9) + 0.0],
                                        xaxis=f"x{number}", yaxis=f"y{number}")]
        return matrices + [go.Scatter(x=[degrees[step]], y=[curve[step]], mode="markers", showlegend=False,
                                      marker=dict(color=color, size=13, line=dict(color=INK, width=1)), **graph)
                           for (_, color, _), curve in zip(states, bits)]

    layout = {}
    for number, (name, _, _) in enumerate(states, start=1):
        left = 0.53 * (number - 1)
        layout[f"xaxis{number}"] = HIDDEN_AXIS | dict(range=[-0.5, 1.5], domain=[left, left + 0.47],
                                                      anchor=f"y{number}", title=name)
        layout[f"yaxis{number}"] = HIDDEN_AXIS | dict(range=[1.5, -0.5], domain=[0.58, 1], anchor=f"x{number}",
                                                      scaleanchor=f"x{number}")
    return animated(still, moving_at, degrees, 860, caption="поворот осей: {:.0f}°", frame_ms=90, **layout,
                    xaxis3=dict(range=[-2, 92], anchor="y3", title="поворот осей, градусы", tickvals=[0, 45, 90]),
                    yaxis3=dict(range=[-0.06, 1.1], domain=[0, 0.42], anchor="x3", title="биты"))


def density_matrices():
    """Матрицы плотности: запутанная пара, она же без разностей фаз (монеты) и одна частица из пары."""
    angles = np.linspace(0, np.pi / 4, 46)
    pair_names, single_names = ["A1 B1", "A1 B2", "A2 B1", "A2 B2"], ["A1", "A2"]

    def matrices(angle):
        pair = quantum.density(np.array([np.cos(angle), 0, 0, np.sin(angle)]))
        return pair, quantum.without_phases(pair), quantum.first_particle(pair)

    def moving_at(step):
        return [trace for number, rho in enumerate(matrices(angles[step]), start=1)
                for trace in pixels(rho.ravel().astype(complex), [f"{value:.2f}" for value in rho.ravel()],
                                    xaxis=f"x{number}", yaxis=f"y{number}")]

    purities = [[np.trace(rho @ rho) for rho in matrices(angle)] for angle in angles]
    captions = [f"чистота: пара {pair:.2f}, частица {single:.2f}"
                for pair, _, single in purities]
    layout = {}
    for number, (title, names, bottom, top) in enumerate([
            ("запутанная пара: проектор", pair_names, 0.7, 1), ("две монеты: фаз нет", pair_names, 0.32, 0.62),
            ("одна частица из пары", single_names, 0, 0.24)], start=1):
        ticks = dict(showticklabels=True, tickvals=list(range(len(names))), ticktext=names)
        edge = len(names) - 0.5
        layout[f"xaxis{number}"] = HIDDEN_AXIS | ticks | dict(range=[-0.5, edge], anchor=f"y{number}", title=title)
        layout[f"yaxis{number}"] = HIDDEN_AXIS | ticks | dict(range=[edge, -0.5], domain=[bottom, top],
                                                              scaleanchor=f"x{number}")
    return animated([], moving_at, captions, 1400, caption="{}", frame_ms=110, **layout)


HIDDEN_AXIS = dict(showgrid=False, showticklabels=False, constrain="domain")


def flow_arrows(flow_x, flow_y, **axes):
    """Стрелки потока поверх монитора, по одной на 4×4 пикселя; длина 1 потока — один пиксель экрана."""
    row, column = np.mgrid[2:flow_x.shape[0]:4, 2:flow_x.shape[1]:4]
    right, down = flow_x[row, column].ravel(), flow_y[row, column].ravel()
    visible = np.where(np.hypot(right, down) > 0.4, 1, np.nan)
    x, y = column.ravel() * visible, row.ravel() * visible
    gap = np.full(len(x), np.nan)
    white = dict(showlegend=False, hoverinfo="skip") | axes
    return [go.Scatter(white, x=np.column_stack([x, x + right, gap]).ravel(), mode="lines",
                       y=np.column_stack([y, y + down, gap]).ravel(), line=dict(color="#ffffff", width=1.5)),
            go.Scatter(white, x=x + right, y=y + down, mode="markers",
                       marker=dict(symbol="arrow", size=8, color="#ffffff",
                                   angle=np.degrees(np.arctan2(right, -down))))]


def momentum_monitor():
    """Две свободные частицы на мониторе 65×33: средний импульс 0 — пятно на месте, 3 — радуга, и пятно едет."""
    # мир вдвое шире экрана, чтобы пакет не отражался от края
    line, times, momentum = Line(-16, 16, 129), np.linspace(0, 3.2, 65), 3
    free, columns, rows = line.particle(np.zeros_like), slice(32, 97), slice(48, 81)

    def film(center, momentum):
        return free.evolve(line.wave_packet(center, width=1.1, momentum=momentum), times)

    across = film(center=0, momentum=0)
    brightest = np.abs(across).max() ** 2

    def picture(along_x, step, arrow_scale, **axes):
        a, b = along_x[step], across[step]
        amplitudes = np.outer(b[rows], a[columns]) / brightest
        flow_x = np.outer(np.abs(b[rows]) ** 2, line.current(a)[columns])
        flow_y = np.outer(line.current(b)[rows], np.abs(a[columns]) ** 2)
        scale = arrow_scale / (momentum * brightest**2)
        return [go.Image(z=phase_colors(amplitudes), hoverinfo="skip", **axes),
                *flow_arrows(scale * flow_x, scale * flow_y, **axes)]

    resting, moving = film(center=0, momentum=0), film(center=-4.8, momentum=momentum)

    def moving_at(step):
        return picture(resting, step, 40) + picture(moving, step, 5, xaxis="x2", yaxis="y2")

    wide, tall = HIDDEN_AXIS | dict(range=[-0.5, 64.5]), HIDDEN_AXIS | dict(range=[32.5, -0.5])
    return animated([], moving_at, times, 860, frame_ms=90,
                    xaxis=wide | dict(anchor="y", title="средний импульс 0, стрелки ×8"),
                    yaxis=tall | dict(domain=[0.55, 1], scaleanchor="x"),
                    xaxis2=wide | dict(anchor="y2", title=f"средний импульс {momentum} вправо"),
                    yaxis2=tall | dict(domain=[0, 0.45], scaleanchor="x2"))


def exact_place_or_speed():
    """Три начала: один пиксель, пятно с полосами, полосы без края; яркость каждого кадра подогнана по максимуму."""
    line, times, momentum = Line(-48, 48, 385), np.linspace(0, 3, 61), 3
    free, x = line.particle(np.zeros_like), line.positions
    columns, rows = slice(160, 225), slice(176, 209)

    def film(state):
        return free.evolve(state, times)

    one_pixel = film(np.eye(line.count)[line.count // 2])
    spot = film(line.wave_packet(-4.5, width=1.5, momentum=momentum)), film(line.wave_packet(0, 1.5, 0))
    # плоская волна бесконечна, на отрезок не помещается, поэтому берётся её точная формула
    stripes = np.exp(1j * (momentum * x - momentum**2 / 2 * times[:, None])), np.ones((len(times), len(x)))
    films = [(one_pixel, one_pixel), spot, stripes]

    def moving_at(step):
        pictures = []
        for number, (along, across) in enumerate(films, start=1):
            amplitudes = np.outer(across[step, rows], along[step, columns])
            pictures.append(go.Image(z=phase_colors(amplitudes / np.abs(amplitudes).max()), hoverinfo="skip",
                                     xaxis=f"x{number}", yaxis=f"y{number}"))
        return pictures

    names = ["место точное, скорость любая", "место и скорость примерно", "скорость точная, места нет"]
    axes = {}
    for number, (name, bottom) in enumerate(zip(names, (0.72, 0.36, 0)), start=1):
        axes[f"xaxis{number}"] = HIDDEN_AXIS | dict(range=[-0.5, 64.5], anchor=f"y{number}", title=name)
        axes[f"yaxis{number}"] = HIDDEN_AXIS | dict(range=[32.5, -0.5], domain=[bottom, bottom + 0.28],
                                                    scaleanchor=f"x{number}")
    return animated([], moving_at, times, 1080, frame_ms=100, **axes)


WALL_HEIGHT, THICK_WALL, THIN_WALL = 12, 0.8, 0.12


def wall_potential(thickness):
    """Стена у x = 3 почти втрое выше энергии волны (4,5); thickness — масштаб её толщины."""
    return lambda x: WALL_HEIGHT / np.cosh((x - 3) / thickness) ** 2


def wave_on_mesh(potential, times, momentum=3, step=4):
    """(x, y, волны вдоль x, волны вдоль y) пакета; счёт идёт в step раз подробнее, чем рисунок."""
    line = Line(-16, 16, 1025)
    x, y = (line.positions[np.abs(line.positions) <= reach][::step] for reach in (8, 4))
    films = []
    for shape, center, push, shown in [(potential, -4.8, momentum, x), (np.zeros_like, 0, 0, y)]:
        packet = line.wave_packet(center, width=1.1, momentum=push)
        states = line.particle(shape).evolve(packet, times)
        films.append(states[:, np.isin(line.positions, shown)])
    return x, y, *films


def mesh_film(potential, times, scene_name="scene"):
    """Кадры плотного неподвижного меша: высота Re ψ, бусина закреплена в узле x = y = 0."""
    x, y, along, across = wave_on_mesh(potential, times)
    height = np.einsum("ty,tx->tyx", across, along).real / np.abs(across).max() ** 2
    middle = len(y) // 2, len(x) // 2
    net = dict(show=True, size=0.25, color="#8a8a8a", width=1)
    # те же цвета, что на мониторе: фаза 0 красная, π голубая
    colors = [[0, "#00ffff"], [0.5, "#202020"], [1, "#ff0000"]]

    def moving_at(step):
        return [go.Surface(x=x, y=y, z=height[step], cmin=-1, cmax=1, colorscale=colors, showscale=False,
                           hoverinfo="skip", scene=scene_name,
                           contours=dict(x=net | dict(start=-8, end=8), y=net | dict(start=-4, end=4))),
                go.Scatter3d(x=[0], y=[0], z=[height[step][middle] + 0.06], mode="markers", hoverinfo="skip",
                             name="закреплённая бусина", showlegend=scene_name == "scene", scene=scene_name,
                             marker=dict(color="#f2a600", size=9, line=dict(color=INK, width=1)))]

    return moving_at


def mesh_scene(reach, **layout):
    return scene(dict(x=-0.5, y=-1.9, z=1.1), xaxis=dict(range=[-8, 8], showticklabels=False, title="x"),
                 yaxis=dict(range=[-4, 4], showticklabels=False, title="y"),
                 zaxis=dict(range=[-reach, reach], showticklabels=False, title="волна")) | dict(
        aspectmode="manual", aspectratio=dict(x=1.6, y=0.8, z=0.45)) | layout


def wave_over_mesh():
    times = np.linspace(0, 3.2, 65)
    return animated([], mesh_film(np.zeros_like, times), times, 660, frame_ms=90, scene=mesh_scene(1.1))


def skewed_monitor():
    """Одно пятно дважды: в прямых осях оно вытягивается в диагональ, в перекошенных остаётся круглым."""
    links, x = np.linspace(0, 0.9, 46), np.linspace(-6, 6, 97)
    right, up = np.meshgrid(x, x)
    plane = np.stack([right, up])
    pairs = [(2, 2, "#ee7fac", "точка A = 2, B = 2"), (2, -2, "#f2a600", "точка A = 2, B = −2")]

    def spot(a, b, link):
        return np.exp(-(a**2 + b**2 - 2 * link * a * b) / 4 + 0.8j * a)

    def axis_line(axis, name, **where):
        tip = 4.8 * axis / np.linalg.norm(axis)
        return go.Scatter(x=[-tip[0], tip[0]], y=[-tip[1], tip[1]], mode="lines+text", text=["", f"<b>{name}</b>"],
                          textposition="top left", textfont=dict(color="#ffffff", size=17), hoverinfo="skip",
                          line=dict(color="#d0d0d0", width=2), showlegend=False, **where)

    def panel(axes, link, **where):
        a, b = np.einsum("ij,jkl->ikl", axes, plane)
        traces = [go.Image(z=phase_colors(spot(a, b, link)), x0=x[0], dx=x[1] - x[0], y0=x[0], dy=x[1] - x[0],
                           hoverinfo="skip", **where),
                  axis_line(axes[0], "A", **where), axis_line(axes[1], "B", **where)]
        for pair_a, pair_b, color, name in pairs:
            place = np.linalg.solve(axes, [pair_a, pair_b])
            # тени точки на обе оси — это и есть её координаты
            feet = [axis * (place @ axis) / (axis @ axis) for axis in axes]
            path = np.array([feet[0], place, feet[1]])
            traces.append(go.Scatter(x=path[:, 0], y=path[:, 1], mode="lines+markers", hoverinfo="skip", name=name,
                                     line=dict(color=color, width=1.5, dash="dot"), showlegend=not where,
                                     marker=dict(color=color, size=[0, 11, 0], line=dict(color=INK, width=1)),
                                     **where))
        return traces

    def moving_at(step):
        link = links[step]
        return panel(np.eye(2), link) + panel(quantum.skewed_axes(link), link, xaxis="x2", yaxis="y2")

    names = [f"связь {link:.2f}, угол между осями {np.degrees(np.arccos(link)):.0f}°" for link in links]
    span = HIDDEN_AXIS | dict(range=[-6, 6])
    return animated([], moving_at, names, 1120, caption="{}", frame_ms=110,
                    xaxis=span | dict(anchor="y", title="прямые оси: диагональ"),
                    yaxis=span | dict(domain=[0.54, 1], scaleanchor="x"),
                    xaxis2=span | dict(anchor="y2", title="перекошенные оси: круг"),
                    yaxis2=span | dict(domain=[0, 0.46], scaleanchor="x2"))


def layers_along_depth():
    """Запутанный монитор 64×64 разложен на слои вдоль Z; ползунок добавляет слои, внизу их сумма."""
    x, count = -7.875 + 0.25 * np.arange(64), 8
    pair = quantum.linked_pair(x, 0.9)
    layers = quantum.depth_layers(pair)[:count]
    brightest = np.abs(layers).max()
    gathered = np.cumsum(np.sum(layers**2, axis=(1, 2)))
    a, b = np.meshgrid(x, x)
    # слои вещественные: фаза 0 красная, π голубая, как на мониторе
    colors = [[0, "#00ffff"], [0.5, "#000000"], [1, "#ff0000"]]

    def moving_at(step):
        cards = [go.Surface(x=np.full(a.shape, depth + 1), y=a, z=b, surfacecolor=layer / brightest, cmin=-1, cmax=1,
                            colorscale=colors, showscale=False, hoverinfo="skip", visible=depth <= step)
                 for depth, layer in enumerate(layers)]
        label = go.Scatter(x=[None], y=[None], mode="markers", marker=dict(color=INK, size=8), showlegend=True,
                           name=f"собрано {gathered[step]:.1%} вероятности")
        total = layers[:step + 1].sum(axis=0)
        return [*cards, go.Image(z=phase_colors(total / pair.max()), hoverinfo="skip"), label]

    span, side = dict(range=[-0.5, 63.5]), dict(range=[-8, 8], showticklabels=False)
    return animated([], moving_at, np.arange(1, count + 1), 1100, caption="слоёв: {}", frame_ms=900,
                    scene=scene(dict(x=-1.3, y=-1.9, z=0.7), xaxis=dict(title="глубина Z", range=[0.5, count + 0.5],
                                                                       dtick=1),
                                yaxis=side | dict(title="A"), zaxis=side | dict(title="B"))
                    | dict(aspectmode="manual", aspectratio=dict(x=1.9, y=0.8, z=0.8), domain=dict(y=[0.5, 1])),
                    xaxis=HIDDEN_AXIS | span | dict(title="сумма слоёв: место A"),
                    yaxis=HIDDEN_AXIS | span | dict(title="место B", scaleanchor="x", domain=[0, 0.46]))


def only_diagonal_remains():
    """Два монитора пар 4×4, где светится всё; поворот осей A и B оставляет один пиксель или диагональ."""
    side, progress = 4, np.linspace(0, 1, 61)
    noise = np.random.default_rng(3).normal(size=(4, side, side))
    entangled = quantum.normalized(noise[0] + 1j * noise[1])
    independent = quantum.normalized(np.outer(noise[2, 0] + 1j * noise[2, 1], noise[3, 0] + 1j * noise[3, 1]))
    names = [f"A{a} B{b}" for a in range(1, side + 1) for b in range(1, side + 1)]
    films = [quantum.turn_to_diagonal(pair, progress).reshape(len(progress), -1)
             for pair in (independent, entangled)]

    def moving_at(step):
        return screen(films[0][step], names) + screen(films[1][step], names, xaxis="x2", yaxis="y2")

    across, down = HIDDEN_AXIS | dict(range=[-0.5, 3.5]), HIDDEN_AXIS | dict(range=[3.5, -0.5])
    return animated([], moving_at, 100 * progress, 1060, caption="поворот осей: {:.0f}%", frame_ms=90,
                    xaxis=across | dict(anchor="y", title="независимые: остаётся один пиксель"),
                    yaxis=down | dict(domain=[0.54, 1], scaleanchor="x"),
                    xaxis2=across | dict(anchor="y2", title="запутанные: остаётся диагональ"),
                    yaxis2=down | dict(domain=[0, 0.46], scaleanchor="x2"))


def entangled_monitor():
    """Монитор «место A × место B»: без связи все строки одинаковы по форме, со связью появляется диагональ."""
    links, x = np.linspace(0, 0.9, 37), -7.875 + 0.25 * np.arange(64)
    chosen = [(20, ORANGE, "строка B = −3"), (43, AQUA, "строка B = +3")]

    def moving_at(step):
        pair = quantum.linked_pair(x, links[step])
        needed = quantum.products_needed(pair)
        rows = [go.Scatter(x=np.arange(64), y=pair[row] / pair[row].max(), xaxis="x2", yaxis="y2", hoverinfo="skip",
                           line=dict(color=color, width=3), name=name) for row, color, name in chosen]
        marks = [go.Scatter(x=[-0.5, 63.5], y=[row, row], mode="lines", line=dict(color=color, width=2),
                            showlegend=False, hoverinfo="skip") for row, color, _ in chosen]
        label = go.Scatter(x=[None], y=[None], mode="markers", marker=dict(color=INK, size=8),
                           name=f"нужно произведений: {needed:.1f}")
        # полосы фазы у A: импульс запутанности не создаёт
        stripes = pair * np.exp(1.5j * x)
        return [go.Image(z=phase_colors(stripes / pair.max()), hoverinfo="skip"), *marks, *rows, label]

    span = dict(range=[-0.5, 63.5])
    return animated([], moving_at, links, 960, caption="запутанность: {:.2f}", frame_ms=110,
                    xaxis=HIDDEN_AXIS | span | dict(title="место частицы A"),
                    yaxis=HIDDEN_AXIS | span | dict(title="место частицы B", scaleanchor="x", domain=[0.36, 1]),
                    xaxis2=span | dict(anchor="y2", showticklabels=False, title="место частицы A"),
                    yaxis2=dict(anchor="x2", domain=[0, 0.26], range=[0, 1.1], title="форма строки",
                                showticklabels=False))


def photon_pairs():
    """Общий монитор 2×2 двух фотонов: независимая пара и пара из одного атома, поляризаторы крутятся вместе."""
    degrees = np.arange(0, 91, 1.5)
    outcomes = ["A+ B+", "A+ B−", "A− B+", "A− B−"]
    independent = np.array([1, 0, 0, 0])

    def moving_at(step):
        angle = np.radians(degrees[step])
        return (screen(quantum.through_polarizers(independent, angle, angle), outcomes)
                + screen(quantum.through_polarizers(quantum.PHOTON_PAIR, angle, angle), outcomes,
                         xaxis="x2", yaxis="y2"))

    across, down = HIDDEN_AXIS | dict(range=[-0.5, 1.5]), HIDDEN_AXIS | dict(range=[1.5, -0.5])
    return animated([], moving_at, degrees, 940, caption="оба поляризатора: {:.0f}°", frame_ms=90,
                    xaxis=across | dict(anchor="y", title="два независимых фотона"),
                    yaxis=down | dict(domain=[0.55, 1], scaleanchor="x"),
                    xaxis2=across | dict(anchor="y2", title="два фотона из одного атома"),
                    yaxis2=down | dict(domain=[0, 0.45], scaleanchor="x2"))


def unit_sphere():
    around, polar = np.linspace(0, 2 * np.pi, 73), np.linspace(0, np.pi, 25)
    return go.Surface(x=np.outer(np.sin(polar), np.cos(around)), y=np.outer(np.sin(polar), np.sin(around)),
                      z=np.outer(np.cos(polar), np.ones_like(around)), opacity=0.12, showscale=False,
                      colorscale=[[0, MUTED], [1, MUTED]], hoverinfo="skip")


def big_monitor():
    """Туннелирование дважды: монитор 64×64 (пиксель — ось базиса) и тот же вектор на гиперсфере, его 3D-тень."""
    line, times, side = Line(-16, 16, 1025), np.linspace(0, 4.8, 97), 64
    # центры клеток размером 0,25 на поле от −8 до 8
    cells = np.searchsorted(line.positions, -7.875 + 0.25 * np.arange(side))
    along = line.particle(wall_potential(THIN_WALL)).evolve(line.wave_packet(-4.8, 1.1, 3), times)
    across = line.particle(np.zeros_like).evolve(line.wave_packet(0, 1.1, 0), times)
    overlaps = (along.conj() @ along.T) * (across.conj() @ across.T)
    angles = np.degrees(np.arccos(np.clip(np.abs(overlaps[0]), 0, 1)))
    # общая фаза физически не видна: убираем её, сделав ⟨ψ(t)|ψ(t+dt)⟩ вещественным
    common = np.append(0, np.cumsum(np.angle(np.diag(overlaps, k=1))))
    shadow = quantum.shadow_coordinates(overlaps * np.exp(1j * (common[:, None] - common)), 3)
    along, across = along[:, cells], across[:, cells]
    brightest = np.abs(across).max() ** 2

    edges = np.arange(side + 1) - 0.5
    ends, gap = np.tile([-0.5, side - 0.5, np.nan], side + 1), np.full(side + 1, np.nan)
    repeated = np.column_stack([edges, edges, gap]).ravel()
    wall_column = (3 + 8) / 0.25 - 0.5
    still = [go.Scatter(x=np.append(repeated, ends), y=np.append(ends, repeated), mode="lines", showlegend=False,
                        line=dict(color="#3a3a3a", width=0.6), hoverinfo="skip"),
             go.Scatter(x=[wall_column] * 2, y=[-0.5, side - 0.5], mode="lines", name="тонкая стена",
                        line=dict(color="#bdbdbd", width=5), hoverinfo="skip"),
             unit_sphere()]

    def moving_at(step):
        trail, tip = shadow[:step + 1], shadow[step]
        return [go.Image(z=phase_colors(np.outer(across[step], along[step]) / brightest), hoverinfo="skip"),
                go.Scatter3d(dict(zip("xyz", trail.T)), mode="lines", line=dict(color=AQUA, width=5),
                             name="путь вектора", hoverinfo="skip"),
                go.Scatter3d(stems(np.zeros((1, 3)), tip[None]), line=dict(color=BLUE, width=9), hoverinfo="skip",
                             name=f"вектор: длина 1, тень {np.linalg.norm(tip):.2f}, угол от начала {angles[step]:.0f}°")]

    span = dict(range=[-0.5, side - 0.5])
    axis = dict(range=[-1.05, 1.05], showticklabels=False, title="")
    return animated(still, moving_at, times, 1150, frame_ms=70, xaxis=HIDDEN_AXIS | span | dict(title="x"),
                    yaxis=HIDDEN_AXIS | span | dict(title="y", scaleanchor="x", domain=[0.47, 1]),
                    scene=scene(dict(x=1.1, y=1.1, z=0.7), xaxis=axis, yaxis=axis, zaxis=axis)
                    | dict(aspectmode="cube", domain=dict(y=[0, 0.42])))


def thick_and_thin_wall():
    """Одна волна и две стены одной высоты: толстая отражает всё, тонкая делит волну на две части."""
    times = np.linspace(0, 4.8, 65)
    walls, films = [], []
    for thickness, name in [(THICK_WALL, "scene"), (THIN_WALL, "scene2")]:
        # граница стены там, где её высота равна энергии волны
        half = thickness * np.arccosh(np.sqrt(WALL_HEIGHT / 4.5))
        corners = np.array([[x, y, z] for x in (3 - half, 3 + half) for y in (-4, 4) for z in (-1.5, 1.5)])
        walls.append(go.Mesh3d(dict(zip("xyz", corners.T)), alphahull=0, color=MUTED, opacity=0.45,
                               hoverinfo="skip", scene=name))
        films.append(mesh_film(wall_potential(thickness), times, name))
    return animated(walls, lambda step: films[0](step) + films[1](step), times, 1000, frame_ms=100,
                    scene=mesh_scene(1.7, domain=dict(x=[0, 1], y=[0.52, 1])), scene2=mesh_scene(1.7, domain=dict(x=[0, 1], y=[0, 0.48])))


def phase_cloud():
    """Свободный пакет в 3D на плотной сетке: шар радиуса 2σ вокруг центра, раскрашенный фазой ψ."""
    line, times, momentum = Line(-20, 20, 401), np.linspace(0, 3.2, 33), 3
    free, x = line.particle(np.zeros_like), line.positions

    def film(center, momentum):
        states = free.evolve(line.wave_packet(center, width=1.1, momentum=momentum), times)
        return states, np.unwrap(np.angle(states))

    (along, along_phase), (across, across_phase) = film(-4.8, momentum), film(0, 0)
    centers = np.abs(along) ** 2 @ x
    radii = 2 * np.sqrt(np.abs(across) ** 2 @ x**2)

    # полюса шара лежат на оси движения, поэтому кольца сетки совпадают со слоями фазы
    rings, sectors = 91, 36
    polar, around = np.linspace(0, np.pi, rings), 2 * np.pi * np.arange(sectors) / sectors
    ball = np.stack([np.repeat(np.cos(polar), sectors), np.outer(np.sin(polar), np.cos(around)).ravel(),
                     np.outer(np.sin(polar), np.sin(around)).ravel()])
    ring, sector = np.mgrid[:rings - 1, :sectors].reshape(2, -1)
    beside = (sector + 1) % sectors
    corner, next_ring = ring * sectors + sector, (ring + 1) * sectors + sector
    corner_beside, next_beside = ring * sectors + beside, (ring + 1) * sectors + beside
    triangles = np.hstack([[corner, next_ring, corner_beside], [corner_beside, next_ring, next_beside]])
    wheel = [[turn, "rgb({},{},{})".format(*phase_colors(np.exp(2j * np.pi * turn)))]
             for turn in np.linspace(0, 1, 25)]

    def moving_at(step):
        points = radii[step] * ball + np.array([[centers[step]], [0], [0]])
        middles = points[:, triangles].mean(axis=1)
        phase = (np.interp(middles[0], x, along_phase[step]) + np.interp(middles[1], x, across_phase[step])
                 + np.interp(middles[2], x, across_phase[step]))
        return [go.Mesh3d(dict(zip("xyz", points)) | dict(zip("ijk", triangles)), intensity=phase % (2 * np.pi),
                          intensitymode="cell", cmin=0, cmax=2 * np.pi, colorscale=wheel, showscale=False,
                          lighting=dict(ambient=0.9, diffuse=0.2, specular=0), hoverinfo="skip")]

    side = dict(range=[-5, 5], showticklabels=False)
    return animated([], moving_at, times, 660, frame_ms=120, scene=scene(
        dict(x=-0.6, y=-1.9, z=0.8), xaxis=dict(range=[-9, 9], showticklabels=False, title="x"),
        yaxis=side | dict(title="y"), zaxis=side | dict(title="z"))
        | dict(aspectmode="manual", aspectratio=dict(x=1.8, y=1, z=1)))


def energy_monitor():
    """Свет из одного пикселя: в базисе энергий меняется только цвет, в базисе мест — и яркость."""
    times = np.linspace(0, 20, 161)
    return two_monitors(*monitor_film(3, times), times)


def resting_particle():
    """Ровный монитор без наклона в состоянии наименьшей энергии: пятно симметрично и неподвижно."""
    times = np.linspace(0, 20, 161)
    row = quantum.chain(3, energy=1, hopping=-0.4).hamiltonian
    system = quantum.System(np.kron(row, np.eye(3)) + np.kron(np.eye(3), row))
    return two_monitors(system, system.evolve(system.eigenvectors[:, 0], times), times)


def two_monitors(system, states, times):
    """Одно состояние на двух мониторах: вверху пиксели — энергии, внизу — места."""
    tones = states @ system.eigenvectors.conj()
    energy_names = [f"E={energy:.1f}" for energy in system.energies]

    def moving_at(step):
        return (screen(tones[step], energy_names)
                + screen(states[step], range(1, states.shape[1] + 1), xaxis="x2", yaxis="y2"))

    across, down = HIDDEN_AXIS | dict(range=[-0.5, 2.5]), HIDDEN_AXIS | dict(range=[2.5, -0.5])
    return animated([], moving_at, times, 1000, frame_ms=90,
                    xaxis=across | dict(anchor="y", title="пиксели — энергии"),
                    yaxis=down | dict(domain=[0.54, 1], scaleanchor="x"),
                    xaxis2=across | dict(anchor="y2", title="пиксели — места"),
                    yaxis2=down | dict(domain=[0, 0.46], scaleanchor="x2"))


def hilbert_monitor():
    """Вектор из C⁹ целиком: каждому пикселю монитора 3×3 своя ось базиса, амплитуда перетекает к соседям."""
    side, times = 3, np.linspace(0, 20, 161)
    _, states = monitor_film(side, times)
    ruler = np.linspace(-1, 1, 201)
    plane = ruler + 1j * ruler[:, None]
    wheel = phase_colors(plane)
    wheel[np.abs(plane) > 1] = 255
    still = [go.Image(z=wheel, x0=-1, dx=0.01, y0=-1, dy=0.01, xaxis="x2", yaxis="y2", hoverinfo="skip")]

    def moving_at(step):
        state = states[step]
        return [*screen(state, range(1, side**2 + 1)),
                go.Scatter(x=state.real, y=state.imag, mode="markers+text", xaxis="x2", yaxis="y2",
                           marker=dict(color="#ffffff", size=20, line=dict(color="#000000", width=1.5)),
                           text=np.arange(1, side**2 + 1).astype(str), textfont=dict(color="#000000", size=12),
                           showlegend=False, hoverinfo="skip")]

    return animated(still, moving_at, times, 1000, frame_ms=90,
                    xaxis=HIDDEN_AXIS | dict(range=[-0.5, 2.5], anchor="y"),
                    yaxis=HIDDEN_AXIS | dict(range=[2.5, -0.5], domain=[0.5, 1], scaleanchor="x"),
                    xaxis2=HIDDEN_AXIS | dict(range=[-1.1, 1.1], anchor="y2", title="Re c"),
                    yaxis2=HIDDEN_AXIS | dict(range=[-1.1, 1.1], domain=[0, 0.44], scaleanchor="x2", title="Im c"))


WAVE_COLORS = [[0, ORANGE], [0.5, "#f0f0f0"], [1, BLUE]]
WALL = 5


def circling_packet(times):
    """(x, a, b): волны a(x, t) и b(y, t) в осцилляторе, произведение которых — пакет, идущий по кругу."""
    line = Line(-8, 8, 161)
    system = line.particle(quantum.harmonic)
    shown = np.abs(line.positions) <= WALL

    def waves(center, momentum):
        packet = line.wave_packet(center, width=np.sqrt(0.5), momentum=momentum)
        return line.wave_function(system.evolve(packet, times))[:, shown]

    return line.positions[shown], waves(center=2.5, momentum=0), waves(center=0, momentum=2.5)


def hyper_track():
    """Сетки ψ(x, y) всех моментов, сложенные вдоль времени: форма трубы — громкость, цвет — волна."""
    times, radius = np.linspace(0, 4 * np.pi, 241), 1.0
    x, along_x, along_y = circling_packet(times)
    centers = [np.sum(np.abs(wave) ** 2 * x, axis=1) * (x[1] - x[0]) for wave in (along_x, along_y)]
    angle = np.linspace(0, 2 * np.pi, 33)
    tube_x = centers[0][:, None] + radius * np.cos(angle)
    tube_y = centers[1][:, None] + radius * np.sin(angle)
    on_tube = np.array([np.interp(row_x, x, a) * np.interp(row_y, x, b)
                        for row_x, row_y, a, b in zip(tube_x, tube_y, along_x, along_y)])
    look = dict(colorscale=WAVE_COLORS, showscale=False, hoverinfo="skip")
    tube = go.Surface(look, x=np.repeat(times[:, None], len(angle), axis=1), y=tube_x, z=tube_y,
                      surfacecolor=on_tube.real, cmin=-0.35, cmax=0.35)
    playhead_steps, coarse = range(0, len(times), 3), slice(None, None, 2)
    sheet_x, sheet_y = np.meshgrid(x[coarse], x[coarse])

    def moving_at(number):
        step = playhead_steps[number]
        sheet = np.outer(along_y[step, coarse], along_x[step, coarse]).real
        return [go.Surface(look, x=np.full(sheet.shape, times[step]), y=sheet_x, z=sheet_y, surfacecolor=sheet,
                           cmin=-0.56, cmax=0.56, opacity=0.8)]

    side = dict(range=[-WALL, WALL], showticklabels=False)
    return animated([tube], moving_at, times[::3], 660, frame_ms=100, scene=scene(
        dict(x=-1.0, y=-2.5, z=1.0), xaxis=dict(title="время", range=[0, times[-1]]),
        yaxis=side | dict(title="x"), zaxis=side | dict(title="y"))
        | dict(aspectmode="manual", aspectratio=dict(x=1.7, y=0.8, z=0.8)))


def product_mesh():
    """ψ(x, y) = a(x)·b(y): каждому сомножителю своя ось, поэтому из двух волн получается поверхность."""
    wall, times = WALL, np.linspace(0, 2 * np.pi, 61)
    x, along_x, along_y = circling_packet(times)
    mesh = dict(show=True, start=-wall, end=wall, size=0.5, color=MUTED, width=1)

    def moving_at(step):
        a, b = along_x[step], along_y[step]
        surface = np.outer(b, a).real
        return [go.Surface(x=x, y=x, z=surface, cmin=-0.56, cmax=0.56, showscale=False, hoverinfo="skip",
                           colorscale=WAVE_COLORS, contours=dict(x=mesh, y=mesh)),
                go.Scatter3d(x=x, y=np.full(len(x), wall), z=a.real, mode="lines", name="волна по x",
                             line=dict(color=BLUE, width=5), hoverinfo="skip"),
                go.Scatter3d(x=np.full(len(x), -wall), y=x, z=b.real, mode="lines", name="волна по y",
                             line=dict(color=AQUA, width=5), hoverinfo="skip")]

    side = dict(range=[-wall, wall], showticklabels=False)
    return animated([], moving_at, times, 660, frame_ms=80, scene=scene(
        dict(x=1.0, y=-1.5, z=1.0), xaxis=side | dict(title="x"), yaxis=side | dict(title="y"),
        zaxis=dict(range=[-0.8, 0.8], showticklabels=False, title="ψ"))
        | dict(aspectmode="manual", aspectratio=dict(x=1, y=1, z=0.55)))


def plane_with_unit_circle():
    """Плоскость проекции; тень вектора длины 1 не выходит за круг радиуса 1."""
    circle = np.linspace(0, 2 * np.pi, 121)
    return [go.Mesh3d(x=[-1, 1, 1, -1], y=[-1, -1, 1, 1], z=[0, 0, 0, 0], i=[0, 0], j=[1, 2], k=[2, 3],
                      color=MUTED, opacity=0.15, hoverinfo="skip"),
            go.Scatter3d(x=np.cos(circle), y=np.sin(circle), z=0 * circle, mode="lines", showlegend=False,
                         line=dict(color=MUTED, width=3), hoverinfo="skip")]


def state_as_four_points():
    """Один вектор из 8 координат без потерь: каждая пара координат — точка на общей плоскости."""
    state = np.array([0.6, 0.3, -0.4, 0.3, -0.2, -0.4, 0.1, -0.3])
    pairs = state.reshape(4, 2)
    names = [f"оси {first}, {first + 1}" for first in (1, 3, 5, 7)]
    chances = np.sum(pairs**2, axis=1)
    points = np.column_stack([pairs, np.zeros(4)])
    labels = points * (1 + 0.24 / np.sqrt(chances))[:, None]
    figure = go.Figure([
        *plane_with_unit_circle(),
        go.Scatter3d(stems(0 * points, points), line=dict(color=BLUE, width=6), hoverinfo="skip"),
        go.Scatter3d(dict(zip("xyz", points.T)), mode="markers", marker=dict(color=BLUE, size=8), text=names,
                     hovertemplate="%{text}: (%{x:.1f}, %{y:.1f})<extra></extra>"),
        go.Scatter3d(dict(zip("xyz", labels.T)), mode="text", text=[name.removeprefix("оси ") for name in names],
                     textposition="middle center", textfont=dict(color=INK, size=16), hoverinfo="skip"),
        go.Bar(x=names, y=chances, marker=dict(color=BLUE, cornerradius=4), width=0.5, hoverinfo="skip",
               text=[f"{chance:.0%}" for chance in chances], textposition="outside", cliponaxis=False)])
    side = dict(range=[-1.05, 1.05], showticklabels=False)
    return styled(figure, 740, showlegend=False, scene=scene(
        dict(x=0.35, y=-1.3, z=1.45), xaxis=side | dict(title="первая в паре"),
        yaxis=side | dict(title="вторая в паре"), zaxis=dict(range=[-0.05, 0.5], visible=False))
        | dict(aspectmode="manual", aspectratio=dict(x=1, y=1, z=0.25), domain=dict(y=[0.33, 1])),
        yaxis=dict(title="длина²", domain=[0, 0.25], range=[0, 0.56], tickformat=".0%"))


def shadow_ladder():
    """Пять состояний из 8 измерений: оси 8, 7, … 3 сплющиваются по одной, и точки ложатся на плоскость.

    Пол сцены — координаты 1 и 2 без искажений, высота — равная смесь шести остальных.
    Первые два состояния разные, но с одинаковой тенью на плоскости.
    """
    dimensions = np.arange(8, 1, -1)
    levels = np.linspace(8, 2, 61)
    on_plane = np.array([[0.5, 0.4], [0.5, 0.4], [-0.6, 0.3], [-0.2, -0.7], [0.3, -0.5]])
    shares = np.array([[1, 1, 1, 1, 1, 1], [0, 0, 1, 0, 0, 0], [3, 0, 1, 0, 2, 0], [0, 1, 0, 3, 0, 1],
                       [1, 2, 3, 0, 0, 1]])
    beyond_plane = 1 - np.sum(on_plane**2, axis=1, keepdims=True)
    hidden = np.sqrt(shares / shares.sum(axis=1, keepdims=True) * beyond_plane)
    chosen = np.concatenate([on_plane[0], hidden[0]])
    kept = np.array([np.sum(chosen[:dimension] ** 2) for dimension in dimensions])
    floor = np.column_stack([on_plane, np.zeros(len(on_plane))])
    still = [*plane_with_unit_circle(),
             go.Scatter3d(dict(zip("xyz", floor.T)), mode="markers", marker=dict(color=ORANGE, size=6),
                          name="тени на плоскости", hoverinfo="skip")]

    def moving_at(step):
        flattening = np.clip(levels[step] - np.arange(2, 8), 0, 1)
        height = (hidden * flattening).sum(axis=1) / np.sqrt(6)
        points = np.column_stack([on_plane, height])
        reached = dimensions >= levels[step] - 1e-9

        def dots(rows, color, name):
            return go.Scatter3d(dict(zip("xyz", points[rows].T)), mode="markers", name=name, hoverinfo="skip",
                                marker=dict(color=color, size=8))

        return [go.Scatter3d(stems(floor, points), line=dict(color=MUTED, width=2), showlegend=False,
                             hoverinfo="skip"),
                dots(slice(1, None), AQUA, "другие состояния"), dots(slice(0, 1), BLUE, "выбранное состояние"),
                go.Bar(x=dimensions, y=np.where(reached, kept, 0), showlegend=False, hoverinfo="skip",
                       marker=dict(color=BLUE, cornerradius=4), textposition="outside", cliponaxis=False,
                       text=[f"{value:.0%}" if seen else "" for value, seen in zip(kept, reached)])]

    side = dict(range=[-1.05, 1.05], showticklabels=False)
    return animated(still, moving_at, levels, 860, caption="осталось измерений: {:.1f}", frame_ms=90,
                    scene=scene(dict(x=0.9, y=-1.5, z=0.8), xaxis=side | dict(title="ось 1"),
                                yaxis=side | dict(title="ось 2"),
                                zaxis=dict(range=[-0.05, 0.9], showticklabels=False, title="оси 3–8"))
                    | dict(aspectmode="manual", aspectratio=dict(x=1, y=1, z=0.55), domain=dict(y=[0.36, 1])),
                    xaxis=dict(title="измерений в тени", range=[8.6, 1.4], dtick=1),
                    yaxis=dict(title="длина² тени", domain=[0, 0.27], range=[0, 1.15], tickformat=".0%"))


def sign_on_circle():
    """Состояния (1, ±1)/√2 неотличимы по вероятностям, пока поворот не сложит их вклады в исход |1⟩."""
    degrees = np.linspace(0, 45, 46)
    signs = [(+1, BLUE, "знак плюс"), (-1, AQUA, "знак минус")]
    circle = np.linspace(0, 2 * np.pi, 121)
    stages = ["вклад |1⟩", "вклад |2⟩", "сумма c", "сумма²"]
    still = [go.Scatter(x=np.cos(circle), y=np.sin(circle), line=dict(color=MUTED, width=1.5), showlegend=False,
                        hoverinfo="skip"),
             go.Scatter(x=stages[-1:], y=[0.5], mode="markers", name="обычная монета, всегда 50%", xaxis="x2",
                        yaxis="y2", hoverinfo="skip",
                        marker=dict(symbol="line-ew", size=44, line=dict(color=INK, width=2)))]

    def moving_at(step):
        cosine, sine = np.cos(np.radians(degrees[step])), np.sin(np.radians(degrees[step]))
        arrows, bars = [], []
        for sign, color, name in signs:
            first, second = np.array([1, sign]) / np.sqrt(2)
            contributions = np.array([cosine * first, sine * second])
            total = contributions.sum()
            arrows.append(go.Scatter(x=[0, total], y=[0, cosine * second - sine * first], mode="lines+markers",
                                     line=dict(color=color, width=4), marker=dict(size=[0, 11]), name=name,
                                     hoverinfo="skip"))
            bars.append(go.Bar(x=stages, y=[*contributions, total, total**2], xaxis="x2", yaxis="y2",
                               marker=dict(color=color, cornerradius=4), showlegend=False, hoverinfo="skip",
                               text=[f"{value:.1f}" for value in [*contributions, total]] + [f"{total**2:.0%}"],
                               textposition="outside", cliponaxis=False))
        return arrows + bars

    return animated(still, moving_at, degrees, 860, caption="поворот {:.0f}°", frame_ms=90,
                    xaxis=dict(title="координата |1⟩", range=[-1.15, 1.15], constrain="domain"),
                    yaxis=dict(title="координата |2⟩", range=[-1.15, 1.15], domain=[0.48, 1], scaleanchor="x",
                               constrain="domain"),
                    xaxis2=dict(anchor="y2", categoryorder="array", categoryarray=stages), bargroupgap=0.08,
                    yaxis2=dict(title="исход |1⟩", anchor="x2", domain=[0, 0.34], range=[-0.85, 1.2]))


def probabilities_on_sphere():
    """Состояние без фаз при n = 3: точка √p на единичной сфере и точка p на плоском треугольнике Σp = 1."""
    turn = np.linspace(0, 2 * np.pi, 121)
    polar, azimuth = np.pi / 4 * (1 + np.cos(2 * turn)), np.pi / 4 * (1 + np.sin(turn))

    def on_sphere(polar, azimuth):
        return np.stack([np.sin(polar) * np.cos(azimuth), np.sin(polar) * np.sin(azimuth),
                         np.cos(polar) * np.ones_like(azimuth)], axis=-1)

    path = on_sphere(polar, azimuth)
    chances = path**2
    axes = np.eye(3)
    outcomes = ["|1⟩", "|2⟩", "|3⟩"]
    quarter = np.linspace(0, np.pi / 2, 31)
    octant = on_sphere(quarter[:, None], quarter[None, :])
    still = [
        go.Surface(dict(zip("xyz", np.moveaxis(octant, -1, 0))), opacity=0.2, showscale=False,
                   colorscale=[[0, MUTED], [1, MUTED]], hoverinfo="skip"),
        go.Mesh3d(dict(zip("xyz", axes.T)), i=[0], j=[1], k=[2], color=ORANGE, opacity=0.25, hoverinfo="skip"),
        go.Scatter3d(stems(0 * axes, axes), line=dict(color=MUTED, width=4), showlegend=False, hoverinfo="skip"),
        go.Scatter3d(dict(zip("xyz", 1.12 * axes.T)), mode="text", text=outcomes, showlegend=False,
                     textposition="middle center", textfont=dict(color=INK, size=18), hoverinfo="skip"),
        go.Scatter3d(dict(zip("xyz", path.T)), mode="lines", line=dict(color=AQUA, width=4),
                     name="путь по сфере", hoverinfo="skip")]

    def moving_at(step):
        state, chance = path[step], chances[step]
        return [go.Scatter3d(stems(np.zeros((1, 3)), state[None]), line=dict(color=BLUE, width=9),
                             name="состояние, длина 1", legendrank=1, hoverinfo="skip"),
                go.Scatter3d(dict(zip("xyz", chance[:, None])), mode="markers", marker=dict(color=ORANGE, size=7),
                             name="вероятности, сумма 100%", hoverinfo="skip"),
                bars(state, BLUE, "координата c", "{:.2f}"), bars(chance, ORANGE, "вероятность c²", "{:.0%}")]

    def bars(values, color, name, label):
        return go.Bar(x=outcomes, y=values, marker=dict(color=color, cornerradius=4), name=name, hoverinfo="skip",
                      text=[label.format(value) for value in values], textposition="outside", cliponaxis=False)

    axis = dict(range=[-0.2, 1.3], showticklabels=False, title="")
    return animated(still, moving_at, turn, 860, frame_ms=70,
                    scene=scene(dict(x=1.4, y=1.1, z=0.8), xaxis=axis, yaxis=axis, zaxis=axis)
                    | dict(aspectmode="cube", domain=dict(y=[0.36, 1])),
                    yaxis=dict(title="c и c²", domain=[0, 0.27], range=[0, 1.1]), bargap=0.3, bargroupgap=0.08)


def smooth_state(dimension):
    """Одна и та же гладкая волна ψ(s) на кольце как единичный вектор в пространстве данной размерности."""
    s = quantum.ring_positions(2000)
    wave = np.exp(1.2 * np.cos(s - 1)) - 0.9 * np.exp(np.cos(2 * s - 5))
    return quantum.normalized(wave @ quantum.smooth_basis(s, dimension))


def shadow_traces(dimension, view):
    """Тени базиса, гладкой кривой и состояния в трёхмерном окне view (3 × dimension).

    Тень оси в среднем короче самой оси в √(N/3) раз, поэтому базис и кривая увеличены во столько же.
    """
    zoom = np.sqrt(dimension / 3)
    tips = zoom * quantum.smooth_basis(quantum.ring_positions(dimension), dimension) @ view.T
    curve = zoom * quantum.smooth_basis(np.linspace(0, 2 * np.pi, 241), dimension) @ view.T
    state = view @ smooth_state(dimension)
    return [go.Scatter3d(stems(0 * tips, tips), line=dict(color=ORANGE, width=4), name="ортобазис",
                         hoverinfo="skip"),
            go.Scatter3d(dict(zip("xyz", curve.T)), mode="lines", line=dict(color=AQUA, width=6),
                         name="гладкая кривая e(s)", hoverinfo="skip"),
            go.Scatter3d(stems(np.zeros((1, 3)), state[None]), line=dict(color=BLUE, width=10), name="|ψ⟩",
                         hoverinfo="skip")]


def shadow_scene(**layout):
    axis = dict(range=[-1.5, 1.5], showticklabels=False, title="")
    return scene(dict(x=1.0, y=-1.3, z=0.8), xaxis=axis, yaxis=axis, zaxis=axis) | dict(aspectmode="cube") | layout


def growing_dimension():
    """Направлений всё больше: базис гуще ложится на ту же кривую, а координаты — на ту же гладкую ψ(s)."""
    dimensions = np.arange(5, 62, 2)
    s = np.linspace(0, 2 * np.pi, 241)

    def moving_at(step):
        dimension = dimensions[step]
        grid, state = quantum.ring_positions(dimension), smooth_state(dimension)

        def wave(positions):
            return np.sqrt(dimension) * quantum.smooth_basis(positions, dimension) @ state

        return shadow_traces(dimension, np.eye(dimension)[1:4]) + [
            go.Scatter(x=s, y=wave(s), line=dict(color=BLUE, width=2), showlegend=False, hoverinfo="skip"),
            go.Scatter(x=grid, y=wave(grid), mode="markers", marker=dict(color=ORANGE, size=8), showlegend=False,
                       hovertemplate="s = %{x:.2f}, √N·cₙ = %{y:.3f}<extra></extra>")]

    return animated([], moving_at, dimensions, 820, caption="измерений N = {}", frame_ms=250,
                    scene=shadow_scene(domain=dict(y=[0.38, 1])), xaxis_title="s",
                    yaxis=dict(title="ψ(s) = √N·⟨e(s)|ψ⟩", domain=[0, 0.32], range=[-2.6, 2.6]))


def hidden_rotation():
    """Окно 3D плавно поворачивается сквозь 12 измерений: направления уходят в скрытые оси и возвращаются."""
    dimension, turns = 15, 4
    windows = np.eye(dimension)[1:13].reshape(turns, 3, dimension)
    moments = np.linspace(0, turns, 121)

    def moving_at(step):
        turn, part = divmod(moments[step], 1)
        # плавный разгон и остановка, чтобы скорость поворота нигде не прыгала
        angle = np.pi / 4 * (1 - np.cos(np.pi * part))
        here, there = windows[int(turn) % turns], windows[(int(turn) + 1) % turns]
        return shadow_traces(dimension, np.cos(angle) * here + np.sin(angle) * there)

    return animated([], moving_at, moments, 640, caption="повороты в скрытые оси: {:.2f} из 4", frame_ms=60,
                    scene=shadow_scene())


def bloch_sphere():
    """Кубит из |0⟩ в поле: вектор состояния обходит конус вокруг оси поля."""
    detuning, drive = 0.7, 1.3
    frequency = np.hypot(detuning, drive)
    times = np.linspace(0, 2 * np.pi / frequency, 81)
    states = quantum.driven_qubit(detuning, drive).evolve(np.array([1, 0]), times)
    path = quantum.bloch_vector(states)
    field = np.array([drive, 0, detuning]) / frequency

    poles = go.Scatter3d(x=[0, 0], y=[0, 0], z=[1.15, -1.15], mode="text", text=["|0⟩", "|1⟩"],
                         textposition="middle center",
                         textfont=dict(color=INK, size=18), showlegend=False, hoverinfo="skip")

    def arrow(tip, color, name):
        return go.Scatter3d(x=[0, tip[0]], y=[0, tip[1]], z=[0, tip[2]], mode="lines+markers", name=name,
                            line=dict(color=color, width=8), marker=dict(color=color, size=[0, 7]))

    def moving_at(step):
        trail = path[:step + 1]
        return [go.Scatter3d(x=trail[:, 0], y=trail[:, 1], z=trail[:, 2], mode="lines", name="след",
                             line=dict(color=AQUA, width=5)),
                arrow(path[step], BLUE, f"|ψ⟩, P(|1⟩) = {np.abs(states[step, 1])**2:.0%}")]

    axis = dict(range=[-1.25, 1.25], showticklabels=False)
    still = [unit_sphere(), poles, arrow(field, ORANGE, "ось поля")]
    return animated(still, moving_at, times, 600, scene=scene(
        dict(x=1.2, y=1.6, z=0.6), xaxis=axis | dict(title="⟨σx⟩"), yaxis=axis | dict(title="⟨σy⟩"),
        zaxis=axis | dict(title="⟨σz⟩")) | dict(aspectmode="cube"))


SECTIONS = [
    ("Гиперкуб вращается: разность фаз на рёбрах", entangled_hypercube,
     "Вершина — ответ четырёх частиц сразу, её цвет — фаза. Ребро — щелчок одной частицы, цвет ребра показывает, на "
     "сколько сбилась фаза. Без связи все параллельные рёбра одного цвета. Со временем связь крутит их с разной "
     "скоростью, и они расходятся. На 180° запутанность наибольшая, на 360° рёбра снова сошлись, и её нет. Вершины "
     "всё время горят одинаково ярко. Сам куб крутится сразу во всех шести плоскостях четырёх "
     "измерений, это только обзор: цвета от него не зависят."),
    ("Лента с любой скруткой", twisted_ribbon,
     "Стрелка идёт по ленте и возвращается повёрнутой. Скрутка 0° — обычное кольцо. На 180° это лента Мёбиуса: один "
     "обход переворачивает стрелку, два возвращают домой. На других углах лента не смыкается ровно, и разрыв "
     "показывает, на сколько сбился цвет. Это та же величина, что и поле, запертое внутри круга."),
    ("Поле, которого волна не касалась", field_behind_the_wall,
     "Волна идёт снизу вверх через две щели. Магнитное поле заперто внутри стенки, в оранжевой точке, волна туда не "
     "попадает. Крутим поле, и полосы всё равно сдвигаются: цвет двух путей сбивается при обходе. На 180° в центре "
     "темно, на 360° всё как было."),
    ("Свой цвет в каждом пикселе", own_colour_in_every_pixel,
     "Вверху яркие квадраты — пиксели, тёмные полоски между ними — правила, как сравнивать цвета соседей. Ползунок "
     "крутит круг цветов в каждом пикселе на свой угол, и всё вверху меняется. Внизу обход каждой клетки по кругу: "
     "на сколько градусов цвет вернулся другим. Он не меняется совсем. Это и есть магнитное поле."),
    ("Место × время: как импульс рождается из «сейчас»", now_line,
     "Частица стоит: в каждый момент весь мир одного цвета, цвет меняется только со временем (вверх). Белая линия — "
     "«сейчас» для того, кто летит мимо. Скорость наклоняет её, и линия пересекает разные цвета. Внизу монитор этого "
     "летящего: ровный цвет превратился в полосы, а полосы — это импульс. Пунктир — лучи света, круче линия не станет."),
    ("Звук одного пикселя: одна нота, потом две", pixel_loudness,
     "Это дорожка одного пикселя частицы в яме. Сначала у частицы одна энергия: ровный тон, вероятность стоит на "
     "месте. Потом две энергии: громкость качается с частотой, равной их разности. Это качание и есть движение. "
     "График показывает громкость, то есть вероятность в этом пикселе.</p>"
     f'<p><audio controls style="width:100%" src="data:audio/wav;base64,{b64encode(pixel_sound()).decode()}">'
     "</audio>"),
    ("Кубик и спин: от 0 до 720°", cube_and_spin,
     "Один поворот действует на кубик и на электрон. Пиксель электрона — два комплексных числа, верхнее и нижнее, цвет "
     "показывает фазу. На 360° кубик уже дома, а оба цвета сменились с красного на голубой: это знак минус. Домой "
     "электрон приходит только на 720°. На графике 1 — как в начале, −1 — то же самое с минусом."),
    ("Круг проходит через таблицу", circle_through_table,
     "Таблица 2×2 умножается на каждую точку круга; цвет показывает, какая точка куда попала. Независимые части "
     "сплющивают круг в отрезок, площади нет. Чем сильнее запутанность, тем больше площади уцелело, а у пары Белла "
     "круг остаётся кругом. Площадь — это a·d − b·c, умноженное на π."),
    ("Три прямые превращаются в эллиптическую кривую", lines_become_curve,
     "Запутанность трёх частей — куб чисел 3×3×3. Точка на рисунке — смесь трёх его слоёв, синим отмечены смеси с "
     "нулевым определителем. При b = c = 0 это три прямые. Чуть включаем b и c, и углы размыкаются: внутри остаётся "
     "овал, а внешние ветви той же кривой быстро уходят за край рисунка. Тень каждой отдельной части при этом не меняется совсем."),
    ("Глубина вырастает из запутанности", depth_from_entanglement,
     "Мир — только пиксели на краю круга, внутри ничего нет. Берём кусок края (оранжевый) и считаем, сколько бит "
     "связывает его с остальными. Эти биты ложатся на длину дуги, проведённой внутрь: больше кусок — глубже дуга. "
     "Если ослабить связи между пикселями, биты перестают расти: глубина упирается в дно."),
    ("Часы × частица: целое стоит, внутри идёт время", clock_and_particle,
     "Монитор вверху — одна волна двух частей, и она не меняется. По вертикали показание часов, по горизонтали место "
     "частицы. Ползунок ничего не двигает, он только выбирает строку: что видит тот, у кого часы показывают это "
     "число. От строки к строке частица качается, как маятник. Время здесь — запутанность частицы с часами."),
    ("Шеннон и фон Нейман", shannon_and_von_neumann,
     "Вверху матрицы плотности двух частиц, внизу неизвестность в битах. Шеннон считает по диагонали в текущих осях, "
     "фон Нейман (пунктир) — в самых удачных. Крутим оси: у суперпозиции на 45° Шеннон падает до нуля, неизвестности "
     "не было. У частицы из запутанной пары ничего не меняется: её один бит настоящий."),
    ("Матрица плотности запутанной пары", density_matrices,
     "Ползунок усиливает связь от нуля до пары Белла. На диагонали вероятности, вне её — разности фаз. У пары и у "
     "двух монет диагональ одинаковая, но углы вне диагонали светятся только у пары: это и есть квантовая связь. "
     "Чистота 1 значит проектор. Пара остаётся чистой, а одна частица из неё превращается в смесь."),
    ("Пятно в перекошенных осях", skewed_monitor,
     "Одно и то же пятно. Вверху оси прямые, и связь вытягивает его в диагональ. Внизу перекашиваются сами оси, "
     "а пятно остаётся круглым: косинус угла между осями равен силе связи. Координата читается тенью: опусти "
     "пунктир из точки на ось под прямым углом. Две точки на обоих рисунках одни и те же."),
    ("Монитор по слоям вдоль глубины", layers_along_depth,
     "Запутанный монитор разрезан на слои вдоль Z. Каждый слой — простая картинка без запутанности, одна волна A на "
     "одну волну B; дальние слои бледнее. Красное и голубое — знаки плюс и минус. Внизу сумма слоёв: один слой даёт "
     "прямое пятно, а с каждым новым лишнее гасится и вырастает диагональ."),
    ("Крутим оси, пока не останется диагональ", only_diagonal_remains,
     "Клетка — пара ответов частиц A и B. В начале на обоих мониторах светится всё, и на глаз их не различить. "
     "Крутим оси A и оси B, каждые сами по себе. У независимых частиц свет собирается в один пиксель, у "
     "запутанных лучшее, что можно получить, — диагональ. Вне диагонали остаётся ровно ноль."),
    ("Запутанность на мониторе: диагональ", entangled_monitor,
     "Клетка — пара мест: A по горизонтали, B по вертикали. Без запутанности пятно прямое, и все строки одинаковы по "
     "форме: внизу обе кривые совпадают. С запутанностью пятно вытягивается в диагональ, строки расходятся: "
     "место A зависит от места B. Показано, сколько произведений нужно сложить, чтобы получить картинку."),
    ("Два фотона: один общий вектор", photon_pairs,
     "Фотоны A и B летят в разные стороны, у каждого свой поляризатор: плюс — прошёл, минус — нет. Клетка монитора — "
     "пара ответов. Вверху фотоны независимы, и при повороте появляются все четыре пары. Внизу фотоны родились "
     "вместе: под любым общим углом ответы всегда совпадают, хотя каждый отдельно отвечает 50 на 50."),
    ("Гиперповорот и монитор 64×64", big_monitor,
     "Внизу то же состояние как один вектор длины 1: он плавно поворачивается на гиперсфере. Видна только его "
     "3D-тень, поэтому стрелка кажется короче. Вверху его координаты. 4096 клеток — 4096 осей базиса, вид сверху. Яркость клетки — длина |c|, цвет — фаза. Волна идёт вправо, "
     "у серой стены делится: 46% проходит, остальное возвращается. Клетки стоят, меняются только их цвет и яркость. "
     "Яркость усилена, чтобы волну было видно."),
    ("Толстая и тонкая стена", thick_and_thin_wall,
     "Одна и та же волна и две стены одинаковой высоты. Вверху стена толстая: проходит лишь 0,1%. Внизу "
     "тонкая: 46% проходит насквозь, остальное возвращается. Перед стеной пришедшая и отражённая части "
     "накладываются и дают гребни. Жёлтая бусина закреплена в одном узле."),
    ("Точное место или точная скорость", exact_place_or_speed,
     "Вверху горит один пиксель: место точное, но полос нет, и волна сразу разлетается во все стороны. Внизу "
     "ровные полосы без края: скорость точная, но яркость везде одинакова, места нет. Посередине широкое пятно "
     "с полосами: оно идёт в одну сторону. Яркость каждого кадра подогнана, чтобы было видно."),
    ("Волна идёт по мешу", wave_over_mesh,
     "Меш неподвижен, по нему проходит волна. Высота — вещественная часть ψ: красное выше нуля, голубое ниже. "
     "Жёлтая бусина закреплена в одном узле: волна проходит, бусина только качается вверх и вниз и остаётся "
     "на своём месте."),
    ("Плотная сетка в 3D: облако фазы", phase_cloud,
     "Пикселей больше не видно, осталось гладкое облако. Показана его граница, внутри неё 74% вероятности. Цвет — "
     "фаза: полосы — это слои одинаковой фазы, они проходят сквозь всё облако. Слои бегут, узор сдвигается, "
     "облако растёт. Точки пространства при этом стоят на месте."),
    ("Поток: градиент цвета гонит яркость", momentum_monitor,
     "Белые стрелки — поток вероятности: |ψ|² на градиент фазы. Сами пиксели стоят. "
     "Пиксель — место, яркость — длина |ψ|, цвет — фаза. Вверху средний импульс ноль, но разброс есть всегда: "
     "части пятна бегут во все стороны, поэтому оно расплывается и по краям появляются кольца цвета. Внизу цвет меняется от пикселя к пикселю: это импульс, и яркость перетекает вправо. "
     "Чем чаще полосы, тем больше импульс. Яркость усилена, чтобы пятно было видно."),
    ("Частица стоит: монитор замер", resting_particle,
     "Все пиксели одинаковы, у частицы одна энергия, самая низкая. Вверху горит один пиксель. Внизу симметричное "
     "пятно: центр 25%, стороны по 12,5%, углы по 6,25%, и яркость не меняется. Цвет крутится у всех пикселей "
     "вместе, а общий цвет физически не виден."),
    ("Собственный базис энергии: только цвет", energy_monitor,
     "Одно и то же состояние на двух мониторах. Вверху каждый пиксель — своя энергия E: яркость застыла, цвет "
     "крутится ровно, и чем больше E, тем быстрее. Внизу пиксели — места: там свет перетекает и гаснет. "
     "Всё движение внизу — это разница скоростей цвета вверху."),
    ("Монитор 3×3: всё пространство сразу", hilbert_monitor,
     "Девять пикселей — девять осей базиса, на каждой комплексное число c. Яркость пикселя — длина |c|, цвет — фаза. "
     "Процент — вероятность |c|², в сумме 100%. Внизу цветовой круг: те же девять чисел точками. "
     "Чем дальше от центра, тем ярче пиксель; противоположные цвета отличаются знаком минус."),
    ("Гипердорожка: сетка во времени", hyper_track,
     "У звуковой дорожки в каждый миг одно число, здесь в каждый миг целая сетка (x, y). Время идёт вдоль. "
     "Форма трубы — громкость, граница одинакового |ψ|. Цвет — сама волна: синее выше нуля, оранжевое ниже. "
     "Лист — бегунок редактора: на нём сетка этого мгновения, та же, что на следующей картинке."),
    ("Перемножили волны: сетка", product_mesh,
     "На двух стенах по волне: одна вдоль x, другая вдоль y. В каждой точке сетки стоит их произведение "
     "ψ(x, y) = a(x)·b(y). Обе волны просто качаются туда и обратно, а пакет на сетке ходит по кругу. "
     "Умножаются комплексные числа, а нарисована вещественная часть: синее выше нуля, оранжевое ниже."),
    ("Сложили все дорожки: волновая функция", tracks_add_up,
     "Вверху шесть дорожек-тонов, каждая со своей формой в пространстве. Каждая стоит на месте и только качается, "
     "её громкость не меняется. Внизу их сумма: где волны совпали, вырастает горб, где разошлись, они гасятся. "
     "Горб бегает туда и обратно, хотя ни одна дорожка никуда не движется."),
    ("Состояние как звуковые дорожки", partial(chain_tracks, as_tones=False),
     "Каждая ось базиса — своя дорожка, время идёт вправо. Частица сидит на месте |1⟩, потом перетекает к |4⟩ и "
     "обратно: одна дорожка затихает, другая становится громче. Сумма квадратов громкостей в любой миг 100%."),
    ("То же состояние, другие дорожки", partial(chain_tracks, as_tones=True),
     "Тот же вектор в базисе энергий. Теперь каждая дорожка — чистый тон: громкость постоянна, высота тона — это "
     "энергия. Всё движение на предыдущей картинке — биения между этими четырьмя тонами."),
    ("Одно состояние как четыре точки", state_as_four_points,
     "Один вектор из 8 координат: (0,6; 0,3; −0,4; 0,3; −0,2; −0,4; 0,1; −0,3). Каждая пара координат — точка на "
     "плоскости, все четыре точки вместе и есть это состояние. Ничего не потеряно: по точкам вектор читается "
     "обратно. Квадраты длин в сумме дают 100%."),
    ("Тень за тенью: из 8 измерений на плоскость", shadow_ladder,
     "Каждая точка — состояние на гиперсфере в 8 измерениях. Убираем оси по одной: 8, 7, 6 и так до двух, пока все "
     "точки не лягут на плоскость. Внизу видно, сколько от длины² осталось в тени: это вероятность найти "
     "состояние среди оставшихся осей. Две разные точки ложатся в одну тень: проекция теряет сведения."),
    ("Знак минус: возможности гасятся", sign_on_circle,
     "Две стрелки: (+, +) и (+, −). Вероятности у них одинаковые, 50/50, но между ними 90°, то есть это совсем "
     "разные состояния. Поворачиваем обе. В исход |1⟩ приходят два вклада: с плюсом они складываются, и выходит "
     "100%, с минусом гасятся, и выходит 0%."),
    ("Состояние — точка на гиперсфере", probabilities_on_sphere,
     "Фазы забыты, исходов три. Состояние — стрелка длины 1, её конец ходит по сфере. Координата c — корень из "
     "вероятности, её квадрат c² — сама вероятность. По теореме Пифагора сумма квадратов всегда 100%. Те же вероятности — точка на плоском "
     "треугольнике. Когда стрелка ложится на ось, исход известен точно."),
    ("Сколько угодно измерений, и всё гладко", growing_dimension,
     "Каждая оранжевая стрелка — своё направление, под 90° ко всем остальным. В 3D видна только тень, поэтому "
     "прямые углы выглядят искажёнными. Концы всех осей лежат на одной гладкой кривой. Внизу координаты того же "
     "вектора |ψ⟩: чем больше измерений, тем плотнее точки ложатся на гладкую волну ψ(s). "
     "Тени осей и кривая увеличены в √(N/3) раз, |ψ⟩ показан без увеличения."),
    ("Поворот сквозь скрытые измерения", hidden_rotation,
     "Пятнадцать измерений, а окно трёхмерное. Поворачивается только окно: в самом пространстве все длины равны 1 "
     "и все углы между осями 90°, меняются лишь тени."),
    ("Вектор в гильбертовом пространстве", hilbert_vector,
     "Состояние осциллятора в базисе энергий. Каждая стрелка — комплексная координата cₙ; со временем она только "
     "вращается со скоростью Eₙ, длина не меняется. Всё движение частицы — это расхождение фаз."),
    ("Кубит на сфере Блоха", bloch_sphere,
     "Самое маленькое гильбертово пространство, C². Начинаем с |0⟩; поле вращает вектор вокруг своей оси. "
     "Ось наклонена, поэтому до |1⟩ вектор не доходит."),
    ("Туннелирование", tunnelling,
     "Средняя энергия пакета около 1,6, высота барьера 2,0. Классическая частица с такой энергией отразилась бы. "
     "Барьер нарисован не в масштабе оси |ψ|²."),
    ("Стационарные состояния", stationary_states,
     "Решения Hψ = Eψ. У осциллятора уровни идут через равный шаг; у двойной ямы нижние уровни сбиваются в пары, "
     "и щель внутри пары задаёт скорость туннелирования между ямами."),
]


def compact(figure):
    """Описание графика полегче: числа в float32, а в кадрах только то, что меняется от кадра к кадру."""
    def single_precision(node):
        if isinstance(node, dict):
            if node.get("dtype") == "f8":
                values = np.frombuffer(b64decode(node["bdata"]), "f8").astype("f4")
                return node | dict(dtype="f4", bdata=b64encode(values.tobytes()).decode())
            return {key: single_precision(value) for key, value in node.items()}
        return [single_precision(item) for item in node] if isinstance(node, (list, tuple)) else node

    description = single_precision(json.loads(figure.to_json()))
    frames = description.get("frames", [])
    for versions in zip(*(frame["data"] for frame in frames)):
        constant = [key for key, value in versions[0].items()
                    if key != "type" and all(version.get(key) == value for version in versions)]
        for version in versions:
            for key in constant:
                del version[key]
    return description


def page():
    parts = []
    for number, (title, draw, explanation) in enumerate(SECTIONS):
        chart = to_html(compact(draw()), validate=False, full_html=False, include_plotlyjs=number == 0,
                        auto_play=False, config=dict(responsive=True, displayModeBar=False))
        parts.append(f"<section><h2>{title}</h2><p>{explanation}</p>{chart}</section>")
    return f"""<!DOCTYPE html>
<html lang="ru"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Квантовая механика</title>
<style>body {{ font: 16px/1.5 system-ui, sans-serif; color: {INK}; background: {SURFACE};
max-width: 1000px; margin: 0 auto; padding: 16px }} section {{ margin-bottom: 48px }} p {{ max-width: 70ch }}</style>
</head><body><h1>Квантовая механика</h1><p>Единицы: ħ = 1, масса = 1.</p>{"".join(parts)}</body></html>"""


if __name__ == "__main__":
    PAGE.write_text(page(), encoding="utf-8")
    print(PAGE)
