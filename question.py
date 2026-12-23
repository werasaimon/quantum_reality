"""python3 question.py → gif и сайт: первая страница, вопрос и детская на двух языках (нужен pandoc)

python3 question.py pages — только страницы, без долгой отрисовки gif
"""
import os
import re
import subprocess
import sys
from html import unescape
from multiprocessing import get_context
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.animation import FuncAnimation, PillowWriter
from matplotlib.colors import hsv_to_rgb
from pygments import highlight
from pygments.formatters import HtmlFormatter
from pygments.lexers import Lean4Lexer

import quantum
from kids import GAMES, KIDS_ANIMATIONS

os.chdir(Path(__file__).with_name("who-draws-the-line"))  # всё об этом вопросе лежит в его папке
DEGREES = np.arange(0, 360, 5)
TABLES = [quantum.pair_seen_by_turned_split(angle) for angle in np.radians(DEGREES)]
BITS = [quantum.von_neumann(table @ table.T) for table in TABLES]

figure, (space, monitor, graph) = plt.subplots(1, 3, figsize=(9, 3.2), layout="constrained")

space.set(title="Вектор Ψ стоит, оси крутятся", xlim=(-1.35, 1.35), ylim=(-1.35, 1.35), aspect="equal")
space.axis("off")
space.annotate("", (np.sqrt(0.5), np.sqrt(0.5)), (0, 0), arrowprops=dict(arrowstyle="-|>", lw=3, color="crimson"))
axes = [space.plot([], [], color="gray")[0] for _ in range(2)]
names = [space.text(0, 0, name, ha="center", va="center") for name in ("00", "11")]

# цвет — знак амплитуды, насыщенность — её величина
image = monitor.imshow(TABLES[0], cmap="RdBu_r", vmin=-1, vmax=1)
monitor.set(title="Таблица M", xlabel="часть B", ylabel="часть A", xticks=[0, 1], yticks=[0, 1])

graph.plot(DEGREES, BITS, color="steelblue", lw=2)
graph.set(title="Запутанность, бит", xlabel="поворот разреза, °", xticks=range(0, 361, 90))
marker, = graph.plot([], [], "o", ms=9, color="crimson")


def show(frame):
    angle = np.radians(DEGREES[frame])
    for line, name, turned in zip(axes, names, (angle, angle + np.pi / 2)):
        direction = np.array([np.cos(turned), np.sin(turned)])
        line.set_data(*np.outer(direction, [-1, 1]))
        name.set_position(1.2 * direction)
    image.set_data(TABLES[frame])
    marker.set_data([DEGREES[frame]], [BITS[frame]])



TURN = np.linspace(0, 2 * np.pi, 96, endpoint=False)
SPEEDS = ((2, 2), (2, 3))  # оборотов за ролик; целые, чтобы он замыкался
clocks, rows = plt.subplots(2, 4, figsize=(9, 4.8), layout="constrained")
for row in rows:
    for cell in row:
        cell.set(xlim=(-1.1, 1.1), ylim=(-1.1, 1.1), aspect="equal", xticks=[], yticks=[])
        cell.spines[:].set_visible(False)
        if cell is not row[3]:
            cell.add_patch(plt.Circle((0, 0), 1, fill=False, color="gray", lw=2))


def name_clocks(rhythms, columns):
    for row, rhythm in zip(rows, rhythms):
        row[0].set_ylabel(rhythm, fontsize=15)
        for cell, name in zip(row, columns):
            cell.set_title(name, fontsize=15)


name_clocks(("ритм\nодинаковый", "ритм\nразный"), ("волна 1", "волна 2", "разница", "что видно"))
hands = [[cell.plot([], [], lw=5, color=color, solid_capstyle="round")[0]
          for cell, color in zip(row, ("steelblue", "steelblue", "crimson"))] for row in rows]
lamps = [row[3].add_patch(plt.Rectangle((-1, -1), 2, 2, ec="gray")) for row in rows]


def tick(frame):
    for (first, second), row, lamp in zip(SPEEDS, hands, lamps):
        for hand, turned in zip(row, (first, second, second - first)):
            hand.set_data([0, np.sin(turned * TURN[frame])], [0, np.cos(turned * TURN[frame])])
        lamp.set_facecolor(plt.cm.gray(quantum.two_clocks_seen(first * TURN[frame], second * TURN[frame])))



ENERGIES = np.arange(1, 5)
AXES = np.exp(2j * np.pi * np.outer(range(4), range(4)) / 4) / 2  # оси энергии — волны на четырёх пикселях
WORLD = quantum.System(AXES * ENERGIES @ AXES.conj().T)
TURNS = np.stack([WORLD.evolve(pixel, TURN) for pixel in np.eye(4)], axis=-1)  # [момент, куда, откуда]

rotation, cells = plt.subplot_mosaic([["1", "2", "3", "4"], ["own", "own", "pixels", "pixels"], ["seen"] * 4],
                                     figsize=(7, 7.6), height_ratios=(1, 2, 0.6), layout="constrained")
for name, cell in cells.items():
    cell.set(xticks=[], yticks=[])
    if name.isdigit():
        cell.set(xlim=(-1.1, 1.1), ylim=(-1.1, 1.1), aspect="equal")
        cell.set_title(f"энергия {name}", fontsize=15)
        cell.spines[:].set_visible(False)
        cell.add_patch(plt.Circle((0, 0), 1, fill=False, color="gray", lw=2))
energy_hands = [cells[str(energy)].plot([], [], lw=5, solid_capstyle="round")[0] for energy in ENERGIES]
for name, title in (("own", "U в осях энергии"), ("pixels", "U в осях пикселей"), ("seen", "что видно на пикселях")):
    cells[name].set_title(title, fontsize=15)


def phase_picture(numbers):
    """Цвет — фаза, яркость — модуль."""
    hue = np.angle(numbers) / (2 * np.pi) % 1
    return hsv_to_rgb(np.stack([hue, np.full(hue.shape, 0.75), np.minimum(np.abs(numbers), 1)], axis=-1))


pictures = {name: cells[name].imshow(phase_picture(TURNS[0])) for name in ("own", "pixels")}
pictures["seen"] = cells["seen"].imshow(np.eye(4)[:1], cmap="gray", vmin=0, vmax=1, aspect="auto")


def rotate(frame):
    phases = np.exp(-1j * ENERGIES * TURN[frame])
    for hand, phase, colour in zip(energy_hands, phases, phase_picture(phases)):
        hand.set_data([0, -phase.imag], [0, phase.real])
        hand.set_color(colour)
    pictures["own"].set_data(phase_picture(np.diag(phases)))
    pictures["pixels"].set_data(phase_picture(TURNS[frame]))
    pictures["seen"].set_data(np.abs(TURNS[frame, :, :1].T) ** 2)


ANIMATIONS = {"question.gif": (figure, show, len(DEGREES), 12), "clocks.gif": (clocks, tick, len(TURN), 12),
              "rotation.gif": (rotation, rotate, len(TURN), 12), **KIDS_ANIMATIONS}
for name in ("question", "clocks"):
    ANIMATIONS[f"{name}.en.gif"] = ANIMATIONS[f"{name}.gif"]


def save(name):
    drawing, step, frames, speed = ANIMATIONS[name]
    if name == "question.en.gif":  # каждый ролик рисует свой процесс, поэтому русский не портится
        space.set_title("State Ψ is fixed, the cut turns")
        monitor.set(title="Amplitude table", xlabel="part B", ylabel="part A")
        graph.set(title="Entanglement, bits", xlabel="turn of the cut, °")
    if name == "clocks.en.gif":
        name_clocks(("same\nrhythm", "different\nrhythms"), ("wave 1", "wave 2", "difference", "what you see"))
    FuncAnimation(drawing, step, frames=frames).save(name, PillowWriter(fps=speed), dpi=80)


if "pages" not in sys.argv:
    with get_context("fork").Pool(4) as workers:
        workers.map(save, ANIMATIONS, chunksize=1)

LEAN = "\n".join(Path(f"../proofs/{name}.lean").read_text() for name in ("Entanglement", "Clocks", "Split", "Weakest", "Lamps"))
REPOSITORY = "https://github.com/werasaimon/quantum_reality/blob/main/"
PAGES = {"../README.md": "en", "../README.ru.md": "ru", "QUESTION.md": "ru", "QUESTION.en.md": "en", "KIDS.md": "ru", "KIDS.en.md": "en"}
PROOFS = {"ru": "Все доказательства целиком", "en": "All proofs in full"}
quoted = re.findall(r"```lean\n(.*?)```", "".join(Path(source).read_text() for source in PAGES), re.S)
for statement in "\n".join(quoted).strip().split("\n\n"):  # страница обязана цитировать то, что проверил Lean
    assert statement.strip() in LEAN, statement


def coloured(code):
    return highlight(code, Lean4Lexer(), HtmlFormatter(noclasses=True, style="friendly"))


# формулы браузер рисует сам (MathML), схему — библиотека mermaid из сети
STYLE = """<style>body{max-width:820px;margin:auto;padding:16px;font:18px/1.55 sans-serif}img{max-width:100%}
pre{white-space:pre-wrap;overflow-wrap:anywhere;padding:12px;font-size:14px;line-height:1.45}blockquote{border-left:4px solid crimson;margin:0;padding-left:16px}
td,th{text-align:left;padding:6px 10px;border-bottom:1px solid #ccc;overflow-wrap:anywhere}
math[display=block]{overflow-x:auto;overflow-y:hidden}</style>"""
DIAGRAM = """<script type="module">
import mermaid from "https://cdn.jsdelivr.net/npm/mermaid@11/dist/mermaid.esm.min.mjs";
document.querySelectorAll("pre.mermaid").forEach(block => block.textContent = block.textContent);
mermaid.initialize({startOnLoad: false});
mermaid.run();
</script>"""
# пояснения в доказательствах русские, поэтому на английской странице их нет
proofs = {"ru": LEAN, "en": re.sub(r"\n{3,}", "\n\n", re.sub(r"[ ]*/-.*?-/\n?|[ ]*-- [^\n]*", "", LEAN, flags=re.S))}
for source, language in PAGES.items():
    # GitHub портит формулы в $$ (съедает «\\,» и «*»), поэтому в Markdown они в блоках math; pandoc ждёт $$
    text = re.sub(r"```math\n(.*?)```", r"$$\n\1$$", Path(source).read_text(), flags=re.S)
    body = subprocess.run(["pandoc", "--mathml", "--no-highlight"], input=text,
                          capture_output=True, text=True, check=True).stdout
    body = re.sub(r'<pre class="lean"><code>(.*?)</code></pre>', lambda block: coloured(unescape(block[1])), body, flags=re.S)
    body = re.sub(r'href="(who-draws-the-line/)?(KIDS|QUESTION)(.*?)\.md"',
                  lambda link: f'href="{link[1] or ""}{link[2].lower()}{link[3]}.html"', body)
    body = body.replace('href="README.ru.md"', 'href="index.ru.html"').replace('href="README.md"', 'href="index.html"')
    body = re.sub(r'href="(\.\./)?proofs/', f'href="{REPOSITORY}proofs/', body)  # код удобнее читать на GitHub
    body = body.replace("<!-- game -->", GAMES[language])
    title = re.search(r"<h1.*?>(.*?)</h1>", body, re.S)[1]
    Path(source.replace("README", "index").lower().replace(".md", ".html")).write_text(
        f'<!DOCTYPE html><html lang="{language}"><meta charset="utf-8"><title>{title}</title>'
        '<meta name="viewport" content="width=device-width">' + STYLE + body
        + f"<details><summary>{PROOFS[language]}</summary>{coloured(proofs[language])}</details>" * ("README" not in source)
        + DIAGRAM * ("mermaid" in body))
