"""Загадка лампочек для детей: два ролика без слов и игра для браузера."""
from itertools import product

import matplotlib.pyplot as plt
import numpy as np

WANTED = (0, 3)  # какие лампочки надо зажечь: первую и четвёртую
SQUARE = np.array([[0, 1], [1, 1], [0, 0], [1, 0]], float)
SWAPPED = SQUARE[[0, 3, 2, 1]]  # вторая и четвёртая поменялись местами


def board():
    """Поле с кнопками; возвращает рисунок и функцию, которая ставит кнопки и лампочки."""
    figure, cell = plt.subplots(figsize=(5, 5), layout="constrained")
    cell.set(xlim=(-1.1, 1.85), ylim=(-0.95, 2), aspect="equal")
    cell.axis("off")
    lamps = [cell.add_patch(plt.Circle((0, 0), 0.36, lw=6)) for _ in SQUARE]
    names = [cell.text(0, 0, str(number), ha="center", va="center", fontsize=26) for number in range(1, 5)]
    places = ((-0.8, 1), (-0.8, 0), (0, 1.72), (1, 1.72))  # две строки, два столбца
    buttons = [cell.add_patch(plt.Rectangle((x - 0.17, y - 0.17), 0.34, 0.34, ec="black", lw=2)) for x, y in places]

    def show(pressed, positions):
        for button, on in zip(buttons, pressed):
            button.set_facecolor("limegreen" if on else "white")
        for number, (lamp, name, (x, y)) in enumerate(zip(lamps, names, positions)):
            lit = pressed[int(round(1 - y))] and pressed[2 + int(round(x))]
            lamp.set(center=(x, y), facecolor="gold" if lit else "dimgray",
                     edgecolor="crimson" if number in WANTED else "lightgray")
            name.set(position=(x, y), color="black" if lit else "white")

    return figure, cell, show


ATTEMPTS = list(product((False, True), repeat=4))
tries, field, show_try = board()
marks = [field.text(-0.95 + 0.158 * number, -0.75, "", color="crimson", fontsize=17, ha="center")
         for number in range(len(ATTEMPTS))]


def attempt(frame):
    """Все 16 способов нажать кнопки; каждый неудачный отмечен крестиком."""
    number = min(frame, len(ATTEMPTS) - 1)  # в конце ролик стоит, чтобы успеть посмотреть
    show_try(ATTEMPTS[number], SQUARE)
    for index, mark in enumerate(marks):
        mark.set_text("×" if index <= number else "")


swap, _, show_swap = board()
PRESSES = [(0, 0, 0, 0), (1, 0, 0, 0), (1, 0, 1, 0), (1, 0, 1, 1)]


def exchange(frame):
    """Лампочки 2 и 4 меняются местами, потом три нажатия решают загадку."""
    share = np.clip((frame - 5) / 12, 0, 1)
    positions = SQUARE + share * (SWAPPED - SQUARE)
    positions[[1, 3], 0] += np.array([0.4, -0.4]) * np.sin(np.pi * share)  # расходятся, а не сталкиваются
    show_swap(PRESSES[int(np.clip((frame - 17) // 5, 0, 3))], positions)


KIDS_ANIMATIONS = {"lamps.gif": (tries, attempt, 20, 2), "swap.gif": (swap, exchange, 50, 8)}

GAME = """<div id="game"><style>
#field{display:grid;grid-template-columns:60px 110px 110px;gap:12px;justify-content:center;align-items:center;justify-items:center}
#field button{width:48px;height:48px;border:2px solid #000;border-radius:8px;background:#fff}
#field button[aria-pressed=true]{background:limegreen}
.lamp{width:92px;height:92px;border-radius:50%%;border:7px solid #d3d3d3;background:#696969;color:#fff;box-sizing:border-box;
display:flex;align-items:center;justify-content:center;font-size:32px}
.wanted{border-color:crimson}.lit{background:gold;color:#000}
#message{text-align:center;font-size:22px;min-height:2em}#swap{display:block;margin:auto;font-size:18px;padding:10px 16px}
</style><div id="field"></div><p id="message" aria-live="polite"></p><button id="swap">%(swap)s</button><script>
const field = document.getElementById("field"), message = document.getElementById("message");
const pressed = {row0: false, row1: false, column0: false, column1: false};
let lamps = [1, 2, 3, 4], tried = new Set();
function draw() {
  field.innerHTML = "<span></span>" + button("column0") + button("column1")
    + button("row0") + lamp(0) + lamp(1) + button("row1") + lamp(2) + lamp(3);
  const solved = lamps.every((number, place) => lit(place) === (number === 1 || number === 4));
  tried.add(Object.values(pressed).join());
  message.textContent = solved ? "%(solved)s" : tried.size === 16 ? "%(all)s" : "%(tried)s " + tried.size + " / 16";
}
const lit = place => pressed["row" + (place >> 1)] && pressed["column" + (place & 1)];
const button = name => `<button data-name="${name}" aria-label="${name}" aria-pressed="${pressed[name]}"></button>`;
const lamp = place => `<div class="lamp ${lit(place) ? "lit" : ""} ${[1, 4].includes(lamps[place]) ? "wanted" : ""}">${lamps[place]}</div>`;
field.onclick = event => {
  const name = event.target.dataset.name;
  if (name) { pressed[name] = !pressed[name]; draw(); field.querySelector(`[data-name=${name}]`).focus(); }
};
document.getElementById("swap").onclick = () => {
  [lamps[1], lamps[3]] = [lamps[3], lamps[1]];
  for (const name in pressed) pressed[name] = false;
  tried = new Set(); draw();
};
draw();
</script></div>"""
GAMES = {
    "ru": GAME % {"swap": "Поменять местами 2 и 4", "solved": "Получилось! 🎉", "tried": "Попробовано:",
                  "all": "Все 16 способов, и ни один не подошёл!"},
    "en": GAME % {"swap": "Swap 2 and 4", "solved": "You did it! 🎉", "tried": "Tried:",
                  "all": "All 16 ways, and none of them works!"},
}
