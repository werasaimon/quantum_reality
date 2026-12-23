# Quantum reality from inside

**We are inside the world. Nobody looks at it from outside. What can we know from here?**

Questions about quantum mechanics, each one told three ways: as a game for children, as a page with formulas, and as proofs checked by Lean.

*Мы внутри мира, снаружи никого нет. Что можно узнать отсюда? Каждый вопрос рассказан трижды: игрой для детей, страницей с формулами и доказательствами на Lean.*

## Question 1. Who draws the line between A and B?

![A fixed vector, a turning cut, and entanglement that comes and goes](who-draws-the-line/question.en.gif)

The red vector never moves. Only the way we cut the world into two parts turns, and entanglement appears and disappears. So who makes the cut, if nobody is outside?

*Красный вектор стоит на месте. Крутится только разрез мира на две части, а запутанность появляется и исчезает. Кто же проводит разрез, если снаружи никого нет?*

| | English | По-русски |
|---|---|---|
| **For children, 6+** | [The lamp puzzle](who-draws-the-line/KIDS.en.md) | [Загадка лампочек](who-draws-the-line/KIDS.md) |
| **For scientists** | [The question](who-draws-the-line/QUESTION.en.md) | [Вопрос](who-draws-the-line/QUESTION.md) |
| **Proofs** | [Lean 4](proofs/README.md) | [Lean 4](proofs/README.md) |

If you know the answer, or a paper that has it, please open an issue. / Если вы знаете ответ или статью, где он есть, напишите в Issues.

## Run it

    pip install numpy scipy matplotlib plotly contourpy pygments pytest
    python3 -m pytest          # physics checks
    python3 question.py        # animations and pages (needs pandoc)
    python3 draw.py            # quantum.html: all interactive drawings

To play the lamp game, download the repository and open `who-draws-the-line/kids.en.html` in a browser.

The ideas and pictures come from a person; the calculations, code, proofs and most of the text were made with an AI assistant (Claude). We claim no new results.
