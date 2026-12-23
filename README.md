# Quantum reality

*[По-русски](README.ru.md)*

**[Open the website and play](https://werasaimon.github.io/quantum_reality/)**

**We are inside the world. Nobody looks at it from outside. What can we know from here?**

Questions about quantum mechanics, each one told three ways: as a game for children, as a page with formulas, and as proofs checked by Lean.

## Question 1. Who draws the line between A and B?

![A fixed vector, a turning cut, and entanglement that comes and goes](who-draws-the-line/question.en.gif)

The red vector never moves. Only the way we cut the world into two parts turns, and entanglement appears and disappears. So who makes the cut, if nobody is outside?

- **For children, 6+:** [the lamp puzzle](who-draws-the-line/KIDS.en.md)
- **For scientists:** [the question](who-draws-the-line/QUESTION.en.md)
- **Proofs:** [Lean 4](proofs/README.md)

If you know the answer, or a paper that has it, please [open an issue](https://github.com/werasaimon/quantum_reality/issues).

## Run it

    pip install numpy scipy matplotlib plotly contourpy pygments pytest
    python3 -m pytest          # physics checks
    python3 question.py        # animations and pages (needs pandoc)
    python3 one_name.py        # search for the weakest cut
    python3 draw.py            # quantum.html: all interactive drawings

The ideas and pictures come from a person; the calculations, code, proofs and most of the text were made with an AI assistant (Claude). We do not know whether any of the results are new. Comments in the code are in Russian.
