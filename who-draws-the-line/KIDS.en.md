# The lamp puzzle

*For ages 6 and up. [По-русски](KIDS.md)*

## 1. The rule

There are four lamps. There are two buttons on the left and two buttons on top.
A lamp lights up **if both of its buttons are pressed**: the one on the left and the one on top.

**Your job:** light only 1 and 4. They have red rings. The others must stay dark.

<!-- game -->

## 2. Can't do it?

Here are all 16 ways to press the buttons. None of them works.

![All 16 ways to press the buttons, each one marked with a cross](lamps.gif)

**But why?** Try to explain it yourself. Then read on.

- To light 1, you need the upper button on the left and the first button on top.
- To light 4, you need the lower button on the left and the second button on top.
- But that is **all** the buttons! So everything lights up.

You have just **proved a theorem**. A real one, like scientists do.

Lamps 1 and 4 stick together here: you cannot set them one by one with the buttons. The tiniest particles can do this too. It is called **entanglement**.

## 3. The trick

Swap lamps 2 and 4. They are still the same lamps!

![Lamps 2 and 4 trade places, and three buttons solve the puzzle](swap.gif)

Now it works. So it is not only about the lamps. It is also about **how we laid them out**.

## 4. Invisible clocks

It is as if every particle had a clock hand turning inside. You cannot see the hand itself.

![Two pairs of clocks: with the same rhythm the light is steady, with different rhythms it blinks](clocks.en.gif)

Same rhythm: the light is steady. Different rhythms: the light blinks. You only see the **difference**.

## 5. The big question

We laid out the lamps. But who sorted the whole world into pieces, if there is nobody outside?

**Grown-up scientists still argue about this.** Maybe you will find the answer.

---

*For grown-ups.* Real "lamps" are numbers, called amplitudes, not just on or off. The same argument works for numbers, and Lean checked both cases: `corners_light_everything` and `corners_light_everything_in_numbers` in [`proofs/Lamps.lean`](../proofs/Lamps.lean).

The serious version: [Who draws the line between A and B?](QUESTION.en.md) This page was made with an AI assistant (Claude).
