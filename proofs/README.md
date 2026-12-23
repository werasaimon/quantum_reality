# Entanglement, spin and gauge fields as small tables

Short Lean 4 proofs of known facts, stated over an arbitrary field or group instead of ℂ.
They grew out of drawing quantum states as coloured pixels. Most of it is certainly known; we do not know whether `Weakest.lean` is new.

| File | What is proved |
|---|---|
| `Entanglement.lean` | 2×2 state is a product iff `det = 0`; local turns keep this; the reduced state detects entanglement; entangled iff every action on A can be mirrored on B; no two full mirrors (B and C) at once; diagonal actions can be copied |
| `Spin.lean` | a 360° turn is `-1`, 720° is `1`; conjugation cannot see the sign; the singlet is invariant |
| `Relativity.lean` | the uniform phase `m·t` becomes `E·t' + p·x'` for a moving observer; `E² − p² = m²` |
| `Dirac.lean` | `p² + m²` has no linear root in numbers, but has one in matrices; both signs of energy satisfy the relation |
| `LieGroup.lean` | spin turns are points of the 3-sphere, closed under multiplication; the Lie bracket |
| `Hypercube.lean` | with no zero amplitudes, a three-part state is a product iff all faces satisfy `a·d = b·c`; the GHZ state shows this fails with zeros |
| `Split.lean` | every nonzero vector is a product in one choice of parts and entangled in another; a law without interaction does not single out the parts either; a label-free rule for choosing the parts makes entanglement constant in time; for two non-interacting qubits one named observable, not conserved by the law, fixes the parts uniquely |
| `Weakest.lean` | interacting parts, one named observable `O` on a qubit A: the interaction strength is a constant minus an explicit function of one unitary, for B of any finite size; for two qubits the weakest-interaction cut is unique iff the largest eigenvalue of an explicit 4×4 form is simple, otherwise there is a circle of them; both cases occur |
| `Clocks.lean` | the brightness of two added waves depends only on the difference of their frequencies, and is constant iff they are equal; time evolution `V · diag(e^(−iEt)) · V†` is unitary, additive in time, and acts on each energy axis as a single phase; states with equal `\|c_k\|` differ only by a unitary commuting with the evolution |
| `Lamps.lean` | a proof a child can do: if two opposite corners of a 2×2 product table are nonzero, all cells are; swapping two cells makes the puzzle solvable |
| `Gauge.lean` | plaquette holonomy under local repainting, for any group; no field iff it can be painted away |

Not proved: anything about our universe, smoothness of the group, emergence of space.

## Check

Lean and Mathlib are pinned to 4.14.0.

    lake exe cache get
    lake build

The proofs were written with an AI assistant (Claude) and checked by Lean.

So far each file was checked one by one with `lake env lean -DwarningAsError=true File.lean`; a full `lake build` from a clean clone has not been tried yet.
