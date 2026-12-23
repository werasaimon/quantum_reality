# Who draws the line between A and B?

*[По-русски](QUESTION.md) · [For kids: the lamp puzzle](KIDS.en.md)*

**The same vector is entangled or not, depending on how we cut the world in two.** Below, the red state never moves. Only the cut turns, and the entanglement runs between 1 bit and 0.

![A fixed state vector, a turning choice of subsystems, and the resulting entanglement entropy](question.en.gif)

Now remove everyone who could choose the cut. Leave only a state $\Psi$ and a Hamiltonian $H$. Every energy level is a clock hand: it turns at speed $E_k$ and has length $|c_k|$.

```math
\Psi(t)=\sum_k c_k\,e^{-iE_kt/\hbar}\,|k\rangle
```

With no labels on the axes, all that is left is the list

```math
\{(E_k,\ |c_k|^2)\}
```

> **Question.** A list of clock speeds and hand lengths has no "A" and no "B" in it. What is the least we must add to it to get a unique division into parts?

## Formulas and code

Each formula checked in Lean is followed by its code. A formula without code is standard or was checked numerically.

**A cut** is a unitary map $U:\mathcal H\to\mathcal H_A\otimes\mathcal H_B$. In Lean it is an orthonormal basis labelled by pairs "state of A, state of B". The amplitudes form a table $M$:

```math
U|\Psi\rangle=\sum_{ij}M_{ij}\,|i\rangle_A|j\rangle_B
```

```lean
abbrev Cut (n E : Type*) [Fintype n] [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  OrthonormalBasis (n × n) ℂ E
```

```lean
noncomputable def table (cut : Cut n E) (Ψ : E) : Matrix n n ℂ := fun i j => cut.repr Ψ (i, j)
```

**The reduced density matrix** is what A shows when B is left alone:

```math
\rho_A=\mathrm{Tr}_B\,U|\Psi\rangle\langle\Psi|U^\dagger=MM^\dagger
```

```lean
def shadow [Fintype b] [StarRing K] (M : Matrix a b K) : Matrix a a K := M * Mᴴ
```

**The von Neumann entropy** is the entanglement across this cut, in bits:

```math
S(\rho_A)=-\mathrm{Tr}\,\rho_A\log_2\rho_A=-\sum_k p_k\log_2 p_k
```

**The Schmidt decomposition** has the same $p_k$, the squared singular values of $M$:

```math
U|\Psi\rangle=\sum_k\sqrt{p_k}\,|a_k\rangle_A|b_k\rangle_B
```

**The parts are independent** when the table is a column times a row. For two qubits this means $\det M=0$. Otherwise they are **entangled**:

```math
S=0\iff M_{ij}=\alpha_i\beta_j
```

```lean
def Independent (M : Matrix n n ℂ) : Prop :=
  ∃ column row : n → ℂ, M = vecMulVec column row
```

```lean
theorem independent_iff_det_eq_zero (M : Matrix (Fin 2) (Fin 2) K) :
    Independent M ↔ M.det = 0
```

```lean
theorem shadow_detects (M : Matrix (Fin 2) (Fin 2) K) :
    (shadow M).det = 0 ↔ Independent M
```

### One vector, many cuts

In the animation the vector is always the same Bell state:

```math
|\Psi\rangle=\frac{|00\rangle+|11\rangle}{\sqrt2}
```

The cut is turned by $\theta$ in the plane of the 00 and 11 axes:

```math
U_\theta|\Psi\rangle=\cos\!\left(\tfrac{\pi}{4}-\theta\right)|00\rangle+\sin\!\left(\tfrac{\pi}{4}-\theta\right)|11\rangle
```

```math
S(\theta)=h\!\left(\cos^2\!\left(\tfrac{\pi}{4}-\theta\right)\right)
```

This gives 1 bit at $\theta=0$ and zero at $\theta=45°$. Lean has the general fact: every nonzero two-qubit vector is a product in one cut and entangled in another.

```math
h(p)=-p\log_2p-(1-p)\log_2(1-p)
```

```lean
theorem vector_does_not_decide [FiniteDimensional ℂ E] (size : Module.finrank ℂ E = 4)
    {Ψ : E} (hΨ : Ψ ≠ 0) :
    (∃ cut : Cut (Fin 2) E, Independent (table cut Ψ)) ∧
    (∃ cut : Cut (Fin 2) E, ¬ Independent (table cut Ψ))
```

### Time

The Schrödinger equation:

```math
i\hbar\,\partial_t|\Psi\rangle=H|\Psi\rangle
```

Its solution, with $H|k\rangle=E_k|k\rangle$. Each energy axis is a clock hand:

```math
|\Psi(t)\rangle=e^{-iHt/\hbar}|\Psi(0)\rangle=\sum_k c_k\,e^{-iE_kt/\hbar}|k\rangle
```

```lean
noncomputable def hand (speed t : ℝ) : ℂ := ⟨Real.cos (speed * t), Real.sin (speed * t)⟩
```

```lean
noncomputable def turn (V : Matrix n n ℂ) (E : n → ℝ) (t : ℝ) : Matrix n n ℂ :=
  V * diagonal (fun i => hand (-E i) t) * star V
```

```lean
theorem turn_is_unitary {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (E : n → ℝ) (t : ℝ) :
    turn V E t ∈ unitaryGroup n ℂ
```

**The wave function** is the same vector in position axes, $\varphi_k(x)=\langle x|k\rangle$:

```math
\psi(x,t)=\langle x|\Psi(t)\rangle=\sum_k c_k\,\varphi_k(x)\,e^{-iE_kt/\hbar}
```

Only the density is seen, and it contains only energy **differences**. Lean has the case of two waves:

```math
|\psi(x,t)|^2=\sum_{jk}c_j^*c_k\,\varphi_j^*(x)\varphi_k(x)\,e^{i(E_j-E_k)t/\hbar}
```

```lean
theorem only_difference_is_seen (first second t : ℝ) :
    seen first second t = 2 + 2 * Real.cos ((first - second) * t)
```

### Which cuts count as the same

Turns inside A, turns inside B, and swapping the names A and B change nothing:

```math
U'=(V_A\otimes V_B)\,U
```

```lean
def SameParts (first second : Cut n E) : Prop :=
  ∃ U ∈ unitaryGroup n ℂ, ∃ V ∈ unitaryGroup n ℂ,
    (∀ Ψ, table second Ψ = U * table first Ψ * V) ∨
    (∀ Ψ, table second Ψ = U * (table first Ψ)ᵀ * V)
```

```lean
theorem same_parts_same_answer {first second : Cut n E} (same : SameParts first second) (Ψ : E) :
    Independent (table first Ψ) ↔ Independent (table second Ψ)
```

### The Hamiltonian alone is not enough

Suppose the parts do not interact:

```math
UHU^\dagger=H_A\otimes 1+1\otimes H_B
```

```lean
def Quiet (H : E → E) (cut : Cut n E) : Prop :=
  ∃ X Y : Matrix n n ℂ, ∀ Ψ, table cut (H Ψ) = X * table cut Ψ + table cut Ψ * Y
```

Flip the sign of one of the four energy axes:

```math
C=\mathrm{diag}(1,1,1,-1)
```

The Hamiltonian does not notice:

```math
[C,\,H_A\otimes1+1\otimes H_B]=0
```

So the cut $CU$ is just as good. But its entanglement is different, with $|{+}\rangle=(|0\rangle+|1\rangle)/\sqrt2$:

```math
S(|{+}{+}\rangle)=0,\qquad S(C|{+}{+}\rangle)=1
```

```lean
def Chooses (criterion : Cut n E → Prop) : Prop :=
  ∃ cut, criterion cut ∧ ∀ other, criterion other → SameParts cut other
```

```lean
theorem quiet_does_not_choose (cut : Cut (Fin 2) E) (H : E → E) (x y : Fin 2 → ℂ)
    (levels : ∀ Ψ i j, table cut (H Ψ) i j = (x i + y j) * table cut Ψ i j) :
    ¬ Chooses (Quiet (n := Fin 2) H)
```

**What is left without labels.** Any unitary may rename the axes of the world. If the energy levels are nondegenerate, only a list survives of $H$ and $|\Psi\rangle$:

```math
\{(E_k,\ |c_k|^2)\}
```

```lean
theorem only_speeds_and_lengths (c d : n → ℂ)
    (same : ∀ i, Complex.normSq (c i) = Complex.normSq (d i)) :
    ∃ W ∈ unitaryGroup n ℂ, W *ᵥ c = d ∧ ∀ (E : n → ℝ) (t : ℝ), W * turn 1 E t = turn 1 E t * W
```

### One name is enough

Name **one** observable $O$ and declare that it belongs to A:

```math
UOU^\dagger=O_A\otimes 1
```

```lean
def BelongsToA (O : E → E) (cut : Cut n E) : Prop :=
  ∃ Z : Matrix n n ℂ, ∀ Ψ, table cut (O Ψ) = Z * table cut Ψ
```

If the parts do not interact and $[H_A,O_A]\neq0$, the cut of two qubits is now **unique**. The Hamiltonian builds every observable of A out of $O$:

```math
O,\ [H,O],\ [H,[H,O]],\ \dots\ \longrightarrow\ M_2\otimes 1
```

*Why.* $O_A$ and $[H_A,O_A]$ do not commute, and two such matrices generate all $2\times2$ matrices. Once all observables of A are known, so is B: it is everything that commutes with them. Proved in Lean for self-adjoint $H$ and $O$:

```lean
def Physical (O : E → E) : Prop := ∀ Φ Ψ, inner (𝕜 := ℂ) (O Φ) Ψ = inner (𝕜 := ℂ) Φ (O Ψ)
```

```lean
theorem one_name_chooses {H O : E → E} (physicalH : Physical H) (physicalO : Physical O)
    (changes : ∃ Ψ, H (O Ψ) ≠ O (H Ψ)) {cut : Cut (Fin 2) E}
    (quiet : Quiet H cut) (name : BelongsToA O cut) :
    Chooses fun other : Cut (Fin 2) E => Quiet H other ∧ BelongsToA O other
```

```lean
theorem one_name_is_possible (cut : Cut (Fin 2) E) :
    ∃ H O : E → E, Physical H ∧ Physical O ∧ (∃ Ψ, H (O Ψ) ≠ O (H Ψ)) ∧
      Quiet H cut ∧ BelongsToA O cut
```

The last theorem checks that the assumptions can be met: such $H$ and $O$ exist in every cut.

### The parts interact: the weakest cut

Usually the parts do interact:

```math
UHU^\dagger=H_A\otimes 1+1\otimes H_B+H_{AB}
```

Then the Hamiltonian spreads $O$ over the whole world, and the argument above fails. Try this rule: $O$ belongs to A, and the interaction is **weakest**. $H_A$ and $H_B$ are the averages of the Hamiltonian over the other part, $H_{AB}$ is the remainder, and its strength is the squared Frobenius norm:

```math
\|H_{AB}\|^2=\sum_{xy}|(H_{AB})_{xy}|^2
```

```lean
noncomputable def interaction (K : World n) : World n :=
  K - ofA K ⊗ₖ 1 - 1 ⊗ₖ ofB K + (K.trace / (2 * Fintype.card n)) • 1
```

```lean
noncomputable def strength (H U : World n) : ℝ := size (interaction (U * H * Uᴴ))
```

```lean
structure IsWeakest (H O U : World n) : Prop where
  unitary : U ∈ unitaryGroup (Fin 2 × n) ℂ
  name : BelongsToA O U
  least : ∀ W ∈ unitaryGroup (Fin 2 × n) ℂ, BelongsToA O W → strength H U ≤ strength H W
```

A check of the definition: the strength is zero exactly when the Hamiltonian is a sum of one for A and one for B.

```lean
theorem no_interaction_iff [Nonempty n] (K : World n) : size (interaction K) = 0 ↔
    ∃ (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix n n ℂ), K = X ⊗ₖ 1 + 1 ⊗ₖ Y
```

Let A be a qubit, let B have $n$ states, and let $O$ take two different values on A. In the axes of $O$ everything is made of $n\times n$ blocks:

```math
O=\begin{pmatrix}o_0&0\\0&o_1\end{pmatrix}\otimes 1,\qquad H=\begin{pmatrix}P&Q\\Q^\dagger&R\end{pmatrix}
```

All cuts with $O$ in A differ only by one unitary $V$ between the two blocks, up to a global phase. The strength depends on $V$ like this:

```math
\|H_{AB}\|^2=\mathrm{const}-f(V),\qquad f(V)=\mathrm{Tr}\,(PVRV^\dagger)+\frac2n\,\bigl|\mathrm{Tr}\,(QV^\dagger)\bigr|^2
```

```lean
theorem strength_frame [Nonempty n] {H : World n} (hermitian : Hᴴ = H) {V : Matrix n n ℂ}
    (hV : V ∈ unitaryGroup n ℂ) : strength H (frame V) = budget H - gain H V
```

**Two qubits: an ellipsoid.** $V$ is a point of the unit sphere in four dimensions, with $q$ and $-q$ giving the same cut. And $f$ is a quadratic form, an ellipsoid:

```math
V=q_0+i(q_1\sigma_x+q_2\sigma_y+q_3\sigma_z),\qquad |q|=1,\qquad f=q^{T}Kq
```

The weakest cut points along the **longest axis**. It is unique exactly when that axis is unique, that is, when the largest eigenvalue of $K$ is simple:

```lean
def OneLongestAxis (K : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ (top : ℝ) (x : Fin 4 → ℝ), x ⬝ᵥ x = 1 ∧ K *ᵥ x = top • x ∧
    (∀ y, y ⬝ᵥ K *ᵥ y ≤ top * (y ⬝ᵥ y)) ∧ ∀ y, K *ᵥ y = top • y → ∃ c : ℝ, y = c • x
```

```lean
theorem one_weakest_cut_iff {H : World (Fin 2)} (hermitian : Hᴴ = H) {z : Fin 2 → ℂ}
    (different : z 0 ≠ z 1) :
    (∃ U, IsWeakest H (named z) U ∧ ∀ W, IsWeakest H (named z) W → SameCut U W) ↔
      OneLongestAxis (ellipsoid H)
```

If there are several longest axes, there is a whole circle of best cuts:

```lean
theorem otherwise_a_circle {H : World (Fin 2)} (hermitian : Hᴴ = H) {z : Fin 2 → ℂ}
    (different : z 0 ≠ z 1) (several : ¬ OneLongestAxis (ellipsoid H)) :
    ∃ circle : ℝ → World (Fin 2), (∀ θ, IsWeakest H (named z) (circle θ)) ∧
      ∀ θ φ, SameCut (circle θ) (circle φ) → Real.sin (θ - φ) = 0
```

**An exception.** Qubit B decides whether to flip qubit A (as in CNOT). The Hamiltonian changes $O$, yet the two longest axes are equal and no cut is selected:

```math
H=\sigma_x\otimes|1\rangle\langle1|,\qquad O=\sigma_z\otimes1,\qquad f=q_0^2+q_3^2
```

```lean
theorem many_are_possible {z : Fin 2 → ℂ} (different : z 0 ≠ z 1) :
    flip 0 1 * named z ≠ named z * flip 0 1 ∧
    ¬ ∃ U, IsWeakest (flip 0 1) (named z) U ∧
      ∀ W, IsWeakest (flip 0 1) (named z) W → SameCut U W
```

Both cases occur. With `flip 1 2` the parts interact in every cut, and the weakest one is unique:

```lean
theorem one_is_possible {z : Fin 2 → ℂ} (different : z 0 ≠ z 1) :
    (∃ U, IsWeakest (flip 1 2) (named z) U ∧
      ∀ W, IsWeakest (flip 1 2) (named z) W → SameCut U W) ∧
    ∀ U ∈ unitaryGroup (Fin 2 × Fin 2) ℂ, BelongsToA (named z) U → 0 < strength (flip 1 2) U
```

**Why it is almost always unique, for every $n$.** This is an argument on paper; it is not in Lean yet.

1. The maximum of $f$ is a Lipschitz function of $H$, so it is differentiable for almost all $H$.
2. Where it is, all maximisers $V$ and $W$ give the same derivative with respect to $Q$. This means:

```math
c_V\,V=c_W\,W,\qquad c_V=\mathrm{Tr}\,(QV^\dagger)
```

3. If $c_V\neq0$, then $W$ is $V$ times a phase, and the cut is unique.
4. If $c_V=0$ at a maximum, then $P$ and $VRV^\dagger$ would commute. For almost all $H$ one could then turn the phases of $V$: the first term stays, the second grows. So it was not a maximum.

**What the search shows** ([`one_name.py`](../one_name.py), comments in English). All 84 random Hamiltonians had a single best cut, with 2 to 4 states in A and 2 to 4 in B.

**The measure matters.** With the operator norm of $H_{AB}$ instead, one of 12 random Hamiltonians had many best cuts. So "weakest" itself needs a choice of norm.

### With no names, the world freezes

Suppose a rule picks the cut $U$ from $H$ and $|\Psi\rangle$ alone and does not know how the axes are labelled. Time turns the vector, and the cut turns with it. Then the entanglement **never changes**:

```math
U_t\,|\Psi(t)\rangle\sim U_0\,|\Psi(0)\rangle\quad\Rightarrow\quad S(t)=S(0)
```

A world where something happens needs at least one name. Lean has the statement for "entangled or not". This is a special case of [Stoica's theorem](https://arxiv.org/abs/2102.08620). Schwindt made a similar point earlier: ["Nothing happens in the Universe…"](https://arxiv.org/abs/1210.8447).

```lean
def Unnoticed (H : E → E) (W : E ≃ₗᵢ[ℂ] E) : Prop := ∀ Φ, W (H Φ) = H (W Φ)
```

```lean
def Nameless (H : E → E) (rule : E → Cut n E) (Ψ : E) : Prop :=
  ∀ W, Unnoticed H W → SameParts ((rule Ψ).map W) (rule (W Ψ))
```

```lean
theorem rule_without_names_freezes {H : E → E} {rule : E → Cut n E} {Ψ : E}
    (nameless : Nameless H rule Ψ) {W : E ≃ₗᵢ[ℂ] E} (unnoticed : Unnoticed H W) :
    Independent (table (rule (W Ψ)) (W Ψ)) ↔ Independent (table (rule Ψ) Ψ)
```

```lean
theorem nameless_rule_exists {ι : Type*} [Fintype ι] [DecidableEq ι] {H : E → E}
    (axes : OrthonormalBasis ι ℂ E) {energy : ι → ℂ} (different : Function.Injective energy)
    (law : ∀ Φ i, axes.repr (H Φ) i = energy i * axes.repr Φ i) {Ψ : E}
    (alive : ∀ i, axes.repr Ψ i ≠ 0) (cut : Cut n E) :
    ∃ rule : E → Cut n E, rule Ψ = cut ∧ Nameless H rule Ψ
```

The last theorem checks that this is not a statement about nothing: such rules exist, and with any starting cut. So by themselves they select nothing.

## The precise question

No names will not do. One name together with the rule "the interaction is weakest" almost always selects the cut, if A is a qubit. The rule looks only at $H$ and $O$, so the cut stands still while the entanglement in it can change.

> **Is this still true when A is larger than a qubit? Is there an explicit condition on $H$ for the weakest cut to be unique when B has more than two states? And why would nature measure the strength of interaction this way?**

## What is already known

The first five papers were read in full by the AI assistant, the sixth only in part.

- **Zanardi, Lidar, Lloyd:** the cut is [set by the accessible observables](https://arxiv.org/abs/quant-ph/0308043). Our Bell example is already there. They give each part its full algebra and do not ask how few observables would do.
- **Cotler, Penington, Ranard:** the spectrum [almost always fixes a local cut](https://arxiv.org/abs/1702.06142), when one exists. Cuts that $H$ cannot tell apart count as equivalent there. With only two parts, their locality condition is empty.
- **Carroll:** the world [is just the vector](https://arxiv.org/abs/2103.09780). He proposes to look for the cut in which entanglement grows most slowly.
- **Stoica:** $H$ and $\Psi$ alone [cannot give a unique cut](https://arxiv.org/abs/2102.08620) that also sees the state change. Some observables must be given a physical meaning.
- **Loizeau, Sels:** they look for the cut [with the weakest interaction](https://arxiv.org/abs/2409.01391), but without a named observable. Uniqueness beyond local unitaries is called an open question there.
- **Soulas, Franzmann, Di Biagio:** they claim that [$H$ and $\Psi$ together select a cut](https://arxiv.org/abs/2512.07468), against Stoica. As far as we understand, cuts related by a global unitary count as equivalent there.

So the case of no names already has answers, and they are debated. We did not find the rule "**one** name and the weakest interaction" in these papers. It may exist elsewhere, and we would be grateful for a pointer.

We do not know whether the result about the weakest cut is new. Everything here is finite-dimensional and for pure states. The proofs and this text were written with an AI assistant (Claude); Lean checked the proofs in [`Clocks.lean`](../proofs/Clocks.lean), [`Split.lean`](../proofs/Split.lean) and [`Weakest.lean`](../proofs/Weakest.lean).

## References

**Read in full by the AI assistant**

- P. Zanardi, D. A. Lidar, S. Lloyd. [Quantum tensor product structures are observable induced](https://arxiv.org/abs/quant-ph/0308043). Phys. Rev. Lett. 92, 060402 (2004).
- J. S. Cotler, G. R. Penington, D. H. Ranard. [Locality from the spectrum](https://arxiv.org/abs/1702.06142). Commun. Math. Phys. 368, 1267 (2019).
- S. M. Carroll. [Reality as a vector in Hilbert space](https://arxiv.org/abs/2103.09780). 2021.
- O. C. Stoica. [3D-space and the preferred basis cannot uniquely emerge from the quantum structure](https://arxiv.org/abs/2102.08620). Adv. Theor. Math. Phys. 26, 3895 (2022).
- N. Loizeau, D. Sels. [Quantum mereology and subsystems from the spectrum](https://arxiv.org/abs/2409.01391). 2024.

**Read in part**

- A. Soulas, G. Franzmann, A. Di Biagio. [On the emergence of preferred structures in quantum theory](https://arxiv.org/abs/2512.07468). 2025.

**Abstract only**

- J.-M. Schwindt. [Nothing happens in the Universe of the Everett Interpretation](https://arxiv.org/abs/1210.8447). 2012.
- S. M. Carroll, A. Singh. [Quantum mereology: Factorizing Hilbert space into subsystems with quasiclassical dynamics](https://arxiv.org/abs/2005.12938). Phys. Rev. A 103, 022213 (2021).
- O. C. Stoica. [Does the Hamiltonian determine the tensor product structure and the 3d space?](https://arxiv.org/abs/2401.01793). 2024.

**Classics where the concepts come from. The originals were not consulted**

- E. Schmidt. [Zur Theorie der linearen und nichtlinearen Integralgleichungen](https://doi.org/10.1007/BF01449770). Math. Ann. 63, 433 (1907). *the Schmidt decomposition*
- E. Schrödinger. [An undulatory theory of the mechanics of atoms and molecules](https://doi.org/10.1103/PhysRev.28.1049). Phys. Rev. 28, 1049 (1926). *the wave function and its equation*
- J. von Neumann. [Mathematical Foundations of Quantum Mechanics](https://doi.org/10.1515/9781400889921). 1932; Princeton (2018). *the density matrix and entropy*
- E. Schrödinger. [Discussion of probability relations between separated systems](https://doi.org/10.1017/S0305004100013554). Math. Proc. Camb. Philos. Soc. 31, 555 (1935). *the word "entanglement"*
- C. E. Shannon. [A mathematical theory of communication](https://doi.org/10.1002/j.1538-7305.1948.tb01338.x). Bell Syst. Tech. J. 27, 379 (1948). *bits*
- J. S. Bell. [On the Einstein Podolsky Rosen paradox](https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195). Physics 1, 195 (1964). *entangled pairs*

**Tools**

- L. de Moura, S. Ullrich. [The Lean 4 theorem prover and programming language](https://doi.org/10.1007/978-3-030-79876-5_37). 2021.
- The mathlib Community. [The Lean mathematical library](https://doi.org/10.1145/3372885.3373824). 2020.
