import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FinCases

/-!
# Разрез с самым слабым взаимодействием

Мир — кубит A и часть B. Части взаимодействуют. Известно одно имя: величина `O` принадлежит A.
Сколько разрезов, где взаимодействие самое слабое?
-/

namespace Weakest

open Matrix Kronecker

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Матрица на мире из кубита A и части B. -/
abbrev World (n : Type*) := Matrix (Fin 2 × n) (Fin 2 × n) ℂ

/-- Клетка `(i, j)` кубита A: матрица, которая действует на B. -/
def block (K : World n) (i j : Fin 2) : Matrix n n ℂ := of fun a b => K (i, a) (j, b)

/-- Закон части A: усреднили по B. -/
noncomputable def ofA (K : World n) : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun i j => (block K i j).trace / Fintype.card n

/-- Закон части B: усреднили по A. -/
noncomputable def ofB (K : World n) : Matrix n n ℂ := (1 / 2 : ℂ) • (block K 0 0 + block K 1 1)

/-- Взаимодействие: что осталось от закона, когда убрали законы частей (общее среднее вычли дважды,
поэтому один раз вернули). -/
noncomputable def interaction (K : World n) : World n :=
  K - ofA K ⊗ₖ 1 - 1 ⊗ₖ ofB K + (K.trace / (2 * Fintype.card n)) • 1

/-- Сумма квадратов модулей всех клеток. -/
def size {m : Type*} [Fintype m] (M : Matrix m m ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (M i j)

/-- Сила взаимодействия закона `H` в разрезе `U`. -/
noncomputable def strength (H U : World n) : ℝ := size (interaction (U * H * Uᴴ))

/-- В разрезе `U` величина `O` принадлежит A. -/
def BelongsToA (O U : World n) : Prop := ∃ Z : Matrix (Fin 2) (Fin 2) ℂ, U * O * Uᴴ = Z ⊗ₖ 1

/-- Тот же разрез: оси повернули только внутри A и внутри B. -/
def SameCut (U W : World n) : Prop :=
  ∃ A ∈ unitaryGroup (Fin 2) ℂ, ∃ B ∈ unitaryGroup n ℂ, W = (A ⊗ₖ B) * U

/-- Разрез, где `O` принадлежит A, а взаимодействие слабее всего. -/
structure IsWeakest (H O U : World n) : Prop where
  unitary : U ∈ unitaryGroup (Fin 2 × n) ℂ
  name : BelongsToA O U
  least : ∀ W ∈ unitaryGroup (Fin 2 × n) ℂ, BelongsToA O W → strength H U ≤ strength H W

/-- Названная величина кубита A с двумя разными значениями. -/
def named (z : Fin 2 → ℂ) : World n := diagonal z ⊗ₖ 1

/-! ## Размер матрицы -/

section size
variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
theorem size_eq (M : Matrix m m ℂ) : (size M : ℂ) = (M * Mᴴ).trace := by
  simp [size, trace, mul_apply, Complex.normSq_eq_conj_mul_self, mul_comm]

theorem size_turn {S : Matrix m m ℂ} (hS : S ∈ unitaryGroup m ℂ) (M : Matrix m m ℂ) :
    size (S * M * Sᴴ) = size M := by
  have h : Sᴴ * S = 1 := mem_unitaryGroup_iff'.1 hS
  apply Complex.ofReal_injective
  rw [size_eq, size_eq]
  calc (S * M * Sᴴ * (S * M * Sᴴ)ᴴ).trace = (S * (M * (Sᴴ * S) * Mᴴ * Sᴴ)).trace := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (M * Mᴴ).trace := by
        rw [trace_mul_comm, h, Matrix.mul_one, Matrix.mul_assoc, h, Matrix.mul_one]

theorem size_mul_right {S : Matrix m m ℂ} (hS : S * Sᴴ = 1) (M : Matrix m m ℂ) :
    size (M * S) = size M := by
  apply Complex.ofReal_injective
  rw [size_eq, size_eq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S, hS, Matrix.one_mul]

omit [DecidableEq m] in
theorem size_adjoint (M : Matrix m m ℂ) : size Mᴴ = size M := by
  apply Complex.ofReal_injective
  rw [size_eq, size_eq, conjTranspose_conjTranspose, trace_mul_comm]

omit [DecidableEq m] in
theorem size_sub (M N : Matrix m m ℂ) :
    size (M - N) = size M + size N - 2 * (M * Nᴴ).trace.re := by
  have cross : (N * Mᴴ).trace = star (M * Nᴴ).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  apply Complex.ofReal_injective
  push_cast
  rw [size_eq, size_eq, size_eq, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    trace_sub, trace_sub, trace_sub, cross]
  have := Complex.add_conj (M * Nᴴ).trace
  push_cast at this
  rw [← this]
  simp only [Complex.star_def]
  ring

/-- Вычесть среднее — значит убавить размер на квадрат следа. -/
theorem size_centered [Nonempty m] (M : Matrix m m ℂ) :
    size (M - (M.trace / Fintype.card m) • 1) = size M - Complex.normSq M.trace / Fintype.card m := by
  have card : (Fintype.card m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have card' : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have scalar : size ((M.trace / Fintype.card m) • (1 : Matrix m m ℂ)) =
      Complex.normSq M.trace / Fintype.card m := by
    apply Complex.ofReal_injective
    rw [size_eq]
    simp only [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, trace_smul, trace_one, smul_eq_mul, star_div₀, star_natCast]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [Complex.star_def]
    field_simp
  rw [size_sub, scalar]
  have : (M * ((M.trace / Fintype.card m) • (1 : Matrix m m ℂ))ᴴ).trace =
      ((Complex.normSq M.trace / Fintype.card m : ℝ) : ℂ) := by
    simp only [conjTranspose_smul, conjTranspose_one, Matrix.mul_smul, Matrix.mul_one, trace_smul,
      smul_eq_mul, star_div₀, star_natCast]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [Complex.star_def]
    ring
  rw [this, Complex.ofReal_re]
  ring

end size

/-! ## Сила взаимодействия через клетки -/

omit [DecidableEq n] in
theorem size_blocks (K : World n) : size K =
    size (block K 0 0) + size (block K 0 1) + size (block K 1 0) + size (block K 1 1) := by
  simp only [size, Fintype.sum_prod_type, Fin.sum_univ_two, block, of_apply, Finset.sum_add_distrib]
  ring

omit [DecidableEq n] in
theorem trace_blocks (K : World n) : K.trace = (block K 0 0).trace + (block K 1 1).trace := by
  simp [trace, Fintype.sum_prod_type, block]

/-- Сила взаимодействия: насколько различаются диагональные клетки и насколько боковые клетки не
сводятся к числу. -/
theorem size_interaction [Nonempty n] (K : World n) : size (interaction K) =
    (size (block K 0 0 - block K 1 1)
      - Complex.normSq (block K 0 0 - block K 1 1).trace / Fintype.card n) / 2
    + (size (block K 0 1) - Complex.normSq (block K 0 1).trace / Fintype.card n)
    + (size (block K 1 0) - Complex.normSq (block K 1 0).trace / Fintype.card n) := by
  have card : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have half : ∀ (c : ℂ) (M : Matrix n n ℂ), size (c • M) = Complex.normSq c * size M := fun c M => by
    simp [size, Finset.mul_sum]
  set D := block K 0 0 - block K 1 1 with hD
  have b00 : block (interaction K) 0 0 = (1 / 2 : ℂ) • (D - (D.trace / Fintype.card n) • 1) := by
    ext a b
    simp only [hD, trace_sub, block, interaction, ofA, ofB, trace_blocks K, of_apply, sub_apply,
      add_apply, smul_apply, kroneckerMap_apply, one_apply, smul_eq_mul, Prod.mk.injEq, true_and]
    by_cases h : a = b <;> simp [h] <;> field_simp <;> ring
  have b11 : block (interaction K) 1 1 = (-1 / 2 : ℂ) • (D - (D.trace / Fintype.card n) • 1) := by
    ext a b
    simp only [hD, trace_sub, block, interaction, ofA, ofB, trace_blocks K, of_apply, sub_apply,
      add_apply, smul_apply, kroneckerMap_apply, one_apply, smul_eq_mul, Prod.mk.injEq, true_and]
    by_cases h : a = b <;> simp [h] <;> field_simp <;> ring
  have side : ∀ i j : Fin 2, i ≠ j → block (interaction K) i j =
      block K i j - ((block K i j).trace / Fintype.card n) • 1 := fun i j h => by
    ext a b
    simp [block, interaction, ofA, one_apply, h]
  rw [size_blocks, b00, b11, side 0 1 (by decide), side 1 0 (by decide), half, half, size_centered,
    size_centered, size_centered]
  norm_num [Complex.normSq_apply]
  ring

/-- Проверка определения: сила равна нулю ровно тогда, когда закон складывается из закона A и
закона B. -/
theorem no_interaction_iff [Nonempty n] (K : World n) : size (interaction K) = 0 ↔
    ∃ (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix n n ℂ), K = X ⊗ₖ 1 + 1 ⊗ₖ Y := by
  have card : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  constructor
  · intro zero
    have empty : interaction K = 0 := by
      ext x y
      have rows := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _).1 zero x (Finset.mem_univ x)
      exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Complex.normSq_nonneg _).1 rows y (Finset.mem_univ y))
    refine ⟨ofA K, ofB K - (K.trace / (2 * Fintype.card n)) • 1, ?_⟩
    ext ⟨i, a⟩ ⟨j, b⟩
    have cell := congrFun (congrFun empty (i, a)) (j, b)
    simp only [interaction, sub_apply, add_apply, smul_apply, kroneckerMap_apply, one_apply,
      smul_eq_mul, zero_apply, Prod.mk.injEq] at cell ⊢
    by_cases h : i = j <;> by_cases h' : a = b <;> simp [h, h'] at cell ⊢ <;>
      linear_combination cell
  · rintro ⟨X, Y, rfl⟩
    have number : ∀ c : ℂ, size (c • (1 : Matrix n n ℂ)) -
        Complex.normSq (c • (1 : Matrix n n ℂ)).trace / Fintype.card n = 0 := fun c => by
      have : size (c • (1 : Matrix n n ℂ)) = Complex.normSq c * Fintype.card n := by
        simp [size, one_apply, apply_ite Complex.normSq]
        ring
      rw [this, trace_smul, trace_one, smul_eq_mul, Complex.normSq_mul, Complex.normSq_natCast]
      field_simp
      ring
    have diagonal_cells : block (X ⊗ₖ 1 + 1 ⊗ₖ Y) 0 0 - block (X ⊗ₖ 1 + 1 ⊗ₖ Y) 1 1 =
        (X 0 0 - X 1 1) • 1 := by ext a b; simp [block]; ring
    have side : ∀ i j : Fin 2, i ≠ j → block (X ⊗ₖ 1 + 1 ⊗ₖ Y) i j = X i j • 1 := fun i j h => by
      ext a b; simp [block, one_apply, h]
    rw [size_interaction, diagonal_cells, side 0 1 (by decide), side 1 0 (by decide), number, number,
      number]
    ring

/-! ## Повороты внутри частей ничего не меняют -/

omit [DecidableEq n] in
theorem block_turn (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix n n ℂ) (K : World n) (i j : Fin 2) :
    block ((A ⊗ₖ B) * K * (A ⊗ₖ B)ᴴ) i j =
      ∑ k, ∑ l, (A i k * star (A j l)) • (B * block K k l * Bᴴ) := by
  ext a b
  simp only [block, mul_apply, kroneckerMap_apply, conjTranspose_apply, Fintype.sum_prod_type,
    of_apply, Matrix.sum_apply, smul_apply, smul_eq_mul, star_mul', Finset.sum_mul, Finset.mul_sum]
  simp only [Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  try rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

omit [Fintype n] [DecidableEq n] in
theorem adjoint_kronecker (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext x y; simp [conjTranspose_apply]

theorem kronecker_unitary {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ unitaryGroup (Fin 2) ℂ)
    {B : Matrix n n ℂ} (hB : B ∈ unitaryGroup n ℂ) : A ⊗ₖ B ∈ unitaryGroup (Fin 2 × n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, adjoint_kronecker, ← mul_kronecker_mul]
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hA hB
  rw [hA, hB, one_kronecker_one]

theorem interaction_turn {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ unitaryGroup (Fin 2) ℂ)
    {B : Matrix n n ℂ} (hB : B ∈ unitaryGroup n ℂ) (K : World n) :
    interaction ((A ⊗ₖ B) * K * (A ⊗ₖ B)ᴴ) = (A ⊗ₖ B) * interaction K * (A ⊗ₖ B)ᴴ := by
  have hAA : A * Aᴴ = 1 := mem_unitaryGroup_iff.1 hA
  have hBB : B * Bᴴ = 1 := mem_unitaryGroup_iff.1 hB
  have hB' : Bᴴ * B = 1 := mem_unitaryGroup_iff'.1 hB
  have hS := mem_unitaryGroup_iff.1 (kronecker_unitary hA hB)
  have hS' := mem_unitaryGroup_iff'.1 (kronecker_unitary hA hB)
  rw [star_eq_conjTranspose] at hS hS'
  have a : ofA ((A ⊗ₖ B) * K * (A ⊗ₖ B)ᴴ) = A * ofA K * Aᴴ := by
    have inner : ∀ M : Matrix n n ℂ, (B * M * Bᴴ).trace = M.trace := fun M => by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hB', Matrix.one_mul]
    ext i j
    simp only [ofA, of_apply, block_turn, trace_sum, trace_add, trace_smul, inner, mul_apply,
      conjTranspose_apply, Fin.sum_univ_two, smul_eq_mul]
    ring
  have b : ofB ((A ⊗ₖ B) * K * (A ⊗ₖ B)ᴴ) = B * ofB K * Bᴴ := by
    have columns := mem_unitaryGroup_iff'.1 hA
    have cell : ∀ k l, star (A 0 k) * A 0 l + star (A 1 k) * A 1 l =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) k l := fun k l => by
      rw [← columns]; simp [mul_apply, Fin.sum_univ_two, star_apply]
    have c00 := cell 0 0
    have c01 := cell 0 1
    have c10 := cell 1 0
    have c11 := cell 1 1
    simp only [one_apply_eq, one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at c00 c01 c10 c11
    simp only [ofB, block_turn, Fin.sum_univ_two, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul]
    ext x y
    simp only [smul_apply, add_apply, smul_eq_mul]
    linear_combination (1 / 2 : ℂ) * ((B * block K 0 0 * Bᴴ) x y * c00
      + (B * block K 0 1 * Bᴴ) x y * c10 + (B * block K 1 0 * Bᴴ) x y * c01
      + (B * block K 1 1 * Bᴴ) x y * c11)
  have t : ((A ⊗ₖ B) * K * (A ⊗ₖ B)ᴴ).trace = K.trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hS', Matrix.one_mul]
  simp only [interaction, a, b, t, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hS]
  rw [adjoint_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, hAA, hBB]

/-- В одинаковых разрезах взаимодействие одинаково сильное. -/
theorem same_cut_same_strength {U W : World n} (same : SameCut U W) (H : World n) :
    strength H W = strength H U := by
  obtain ⟨A, hA, B, hB, rfl⟩ := same
  have : (A ⊗ₖ B) * U * H * ((A ⊗ₖ B) * U)ᴴ = (A ⊗ₖ B) * (U * H * Uᴴ) * (A ⊗ₖ B)ᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [strength, this, interaction_turn hA hB, size_turn (kronecker_unitary hA hB), strength]

theorem SameCut.symm {U W : World n} (same : SameCut U W) : SameCut W U := by
  obtain ⟨A, hA, B, hB, rfl⟩ := same
  refine ⟨star A, unitary.star_mem hA, star B, unitary.star_mem hB, ?_⟩
  rw [← Matrix.mul_assoc, ← mul_kronecker_mul, mem_unitaryGroup_iff'.1 hA, mem_unitaryGroup_iff'.1 hB,
    one_kronecker_one, Matrix.one_mul]

theorem SameCut.trans {U V W : World n} (one : SameCut U V) (two : SameCut V W) : SameCut U W := by
  obtain ⟨A, hA, B, hB, rfl⟩ := one
  obtain ⟨A', hA', B', hB', rfl⟩ := two
  exact ⟨A' * A, mul_mem hA' hA, B' * B, mul_mem hB' hB, by
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul]⟩

/-! ## Все разрезы, где `O` принадлежит A -/

/-- Разрез, который отличается только поворотом `V` там, где A в состоянии 1. -/
def frame (V : Matrix n n ℂ) : World n :=
  of fun x y => if x.1 = y.1 then (if x.1 = 0 then (1 : Matrix n n ℂ) else V) x.2 y.2 else 0

theorem frame_mul (V : Matrix n n ℂ) (K : World n) (i j : Fin 2) :
    block (frame V * K) i j = (if i = 0 then 1 else V) * block K i j := by
  ext a b
  fin_cases i <;> simp [block, frame, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem mul_frame (V : Matrix n n ℂ) (K : World n) (i j : Fin 2) :
    block (K * (frame V)ᴴ) i j = block K i j * (if j = 0 then 1 else Vᴴ) := by
  ext a b
  fin_cases j <;> simp [block, frame, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    conjTranspose_apply, one_apply, apply_ite (starRingEnd ℂ), eq_comm]

omit [Fintype n] [DecidableEq n] in
theorem ext_block {K L : World n} (h : ∀ i j, block K i j = block L i j) : K = L := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrFun (congrFun (h i j) a) b

theorem frame_unitary {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) :
    frame V ∈ unitaryGroup (Fin 2 × n) ℂ := by
  have h : V * Vᴴ = 1 := mem_unitaryGroup_iff.1 hV
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  refine ext_block fun i j => ?_
  have cell : block (frame V) i j = if i = j then (if i = 0 then 1 else V) else 0 := by
    ext a b; by_cases same : i = j <;> simp [block, frame, same]
  have one : block (1 : World n) i j = if i = j then 1 else 0 := by
    ext a b; by_cases same : i = j <;> simp [block, one_apply, same]
  rw [mul_frame, cell, one]
  fin_cases i <;> fin_cases j <;> simp [h]

theorem frame_name (z : Fin 2 → ℂ) {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) :
    BelongsToA (named z) (frame V) := by
  have h : V * Vᴴ = 1 := mem_unitaryGroup_iff.1 hV
  refine ⟨diagonal z, ext_block fun i j => ?_⟩
  have b : ∀ i j, block (named z : World n) i j = (diagonal z i j) • 1 := fun i j => by
    ext a b; simp [block, named]
  rw [mul_frame, frame_mul, b]
  change _ = block (named z : World n) i j
  rw [b]
  fin_cases i <;> fin_cases j <;> simp [h]

/-- Любой разрез, где `O` принадлежит A, — это `frame V` с точностью до поворотов внутри частей. -/
theorem every_cut_is_a_frame [Nonempty n] {z : Fin 2 → ℂ} (different : z 0 ≠ z 1) {U : World n}
    (hU : U ∈ unitaryGroup (Fin 2 × n) ℂ) (name : BelongsToA (named z) U) :
    ∃ V ∈ unitaryGroup n ℂ, SameCut (frame V) U := by
  obtain ⟨Z, hZ⟩ := name
  have hUU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  have eigen : ∀ i j a b, z j * U (i, a) (j, b) = ∑ k, Z i k * U (k, a) (j, b) := fun i j a b => by
    have h : U * named z = (Z ⊗ₖ 1) * U := by rw [← hZ, Matrix.mul_assoc _ Uᴴ, hUU, Matrix.mul_one]
    have := congrFun (congrFun h (i, a)) (j, b)
    simp only [named, mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, diagonal_apply, one_apply,
      mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at this
    rw [mul_comm]; exact this
  -- столбцы разных состояний A ортогональны, а каждый столбец единичный
  have gram : ∀ j l, ∑ i, (block U i j)ᴴ * block U i l = if j = l then 1 else 0 := fun j l => by
    ext a b
    have := congrFun (congrFun hUU (j, a)) (l, b)
    simp only [mul_apply, conjTranspose_apply, Fintype.sum_prod_type, one_apply, Prod.mk.injEq] at this
    simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply, block, of_apply, this]
    by_cases h : j = l <;> simp [h, one_apply]
  have alive : ∀ j, ∃ k a b, U (k, a) (j, b) ≠ 0 := fun j => by
    by_contra! none
    have zero : ∀ i, block U i j = 0 := fun i => by ext a b; exact none i a b
    have := gram j j
    simp only [zero, Matrix.mul_zero, Finset.sum_const_zero, if_true] at this
    exact zero_ne_one this
  -- в каждом состоянии A все клетки пропорциональны одной: иначе Z не различала бы состояния
  have minors : ∀ j a b a' b', U (0, a) (j, b) * U (1, a') (j, b') =
      U (0, a') (j, b') * U (1, a) (j, b) := fun j a b a' b' => by
    by_contra minor
    have e := fun i => eigen i j a b
    have e' := fun i => eigen i j a' b'
    simp only [Fin.sum_univ_two] at e e'
    have dne := sub_ne_zero.2 minor
    have z00 : Z 0 0 = z j := mul_right_cancel₀ dne (by
      linear_combination U (1, a) (j, b) * e' 0 - U (1, a') (j, b') * e 0)
    have z01 : Z 0 1 = 0 := mul_right_cancel₀ dne (by
      linear_combination U (0, a') (j, b') * e 0 - U (0, a) (j, b) * e' 0)
    have z10 : Z 1 0 = 0 := mul_right_cancel₀ dne (by
      linear_combination U (1, a) (j, b) * e' 1 - U (1, a') (j, b') * e 1)
    have z11 : Z 1 1 = z j := mul_right_cancel₀ dne (by
      linear_combination U (0, a') (j, b') * e 1 - U (0, a) (j, b) * e' 1)
    have all : ∀ l, z l = z j := fun l => by
      obtain ⟨k, x, y, hk⟩ := alive l
      have := eigen k l x y
      refine mul_right_cancel₀ hk ?_
      fin_cases k <;> simpa [Fin.sum_univ_two, z00, z01, z10, z11] using this
    exact different ((all 0).trans (all 1).symm)
  have split : ∀ j, ∃ (α : Fin 2 → ℂ) (W : Matrix n n ℂ),
      W ∈ unitaryGroup n ℂ ∧ ∀ i, block U i j = α i • W := fun j => by
    obtain ⟨k, a, b, hk⟩ := alive j
    let u : Fin 2 → ℂ := fun i => U (i, a) (j, b)
    let W' := (u k)⁻¹ • block U k j
    have form : ∀ i, block U i j = u i • W' := fun i => by
      ext x y
      have m := minors j a b x y
      simp only [W', smul_apply, smul_eq_mul, block, of_apply]
      have hk' : u k ≠ 0 := hk
      rw [eq_comm, mul_left_comm, inv_mul_eq_iff_eq_mul₀ hk']
      simp only [u]
      fin_cases i <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
        first | linear_combination m | linear_combination -m
    clear_value W'
    let g : ℝ := Complex.normSq (u 0) + Complex.normSq (u 1)
    have positive : 0 < g := by
      have := Complex.normSq_pos.2 hk
      have h0 := Complex.normSq_nonneg (u 0)
      have h1 := Complex.normSq_nonneg (u 1)
      fin_cases k
      · exact add_pos_of_pos_of_nonneg this h1
      · exact add_pos_of_nonneg_of_pos h0 this
    let r : ℂ := (Real.sqrt g : ℂ)
    have square : r * r = g := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt positive.le]
    have rne : r ≠ 0 := by simpa [r] using (Real.sqrt_pos.2 positive).ne'
    refine ⟨fun i => r⁻¹ * u i, r • W', ?_, fun i => ?_⟩
    · have := gram j j
      simp only [form, if_true, Fin.sum_univ_two, conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, ← add_smul] at this
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, ← this]
      congr 1
      rw [show star r = r from Complex.conj_ofReal _, square]
      simp only [g, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, Complex.star_def]
      ring
    · rw [form, smul_smul, mul_right_comm, inv_mul_cancel₀ rne, one_mul]
  obtain ⟨α, W₀, hW₀, h₀⟩ := split 0
  obtain ⟨β, W₁, hW₁, h₁⟩ := split 1
  have w₀ : W₀ᴴ * W₀ = 1 := mem_unitaryGroup_iff'.1 hW₀
  have w₀' : W₀ * W₀ᴴ = 1 := mem_unitaryGroup_iff.1 hW₀
  have w₁ : W₁ᴴ * W₁ = 1 := mem_unitaryGroup_iff'.1 hW₁
  have w₁' : W₁ * W₁ᴴ = 1 := mem_unitaryGroup_iff.1 hW₁
  obtain ⟨o⟩ := ‹Nonempty n›
  have scalar : ∀ {c d : ℂ}, c • (1 : Matrix n n ℂ) = d • 1 → c = d := fun h => by
    simpa using congrFun (congrFun h o) o
  let A : Matrix (Fin 2) (Fin 2) ℂ := of fun i j => if j = 0 then α i else β i
  have hA : A ∈ unitaryGroup (Fin 2) ℂ := by
    have g00 := gram 0 0
    have g01 := gram 0 1
    have g10 := gram 1 0
    have g11 := gram 1 1
    simp only [Fin.sum_univ_two, h₀, h₁, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← add_smul, w₀, w₁, if_true, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, if_false] at g00 g01 g10 g11
    replace g00 := scalar (g00.trans (one_smul ℂ _).symm)
    replace g11 := scalar (g11.trans (one_smul ℂ _).symm)
    replace g01 := congrArg (fun M => W₀ * M * W₁ᴴ) g01
    replace g10 := congrArg (fun M => W₁ * M * W₀ᴴ) g10
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_zero, Matrix.zero_mul] at g01 g10
    rw [← Matrix.mul_assoc, w₀', Matrix.one_mul, w₁', ← zero_smul ℂ (1 : Matrix n n ℂ)] at g01
    rw [← Matrix.mul_assoc, w₁', Matrix.one_mul, w₀', ← zero_smul ℂ (1 : Matrix n n ℂ)] at g10
    replace g01 := scalar g01
    replace g10 := scalar g10
    rw [mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, A, star_apply]
    · simpa [mul_comm] using g00
    · simpa [mul_comm] using g01
    · simpa [mul_comm] using g10
    · simpa [mul_comm] using g11
  refine ⟨star W₀ * W₁, mul_mem (unitary.star_mem hW₀) hW₁, A, hA, W₀, hW₀, ext_block fun i j => ?_⟩
  have product : block ((A ⊗ₖ W₀) * frame (star W₀ * W₁)) i j =
      A i j • (W₀ * (if j = 0 then 1 else star W₀ * W₁)) := by
    ext a b
    fin_cases j <;> simp [block, frame, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Finset.mul_sum, mul_assoc, one_apply]
  rw [product]
  fin_cases j
  · simpa [A] using h₀ i
  · simpa [A, ← Matrix.mul_assoc, star_eq_conjTranspose, w₀'] using h₁ i

/-! ## Сила взаимодействия как функция поворота `V` -/

/-- Насколько поворот `V` ослабляет взаимодействие. -/
noncomputable def gain (H : World n) (V : Matrix n n ℂ) : ℝ :=
  (block H 0 0 * V * block H 1 1 * Vᴴ).trace.re +
    2 / Fintype.card n * Complex.normSq (block H 0 1 * Vᴴ).trace

/-- Сила взаимодействия, пока ничего не повернули и ничего не убавили. Она от `V` не зависит. -/
noncomputable def budget (H : World n) : ℝ :=
  (size (block H 0 0) + size (block H 1 1)
    - Complex.normSq ((block H 0 0).trace - (block H 1 1).trace) / Fintype.card n) / 2
  + 2 * size (block H 0 1)

/-- 1. Для B любого размера: сила взаимодействия — постоянная минус `gain`. -/
theorem strength_frame [Nonempty n] {H : World n} (hermitian : Hᴴ = H) {V : Matrix n n ℂ}
    (hV : V ∈ unitaryGroup n ℂ) : strength H (frame V) = budget H - gain H V := by
  have h : V * Vᴴ = 1 := mem_unitaryGroup_iff.1 hV
  have h' : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hV
  have cells : ∀ i j, (block H i j)ᴴ = block H j i := fun i j => by
    ext a b
    exact congrFun (congrFun hermitian (j, a)) (i, b)
  have b00 : block (frame V * H * (frame V)ᴴ) 0 0 = block H 0 0 := by
    rw [mul_frame, frame_mul]; simp
  have b01 : block (frame V * H * (frame V)ᴴ) 0 1 = block H 0 1 * Vᴴ := by
    rw [mul_frame, frame_mul]; simp
  have b10 : block (frame V * H * (frame V)ᴴ) 1 0 = (block H 0 1 * Vᴴ)ᴴ := by
    rw [mul_frame, frame_mul, conjTranspose_mul, conjTranspose_conjTranspose, cells]; simp
  have b11 : block (frame V * H * (frame V)ᴴ) 1 1 = V * block H 1 1 * Vᴴ := by
    rw [mul_frame, frame_mul]; simp
  have turned : (V * block H 1 1 * Vᴴ).trace = (block H 1 1).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, h', Matrix.one_mul]
  rw [strength, size_interaction, b00, b01, b10, b11, size_sub, trace_sub, turned, size_turn hV,
    size_adjoint, trace_conjTranspose, size_mul_right (by rw [conjTranspose_conjTranspose, h'])]
  have : Complex.normSq (star (block H 0 1 * Vᴴ).trace) = Complex.normSq (block H 0 1 * Vᴴ).trace :=
    Complex.normSq_conj _
  rw [this, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, cells, budget, gain]
  simp only [Matrix.mul_assoc]
  ring

/-! ## Два кубита: разрезы — точки сферы, выигрыш — эллипсоид -/

/-- Поворот кубита B, заданный точкой четырёхмерного пространства. -/
def point (q : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q 0, q 3⟩, ⟨q 2, q 1⟩; ⟨-q 2, q 1⟩, ⟨q 0, -q 3⟩]

/-- Разрез, заданный точкой сферы. -/
def cutAt (q : Fin 4 → ℝ) : World (Fin 2) := frame (point q)

/-- Таблица эллипсоида: её клетки восстановлены по значениям `gain`. -/
noncomputable def ellipsoid (H : World (Fin 2)) : Matrix (Fin 4) (Fin 4) ℝ := of fun i j =>
  (gain H (point (Pi.single i 1 + Pi.single j 1)) - gain H (point (Pi.single i 1 - Pi.single j 1))) / 4

/-- Самая длинная ось одна: у наибольшего собственного числа всего одно направление. -/
def OneLongestAxis (K : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ (top : ℝ) (x : Fin 4 → ℝ), x ⬝ᵥ x = 1 ∧ K *ᵥ x = top • x ∧
    (∀ y, y ⬝ᵥ K *ᵥ y ≤ top * (y ⬝ᵥ y)) ∧ ∀ y, K *ᵥ y = top • y → ∃ c : ℝ, y = c • x

theorem point_add (p q : Fin 4 → ℝ) : point (p + q) = point p + point q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [point] <;> ring

theorem point_smul (c : ℝ) (q : Fin 4 → ℝ) : point (c • q) = (c : ℂ) • point q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [point]

/-- 2. Для двух кубитов выигрыш — квадратичная форма, то есть эллипсоид. -/
theorem gain_is_ellipsoid (H : World (Fin 2)) (q : Fin 4 → ℝ) :
    gain H (point q) = q ⬝ᵥ ellipsoid H *ᵥ q := by
  -- выигрыш линеен по каждому из двух вхождений `V`
  let pair : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun p q => (block H 0 0 * point p * block H 1 1 * (point q)ᴴ).trace.re +
      ((block H 0 1 * (point p)ᴴ).trace * star (block H 0 1 * (point q)ᴴ).trace).re)
    (fun p p' q => by
      simp only [point_add, conjTranspose_add, Matrix.mul_add, Matrix.add_mul, trace_add, add_mul,
        Complex.add_re]
      ring)
    (fun c p q => by
      simp only [point_smul, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
        smul_eq_mul, Complex.star_def, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
      ring)
    (fun p q q' => by
      simp only [point_add, conjTranspose_add, Matrix.mul_add, trace_add, star_add, mul_add,
        Complex.add_re]
      ring)
    (fun c p q => by
      simp only [point_smul, conjTranspose_smul, Matrix.mul_smul, trace_smul, star_mul', star_smul,
        smul_eq_mul, Complex.star_def, Complex.conj_ofReal, mul_left_comm _ (c : ℂ),
        Complex.re_ofReal_mul]
      ring)
  have twice : ∀ p, gain H (point p) = pair p p := fun p => by
    simp only [gain, pair, LinearMap.mk₂_apply, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Fintype.card_fin]
    norm_num
  let axis : Fin 4 → Fin 4 → ℝ := fun i => Pi.single i 1
  have coordinates : q = q 0 • axis 0 + q 1 • axis 1 + q 2 • axis 2 + q 3 • axis 3 := by
    ext i; fin_cases i <;> simp [axis, Pi.single_apply]
  rw [twice]
  conv_lhs => rw [coordinates]
  simp only [ellipsoid, dotProduct, mulVec, of_apply, Fin.sum_univ_four, twice, map_add, map_sub,
    _root_.map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, axis]
  ring

theorem square_sum (q : Fin 4 → ℝ) : q ⬝ᵥ q = q 0 * q 0 + q 1 * q 1 + q 2 * q 2 + q 3 * q 3 := by
  simp [dotProduct, Fin.sum_univ_four]

/-- Любой ненулевой вектор можно сделать единичным. -/
theorem make_unit {y : Fin 4 → ℝ} (alive : y ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ r * r = y ⬝ᵥ y ∧ 0 < y ⬝ᵥ y ∧ (r⁻¹ • y) ⬝ᵥ (r⁻¹ • y) = 1 := by
  have positive : 0 < y ⬝ᵥ y := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 alive
    exact lt_of_lt_of_le (mul_self_pos.2 hi)
      (Finset.single_le_sum (f := fun i => y i * y i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ i))
  have root := Real.mul_self_sqrt positive.le
  refine ⟨Real.sqrt (y ⬝ᵥ y), (Real.sqrt_pos.2 positive).ne', root, positive, ?_⟩
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← mul_inv, root, inv_mul_cancel₀ positive.ne']

theorem point_det (q : Fin 4 → ℝ) : (point q).det = (q ⬝ᵥ q : ℝ) := by
  rw [square_sum, det_fin_two]
  apply Complex.ext <;> simp [point] <;> ring

theorem point_unitary {q : Fin 4 → ℝ} (unit : q ⬝ᵥ q = 1) : point q ∈ unitaryGroup (Fin 2) ℂ := by
  rw [square_sum] at unit
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [point, mul_apply, Fin.sum_univ_two, star_apply] <;> linarith

/-- Общая фаза разрез не меняет. -/
theorem phase_same_cut {c : ℂ} (hc : c * star c = 1) (V : Matrix n n ℂ) :
    SameCut (frame V) (frame (c • V)) := by
  refine ⟨diagonal ![1, c], ?_, 1, one_mem _, ext_block fun i j => ?_⟩
  · rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, star_apply, diagonal_apply]
    simpa using hc
  · ext a b
    fin_cases i <;> fin_cases j <;>
      simp [block, frame, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, one_apply]

/-- Одинаковые разрезы вида `frame` отличаются только числом. -/
theorem same_frames {V W : Matrix n n ℂ} (same : SameCut (frame V) (frame W)) :
    ∃ c : ℂ, W = c • V := by
  obtain ⟨A, hA, B, -, h⟩ := same
  have cell : ∀ i j, block (frame W) i j = A i j • (B * if j = 0 then 1 else V) := fun i j => by
    rw [h]
    ext a b
    fin_cases j <;> simp [block, frame, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Finset.mul_sum, mul_assoc, one_apply]
  have zero : (1 : Matrix n n ℂ) = A 0 0 • B := by
    rw [← Matrix.mul_one B]
    exact Eq.trans (by ext a b; simp [block, frame]) (cell 0 0)
  have one : W = A 1 1 • (B * V) := Eq.trans (by ext a b; simp [block, frame]) (cell 1 1)
  by_cases dead : A 0 0 = 0
  · refine ⟨0, ?_⟩
    rw [dead, zero_smul] at zero
    rw [← Matrix.one_mul W, zero, Matrix.zero_mul, zero_smul]
  · refine ⟨A 1 1 * (A 0 0)⁻¹, ?_⟩
    have : B = (A 0 0)⁻¹ • 1 := by rw [zero, smul_smul, inv_mul_cancel₀ dead, one_smul]
    rw [one, this, Matrix.smul_mul, Matrix.one_mul, smul_smul]

/-- Любой поворот кубита — точка единичной сферы, умноженная на фазу. -/
theorem unitary_is_point {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : V ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ (q : Fin 4 → ℝ) (c : ℂ), q ⬝ᵥ q = 1 ∧ c * star c = 1 ∧ V = c • point q := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ 2 = V.det :=
    ⟨V.det ^ ((2 : ℕ) : ℂ)⁻¹, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  have h : V * Vᴴ = 1 := mem_unitaryGroup_iff.1 hV
  have unit : Complex.normSq c = 1 := by
    have : Complex.normSq V.det = 1 := by
      have := congrArg det h
      rw [det_mul, det_conjTranspose, det_one, Complex.star_def, Complex.mul_conj] at this
      exact_mod_cast this
    rw [← hc, map_pow] at this
    nlinarith [Complex.normSq_nonneg c]
  have phase : c * star c = 1 := by rw [Complex.star_def, Complex.mul_conj, unit, Complex.ofReal_one]
  -- поворот с определителем 1: обратная матрица и сопряжённая совпадают
  let W := star c • V
  have back : V = c • W := by simp only [W]; rw [smul_smul, phase, one_smul]
  have det_W : W.det = 1 := by
    have : star c ^ 2 * c ^ 2 = 1 := by rw [← mul_pow, mul_comm, phase, one_pow]
    simp only [W, det_smul, Fintype.card_fin, ← hc, this]
  have W_unit : W * Wᴴ = 1 := by
    simp only [W, conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]
    rw [phase, one_smul]
  have adj : Wᴴ = W.adjugate := by
    have : W.adjugate * (W * Wᴴ) = W.adjugate := by rw [W_unit, Matrix.mul_one]
    rwa [← Matrix.mul_assoc, adjugate_mul, det_W, one_smul, Matrix.one_mul] at this
  rw [adjugate_fin_two] at adj
  have e11 : star (W 0 0) = W 1 1 := by simpa using congrFun (congrFun adj 0) 0
  have e10 : star (W 0 1) = -W 1 0 := by simpa using congrFun (congrFun adj 1) 0
  let q : Fin 4 → ℝ := ![(W 0 0).re, (W 0 1).im, (W 0 1).re, (W 0 0).im]
  have is_point : W = point q := by
    have r11 := congrArg Complex.re e11
    have i11 := congrArg Complex.im e11
    have r10 := congrArg Complex.re e10
    have i10 := congrArg Complex.im e10
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re,
      Complex.neg_im] at r11 i11 r10 i10
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [point, q] <;> linarith
  refine ⟨q, c, ?_, phase, by rw [← is_point]; exact back⟩
  have := point_det q
  rw [← is_point, det_W] at this
  exact_mod_cast this.symm

/-- 3. Каждый разрез двух кубитов, где `O` принадлежит A, — точка сферы. -/
theorem every_cut_is_a_point {z : Fin 2 → ℂ} (different : z 0 ≠ z 1) {U : World (Fin 2)}
    (hU : U ∈ unitaryGroup (Fin 2 × Fin 2) ℂ) (name : BelongsToA (named z) U) :
    ∃ q : Fin 4 → ℝ, q ⬝ᵥ q = 1 ∧ SameCut (cutAt q) U := by
  obtain ⟨V, hV, same⟩ := every_cut_is_a_frame different hU name
  obtain ⟨q, c, unit, phase, rfl⟩ := unitary_is_point hV
  exact ⟨q, unit, (phase_same_cut phase _).trans same⟩

/-- Одному разрезу отвечают ровно две точки: `q` и `-q`. -/
theorem same_point {p q : Fin 4 → ℝ} (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1) :
    SameCut (cutAt p) (cutAt q) ↔ ∃ c : ℝ, q = c • p := by
  constructor
  · intro same
    obtain ⟨c, h⟩ := same_frames same
    have square : c ^ 2 = 1 := by
      have := congrArg det h
      rw [det_smul, point_det, point_det, hp, hq] at this
      simpa using this.symm
    have cell := fun i j => congrFun (congrFun h i) j
    rcases (by simpa using sq_eq_sq_iff_eq_or_eq_neg.1 (square.trans (one_pow 2).symm) : c = 1 ∨ c = -1) with rfl | rfl
    · refine ⟨1, ?_⟩
      have a := cell 0 0
      have b := cell 0 1
      simp [point] at a b
      ext i; fin_cases i <;> simp [a, b]
    · refine ⟨-1, ?_⟩
      have a := cell 0 0
      have b := cell 0 1
      simp [point, Complex.ext_iff] at a b
      ext i; fin_cases i <;> simp [a, b]
  · rintro ⟨c, rfl⟩
    have square : c * c = 1 := by
      simpa [smul_dotProduct, dotProduct_smul, hp, mul_assoc] using hq
    have : point (c • p) = (c : ℂ) • point p := by
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [point]
    rw [cutAt, cutAt, this]
    exact phase_same_cut (by simp only [Complex.star_def, Complex.conj_ofReal]; exact_mod_cast square) _

/-! ## Главный результат -/

/-- Точка сферы, где квадратичная форма больше всего. -/
def Best (K : Matrix (Fin 4) (Fin 4) ℝ) (q : Fin 4 → ℝ) : Prop :=
  q ⬝ᵥ q = 1 ∧ ∀ p : Fin 4 → ℝ, p ⬝ᵥ p = 1 → p ⬝ᵥ K *ᵥ p ≤ q ⬝ᵥ K *ᵥ q

theorem weakest_iff_best {H : World (Fin 2)} (hermitian : Hᴴ = H) {z : Fin 2 → ℂ}
    (different : z 0 ≠ z 1) {q : Fin 4 → ℝ} (unit : q ⬝ᵥ q = 1) :
    IsWeakest H (named z) (cutAt q) ↔ Best (ellipsoid H) q := by
  have value : ∀ {p : Fin 4 → ℝ}, p ⬝ᵥ p = 1 →
      strength H (cutAt p) = budget H - p ⬝ᵥ ellipsoid H *ᵥ p := fun hp => by
    rw [cutAt, strength_frame hermitian (point_unitary hp), gain_is_ellipsoid]
  constructor
  · intro weakest
    refine ⟨unit, fun p hp => ?_⟩
    have := weakest.least _ (frame_unitary (point_unitary hp)) (frame_name z (point_unitary hp))
    rw [← cutAt, value hp, value unit] at this
    linarith
  · intro best
    refine ⟨frame_unitary (point_unitary unit), frame_name z (point_unitary unit), fun W hW name => ?_⟩
    obtain ⟨p, hp, same⟩ := every_cut_is_a_point different hW name
    rw [same_cut_same_strength same, value hp, value unit]
    linarith [best.2 p hp]

/-- Лучшая точка — это направление самой длинной оси. -/
theorem best_is_axis {K : Matrix (Fin 4) (Fin 4) ℝ} (symmetric : Kᵀ = K) {q : Fin 4 → ℝ}
    (best : Best K q) : K *ᵥ q = (q ⬝ᵥ K *ᵥ q) • q ∧
      ∀ y, y ⬝ᵥ K *ᵥ y ≤ (q ⬝ᵥ K *ᵥ q) * (y ⬝ᵥ y) := by
  obtain ⟨unit, best⟩ := best
  set top := q ⬝ᵥ K *ᵥ q with htop
  have bound : ∀ y, y ⬝ᵥ K *ᵥ y ≤ top * (y ⬝ᵥ y) := fun y => by
    by_cases dead : y = 0
    · simp [dead]
    obtain ⟨r, -, root, positive, one⟩ := make_unit dead
    have := best _ one
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    rw [← mul_assoc, ← mul_inv, root, inv_mul_le_iff₀ positive] at this
    linarith
  refine ⟨?_, bound⟩
  let e := K *ᵥ q - top • q
  have swap : q ⬝ᵥ K *ᵥ e = e ⬝ᵥ K *ᵥ q := by
    rw [dotProduct_mulVec, ← mulVec_transpose, symmetric, dotProduct_comm]
  have linear : e ⬝ᵥ e = e ⬝ᵥ K *ᵥ q - top * (e ⬝ᵥ q) := by
    conv_lhs => rw [show e ⬝ᵥ e = e ⬝ᵥ (K *ᵥ q - top • q) from rfl]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have parabola : ∀ t : ℝ, 0 ≤ (top * (e ⬝ᵥ e) - e ⬝ᵥ K *ᵥ e) * (t * t) + (-2 * (e ⬝ᵥ e)) * t + 0 :=
    fun t => by
      have := bound (q + t • e)
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, swap, dotProduct_comm q e, unit, ← htop] at this
      have scaled : t * (e ⬝ᵥ e) = t * (e ⬝ᵥ K *ᵥ q) - top * (t * (e ⬝ᵥ q)) := by rw [linear]; ring
      linarith
  have flat := discrim_le_zero parabola
  by_contra bent
  obtain ⟨-, -, -, positive, -⟩ := make_unit (sub_ne_zero.2 bent)
  simp only [discrim] at flat
  nlinarith [mul_pos positive positive]

theorem ellipsoid_symmetric (H : World (Fin 2)) : (ellipsoid H)ᵀ = ellipsoid H := by
  have even : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, gain H (-V) = gain H V := fun V => by simp [gain]
  have odd : ∀ q : Fin 4 → ℝ, point (-q) = -point q := fun q => by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [point]
  ext i j
  simp only [ellipsoid, transpose_apply, of_apply]
  have sum : (Pi.single j 1 + Pi.single i 1 : Fin 4 → ℝ) = Pi.single i 1 + Pi.single j 1 :=
    add_comm _ _
  have difference : (Pi.single j 1 - Pi.single i 1 : Fin 4 → ℝ) = -(Pi.single i 1 - Pi.single j 1) :=
    (neg_sub _ _).symm
  rw [sum, difference, odd, even]

/-- 4. Разрез с самым слабым взаимодействием есть всегда. -/
theorem weakest_exists {H : World (Fin 2)} (hermitian : Hᴴ = H) {z : Fin 2 → ℂ}
    (different : z 0 ≠ z 1) : ∃ q : Fin 4 → ℝ, q ⬝ᵥ q = 1 ∧ IsWeakest H (named z) (cutAt q) := by
  have continuous_form : ∀ K : Matrix (Fin 4) (Fin 4) ℝ,
      Continuous fun q : Fin 4 → ℝ => q ⬝ᵥ K *ᵥ q := fun K => by
    simp only [dotProduct, mulVec]
    fun_prop
  have compact : IsCompact {q : Fin 4 → ℝ | q ⬝ᵥ q = 1} := by
    refine (isCompact_Icc (a := fun _ : Fin 4 => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
      (isClosed_eq (by simpa using continuous_form 1) continuous_const) fun q hq => ?_
    rw [Set.mem_setOf_eq, square_sum] at hq
    constructor <;> intro i <;> fin_cases i <;> simp <;>
      nlinarith [mul_self_nonneg (q 0), mul_self_nonneg (q 1), mul_self_nonneg (q 2),
        mul_self_nonneg (q 3)]
  obtain ⟨q, unit, best⟩ := compact.exists_isMaxOn ⟨Pi.single 0 1, by simp⟩
    (continuous_form (ellipsoid H)).continuousOn
  exact ⟨q, unit, (weakest_iff_best hermitian different unit).2 ⟨unit, fun p hp => best hp⟩⟩

/-- 5. Главное. Мир — два кубита, части взаимодействуют, `O` принадлежит A. Разрез с самым слабым
взаимодействием один ровно тогда, когда у эллипсоида одна самая длинная ось. -/
theorem one_weakest_cut_iff {H : World (Fin 2)} (hermitian : Hᴴ = H) {z : Fin 2 → ℂ}
    (different : z 0 ≠ z 1) :
    (∃ U, IsWeakest H (named z) U ∧ ∀ W, IsWeakest H (named z) W → SameCut U W) ↔
      OneLongestAxis (ellipsoid H) := by
  constructor
  · rintro ⟨U, -, only⟩
    obtain ⟨q, unit, weakest⟩ := weakest_exists hermitian different
    obtain ⟨axis, bound⟩ := best_is_axis (ellipsoid_symmetric H)
      ((weakest_iff_best hermitian different unit).1 weakest)
    refine ⟨_, q, unit, axis, bound, fun y hy => ?_⟩
    by_cases dead : y = 0
    · exact ⟨0, by simp [dead]⟩
    obtain ⟨r, rne, -, -, hp⟩ := make_unit dead
    set p := r⁻¹ • y with defp
    have value : p ⬝ᵥ ellipsoid H *ᵥ p = q ⬝ᵥ ellipsoid H *ᵥ q := by
      have : ellipsoid H *ᵥ p = (q ⬝ᵥ ellipsoid H *ᵥ q) • p := by
        rw [defp, mulVec_smul, hy, smul_comm]
      rw [this, dotProduct_smul, hp, smul_eq_mul, mul_one]
    have also : IsWeakest H (named z) (cutAt p) :=
      (weakest_iff_best hermitian different hp).2 ⟨hp, fun x hx => by
        rw [value]; simpa [hx] using bound x⟩
    obtain ⟨c, hc⟩ := (same_point unit hp).1 ((only _ weakest).symm.trans (only _ also))
    refine ⟨r * c, ?_⟩
    rw [← smul_smul, ← hc, defp, smul_smul, mul_inv_cancel₀ rne, one_smul]
  · rintro ⟨top, x, unit, axis, bound, single⟩
    have value : x ⬝ᵥ ellipsoid H *ᵥ x = top := by
      rw [axis, dotProduct_smul, unit, smul_eq_mul, mul_one]
    have weakest : IsWeakest H (named z) (cutAt x) :=
      (weakest_iff_best hermitian different unit).2 ⟨unit, fun p hp => by
        rw [value]; simpa [hp] using bound p⟩
    refine ⟨_, weakest, fun W hW => ?_⟩
    obtain ⟨p, hp, same⟩ := every_cut_is_a_point different hW.unitary hW.name
    refine SameCut.trans ?_ same
    have equal : strength H (cutAt p) = strength H (cutAt x) := le_antisymm
      (by rw [← same_cut_same_strength same]; exact hW.least _ weakest.unitary weakest.name)
      (weakest.least _ (frame_unitary (point_unitary hp)) (frame_name z (point_unitary hp)))
    have best : Best (ellipsoid H) p := (weakest_iff_best hermitian different hp).1
      ⟨frame_unitary (point_unitary hp), frame_name z (point_unitary hp), fun V hV name => by
        rw [equal]; exact weakest.least V hV name⟩
    obtain ⟨axis', -⟩ := best_is_axis (ellipsoid_symmetric H) best
    refine (same_point unit hp).2 (single p ?_)
    have level : p ⬝ᵥ ellipsoid H *ᵥ p = top :=
      le_antisymm (by simpa [hp] using bound p) (value ▸ best.2 x unit)
    rwa [level] at axis'

/-- 6. Если лучший разрез не один, то их целый круг, и на нём все разрезы разные. -/
theorem otherwise_a_circle {H : World (Fin 2)} (hermitian : Hᴴ = H) {z : Fin 2 → ℂ}
    (different : z 0 ≠ z 1) (several : ¬ OneLongestAxis (ellipsoid H)) :
    ∃ circle : ℝ → World (Fin 2), (∀ θ, IsWeakest H (named z) (circle θ)) ∧
      ∀ θ φ, SameCut (circle θ) (circle φ) → Real.sin (θ - φ) = 0 := by
  obtain ⟨q, unit, weakest⟩ := weakest_exists hermitian different
  obtain ⟨axis, bound⟩ := best_is_axis (ellipsoid_symmetric H)
    ((weakest_iff_best hermitian different unit).1 weakest)
  set top := q ⬝ᵥ ellipsoid H *ᵥ q
  obtain ⟨y, hy, free⟩ : ∃ y, ellipsoid H *ᵥ y = top • y ∧ ∀ c : ℝ, y ≠ c • q := by
    by_contra! none
    exact several ⟨top, q, unit, axis, bound, none⟩
  -- вторая ось: убираем из `y` часть вдоль `q` и делаем длину единичной
  let w := y - (q ⬝ᵥ y) • q
  have alive : w ≠ 0 := fun zero => free _ (sub_eq_zero.1 zero)
  obtain ⟨r, -, -, -, hp⟩ := make_unit alive
  set p := r⁻¹ • w with defp
  have across : q ⬝ᵥ p = 0 := by
    simp only [defp, w, dotProduct_smul, dotProduct_sub, unit, smul_eq_mul]; ring
  have axis_p : ellipsoid H *ᵥ p = top • p := by
    simp only [defp, w, mulVec_smul, mulVec_sub, hy, axis]
    ext i; simp; ring
  let turn : ℝ → Fin 4 → ℝ := fun θ => Real.cos θ • q + Real.sin θ • p
  have product : ∀ θ φ, turn θ ⬝ᵥ turn φ = Real.cos (θ - φ) := fun θ φ => by
    simp only [turn, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      unit, hp, across, dotProduct_comm p q, Real.cos_sub]
    ring
  have on_sphere : ∀ θ, turn θ ⬝ᵥ turn θ = 1 := fun θ => by rw [product, sub_self, Real.cos_zero]
  refine ⟨fun θ => cutAt (turn θ), fun θ => ?_, fun θ φ same => ?_⟩
  · have : ellipsoid H *ᵥ turn θ = top • turn θ := by
      simp only [turn, mulVec_add, mulVec_smul, axis, axis_p]
      ext i; simp; ring
    refine (weakest_iff_best hermitian different (on_sphere θ)).2 ⟨on_sphere θ, fun r hr => ?_⟩
    rw [this, dotProduct_smul, on_sphere]
    simpa [hr] using bound r
  · obtain ⟨c, hc⟩ := (same_point (on_sphere θ) (on_sphere φ)).1 same
    have first := product θ φ
    have second := on_sphere φ
    rw [hc, dotProduct_smul, on_sphere, smul_eq_mul, mul_one] at first
    rw [hc, dotProduct_smul, smul_dotProduct, on_sphere, smul_eq_mul, smul_eq_mul, mul_one] at second
    have := Real.sin_sq_add_cos_sq (θ - φ)
    rw [← first] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith [sq c])

/-! ## Оба случая бывают -/

/-- Закон, который переворачивает A с силой `a` или `b`, смотря по состоянию B. -/
def flip (a b : ℝ) : World (Fin 2) := !![0, 1; 1, 0] ⊗ₖ diagonal ![(a : ℂ), (b : ℂ)]

theorem flip_hermitian (a b : ℝ) : (flip a b)ᴴ = flip a b := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases x <;> fin_cases j <;> fin_cases y <;> simp [flip, conjTranspose_apply]

theorem flip_ellipsoid (a b : ℝ) (q : Fin 4 → ℝ) : ellipsoid (flip a b) *ᵥ q =
    ![(a + b) ^ 2 * q 0, 0, 0, (a - b) ^ 2 * q 3] := by
  have value : ∀ p, gain (flip a b) (point p) =
      ((a + b) * p 0) ^ 2 + ((a - b) * p 3) ^ 2 := fun p => by
    simp [gain, flip, block, point, trace_fin_two, mul_apply, Fin.sum_univ_two, Complex.normSq_apply]
    ring
  ext i
  simp only [mulVec, dotProduct, Fin.sum_univ_four, ellipsoid, of_apply, value]
  fin_cases i <;> simp [Pi.single_apply] <;> ring

/-- 7. Один: переворот с силой 1 или 2. Части взаимодействуют в каждом разрезе, где `O`
принадлежит A, а самый слабый разрез один. -/
theorem one_is_possible {z : Fin 2 → ℂ} (different : z 0 ≠ z 1) :
    (∃ U, IsWeakest (flip 1 2) (named z) U ∧
      ∀ W, IsWeakest (flip 1 2) (named z) W → SameCut U W) ∧
    ∀ U ∈ unitaryGroup (Fin 2 × Fin 2) ℂ, BelongsToA (named z) U → 0 < strength (flip 1 2) U := by
  refine ⟨(one_weakest_cut_iff (flip_hermitian 1 2) different).2
    ⟨9, ![1, 0, 0, 0], by simp, ?_, fun y => ?_, fun y hy => ⟨y 0, ?_⟩⟩, fun U hU name => ?_⟩
  · rw [flip_ellipsoid]; ext i; fin_cases i <;> norm_num
  · rw [flip_ellipsoid, square_sum]
    simp [dotProduct, Fin.sum_univ_four]
    nlinarith [mul_self_nonneg (y 1), mul_self_nonneg (y 2), mul_self_nonneg (y 3)]
  · rw [flip_ellipsoid] at hy
    have h1 := congrFun hy 1
    have h2 := congrFun hy 2
    have h3 := congrFun hy 3
    norm_num at h1 h2 h3
    replace h3 : y 3 = 0 := by linarith
    ext i
    fin_cases i <;> simp [h1, h2, h3]
  · obtain ⟨q, unit, same⟩ := every_cut_is_a_point different hU name
    rw [same_cut_same_strength same, cutAt, strength_frame (flip_hermitian 1 2) (point_unitary unit),
      gain_is_ellipsoid, flip_ellipsoid]
    have total : budget (flip 1 2) = 10 := by
      norm_num [budget, size, flip, block, trace_fin_two, Fin.sum_univ_two, Complex.normSq_apply]
    rw [total]
    rw [square_sum] at unit
    simp [dotProduct, Fin.sum_univ_four]
    nlinarith [mul_self_nonneg (q 1), mul_self_nonneg (q 2), mul_self_nonneg (q 3)]

/-- 8. Много: B решает, перевернуть A или нет. Закон меняет `O`, но лучших разрезов целый круг. -/
theorem many_are_possible {z : Fin 2 → ℂ} (different : z 0 ≠ z 1) :
    flip 0 1 * named z ≠ named z * flip 0 1 ∧
    ¬ ∃ U, IsWeakest (flip 0 1) (named z) U ∧
      ∀ W, IsWeakest (flip 0 1) (named z) W → SameCut U W := by
  constructor
  · intro same
    have := congrFun (congrFun same (0, 1)) (1, 1)
    simp [flip, named, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, one_apply] at this
    exact different this.symm
  · rw [one_weakest_cut_iff (flip_hermitian 0 1) different]
    rintro ⟨top, x, unit, axis, bound, single⟩
    have one : top = 1 := by
      have low := bound (![1, 0, 0, 0])
      rw [flip_ellipsoid] at low
      simp at low
      have value : x ⬝ᵥ ellipsoid (flip 0 1) *ᵥ x = top := by
        rw [axis, dotProduct_smul, unit, smul_eq_mul, mul_one]
      rw [flip_ellipsoid] at value
      rw [square_sum] at unit
      simp [dotProduct, Fin.sum_univ_four] at value
      nlinarith [mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
    subst one
    obtain ⟨c, hc⟩ := single (![1, 0, 0, 0]) (by
      rw [flip_ellipsoid]; ext i; fin_cases i <;> simp)
    obtain ⟨d, hd⟩ := single (![0, 0, 0, 1]) (by
      rw [flip_ellipsoid]; ext i; fin_cases i <;> simp)
    have c0 := congrFun hc 0
    have c3 := congrFun hc 3
    have d0 := congrFun hd 0
    have d3 := congrFun hd 3
    simp at c0 c3 d0 d3
    rcases c3 with rfl | h
    · simp at c0
    · rw [h, mul_zero] at d3
      exact one_ne_zero d3

end Weakest
