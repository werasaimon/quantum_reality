import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Кто проводит границу между A и B?

Мир — один вектор `Ψ` в пространстве `E`. Само пространство не знает ни про A, ни про B.
-/

namespace Split

open Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Разрез: оси мира, подписанные парами «состояние A, состояние B». -/
abbrev Cut (n E : Type*) [Fintype n] [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  OrthonormalBasis (n × n) ℂ E

/-- Таблица: в клетке `(i, j)` стоит амплитуда «A в состоянии i, B в состоянии j». -/
noncomputable def table (cut : Cut n E) (Ψ : E) : Matrix n n ℂ := fun i j => cut.repr Ψ (i, j)

/-- Части независимы: таблица — это столбец, умноженный на строку. Иначе они запутаны. -/
def Independent (M : Matrix n n ℂ) : Prop :=
  ∃ column row : n → ℂ, M = vecMulVec column row

/-- Тот же разрез: оси повернули только внутри A и внутри B или поменяли имена A и B. -/
def SameParts (first second : Cut n E) : Prop :=
  ∃ U ∈ unitaryGroup n ℂ, ∃ V ∈ unitaryGroup n ℂ,
    (∀ Ψ, table second Ψ = U * table first Ψ * V) ∨
    (∀ Ψ, table second Ψ = U * (table first Ψ)ᵀ * V)

/-- Части не взаимодействуют: закон `H` действует на A отдельно и на B отдельно. -/
def Quiet (H : E → E) (cut : Cut n E) : Prop :=
  ∃ X Y : Matrix n n ℂ, ∀ Ψ, table cut (H Ψ) = X * table cut Ψ + table cut Ψ * Y

/-- Признак выбирает разрез: подходящий разрез есть, и он по сути один. -/
def Chooses (criterion : Cut n E → Prop) : Prop :=
  ∃ cut, criterion cut ∧ ∀ other, criterion other → SameParts cut other

omit [DecidableEq n] in
theorem independent_mul (U V : Matrix n n ℂ) {M : Matrix n n ℂ} (h : Independent M) :
    Independent (U * M * V) := by
  obtain ⟨column, row, rfl⟩ := h
  refine ⟨U *ᵥ column, row ᵥ* V, ?_⟩
  ext i j
  simp only [mul_apply, vecMulVec_apply, mulVec, vecMul, dotProduct, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]

omit [Fintype n] [DecidableEq n] in
theorem independent_transpose {M : Matrix n n ℂ} (h : Independent M) : Independent Mᵀ := by
  obtain ⟨column, row, rfl⟩ := h
  exact ⟨row, column, by ext i j; simp [vecMulVec_apply, mul_comm]⟩

/-- 1. Запутанность зависит только от разреза, а не от осей внутри частей. -/
theorem same_parts_same_answer {first second : Cut n E} (same : SameParts first second) (Ψ : E) :
    Independent (table first Ψ) ↔ Independent (table second Ψ) := by
  obtain ⟨U, hU, V, hV, h⟩ := same
  have undo : ∀ M : Matrix n n ℂ, star U * (U * M * V) * star V = M := fun M => by
    rw [Matrix.mul_assoc U, ← Matrix.mul_assoc (star U), mem_unitaryGroup_iff'.1 hU,
      Matrix.one_mul, Matrix.mul_assoc, mem_unitaryGroup_iff.1 hV, Matrix.mul_one]
  rcases h with h | h <;> rw [h Ψ]
  · exact ⟨independent_mul U V, fun k => undo (table first Ψ) ▸ independent_mul (star U) (star V) k⟩
  · refine ⟨fun k => independent_mul U V (independent_transpose k), fun k => ?_⟩
    have := independent_mul (star U) (star V) k
    rw [undo] at this
    exact independent_transpose this

omit [DecidableEq n] in
/-- Через любой ненулевой вектор можно провести ось и дополнить её до полного набора осей. -/
theorem axis_along [FiniteDimensional ℂ E] (size : Module.finrank ℂ E = Fintype.card (n × n))
    (start : n × n) {x : E} (hx : x ≠ 0) :
    ∃ axes : Cut n E, axes start = (‖x‖⁻¹ : ℂ) • x := by
  have unit : Orthonormal ℂ (({start} : Set (n × n)).restrict fun _ => (‖x‖⁻¹ : ℂ) • x) :=
    ⟨fun _ => by simp [norm_smul, hx], fun i j different => (different (Subsingleton.elim i j)).elim⟩
  obtain ⟨axes, h⟩ := unit.exists_orthonormalBasis_extension_of_card_eq size
  exact ⟨axes, h start rfl⟩

/-- 2. Подбором разреза любой вектор превращается в любую таблицу `goal` (с точностью до длины). -/
theorem any_table [FiniteDimensional ℂ E] (size : Module.finrank ℂ E = Fintype.card (n × n))
    {Ψ : E} (hΨ : Ψ ≠ 0) {goal : EuclideanSpace ℂ (n × n)} (hgoal : goal ≠ 0) :
    ∃ (cut : Cut n E) (scale : ℂ), scale ≠ 0 ∧ cut.repr Ψ = scale • goal := by
  have corner : Nonempty (n × n) := by
    by_contra empty
    rw [not_nonempty_iff] at empty
    exact hgoal (Subsingleton.elim _ _)
  obtain ⟨start⟩ := corner
  obtain ⟨old, hold⟩ := axis_along size start hΨ
  obtain ⟨new, hnew⟩ := axis_along (E := EuclideanSpace ℂ (n × n)) (by simp) start hgoal
  have lengthΨ : (‖Ψ‖ : ℂ) ≠ 0 := by simpa using hΨ
  have lengthGoal : (‖goal‖ : ℂ) ≠ 0 := by simpa using hgoal
  refine ⟨.ofRepr (old.repr.trans new.repr.symm), ‖Ψ‖ * (‖goal‖⁻¹ : ℂ),
    mul_ne_zero lengthΨ (inv_ne_zero lengthGoal), ?_⟩
  have back : Ψ = (‖Ψ‖ : ℂ) • old start := by rw [hold, smul_smul, mul_inv_cancel₀ lengthΨ, one_smul]
  show new.repr.symm (old.repr Ψ) = _
  rw [MulAction.mul_smul, ← hnew]
  conv_lhs => rw [back]
  rw [_root_.map_smul, _root_.map_smul, old.repr_self, new.repr_symm_single]

theorem not_independent_of_det {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.det ≠ 0) :
    ¬ Independent M := by
  rintro ⟨column, row, rfl⟩
  apply h
  simp only [det_fin_two, vecMulVec_apply]
  ring

/-- 3. Вектор сам ничего не решает: у каждого есть разрез без запутанности и разрез с ней. -/
theorem vector_does_not_decide [FiniteDimensional ℂ E] (size : Module.finrank ℂ E = 4)
    {Ψ : E} (hΨ : Ψ ≠ 0) :
    (∃ cut : Cut (Fin 2) E, Independent (table cut Ψ)) ∧
    (∃ cut : Cut (Fin 2) E, ¬ Independent (table cut Ψ)) := by
  have reach : ∀ goal : Matrix (Fin 2) (Fin 2) ℂ, goal 0 0 = 1 →
      ∃ (cut : Cut (Fin 2) E) (scale : ℂ), scale ≠ 0 ∧ table cut Ψ = scale • goal := by
    intro goal corner
    obtain ⟨cut, scale, h, seen⟩ := any_table (n := Fin 2) (by simpa using size) hΨ
      (goal := fun p => goal p.1 p.2) (fun zero => by simpa [corner] using congrFun zero (0, 0))
    exact ⟨cut, scale, h, by ext i j; exact congrFun seen (i, j)⟩
  constructor
  · obtain ⟨cut, scale, -, seen⟩ := reach !![1, 0; 0, 0] rfl
    refine ⟨cut, ![scale, 0], ![1, 0], ?_⟩
    rw [seen]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply]
  · obtain ⟨cut, scale, h, seen⟩ := reach !![1, 0; 0, 1] rfl
    exact ⟨cut, not_independent_of_det (by rw [seen]; simp [det_fin_two, h])⟩

/-- Тот же набор осей, но у последней оси `(1, 1)` перевёрнут знак. -/
noncomputable def flipLast (cut : Cut (Fin 2) E) : Cut (Fin 2) E :=
  .ofRepr (cut.repr.trans (LinearIsometryEquiv.piLpCongrRight 2 fun p =>
    if p = (1, 1) then LinearIsometryEquiv.neg ℂ else LinearIsometryEquiv.refl ℂ ℂ))

theorem table_flipLast (cut : Cut (Fin 2) E) (Ψ : E) (i j : Fin 2) :
    table (flipLast cut) Ψ i j = (if (i, j) = (1, 1) then -1 else 1) * table cut Ψ i j := by
  show (if (i, j) = ((1, 1) : Fin 2 × Fin 2) then LinearIsometryEquiv.neg ℂ
    else LinearIsometryEquiv.refl ℂ ℂ) (cut.repr Ψ (i, j)) = _
  split_ifs <;> simp [table]

/-- 4. «Части не взаимодействуют» — тоже не выбор. Пусть энергия мира складывается из энергий
частей, `x i + y j`. Тогда подходят минимум два по-настоящему разных разреза. -/
theorem quiet_does_not_choose (cut : Cut (Fin 2) E) (H : E → E) (x y : Fin 2 → ℂ)
    (levels : ∀ Ψ i j, table cut (H Ψ) i j = (x i + y j) * table cut Ψ i j) :
    ¬ Chooses (Quiet (n := Fin 2) H) := by
  have quiet : ∀ other : Cut (Fin 2) E,
      (∀ Ψ i j, table other (H Ψ) i j = (x i + y j) * table other Ψ i j) → Quiet H other :=
    fun other h => ⟨diagonal x, diagonal y, fun Ψ => by
      ext i j
      rw [h, add_apply, diagonal_mul, mul_diagonal]
      ring⟩
  rintro ⟨chosen, -, only⟩
  have one := only cut (quiet cut levels)
  have two := only (flipLast cut) (quiet _ fun Ψ i j => by
    rw [table_flipLast, table_flipLast, levels]; ring)
  -- вектор из одних единиц: в первом разрезе независим, во втором запутан
  let Ψ : E := cut.repr.symm fun _ => 1
  have ones : ∀ i j, table cut Ψ i j = 1 := fun i j => by simp [table, Ψ]
  have free : Independent (table cut Ψ) :=
    ⟨fun _ => 1, fun _ => 1, by ext i j; simp [ones, vecMulVec_apply]⟩
  refine not_independent_of_det ?_
    ((same_parts_same_answer two Ψ).1 ((same_parts_same_answer one Ψ).2 free))
  simp [det_fin_two, table_flipLast, ones]
  norm_num

/-- Вращение мира, которого закон `H` не замечает. Ход времени — одно из таких. -/
def Unnoticed (H : E → E) (W : E ≃ₗᵢ[ℂ] E) : Prop := ∀ Φ, W (H Φ) = H (W Φ)

/-- Правило не знает имён: повернули вектор `Ψ` незаметным вращением — так же повернулся и разрез.
Требуем это только для истории одного `Ψ`. Требовать для всех векторов сразу нельзя: нулевой вектор
не меняется ни от какого вращения, и такого правила не нашлось бы. -/
def Nameless (H : E → E) (rule : E → Cut n E) (Ψ : E) : Prop :=
  ∀ W, Unnoticed H W → SameParts ((rule Ψ).map W) (rule (W Ψ))

/-- 5. Правило без имён замораживает мир: незаметное вращение никогда не меняет ответ
«запутаны или нет». Частный случай теоремы 2 из статьи O. C. Stoica, arXiv:2102.08620. -/
theorem rule_without_names_freezes {H : E → E} {rule : E → Cut n E} {Ψ : E}
    (nameless : Nameless H rule Ψ) {W : E ≃ₗᵢ[ℂ] E} (unnoticed : Unnoticed H W) :
    Independent (table (rule (W Ψ)) (W Ψ)) ↔ Independent (table (rule Ψ) Ψ) := by
  rw [← same_parts_same_answer (nameless W unnoticed) (W Ψ)]
  have moved : table ((rule Ψ).map W) (W Ψ) = table (rule Ψ) Ψ := by
    ext i j
    simp [table, OrthonormalBasis.map]
  rw [moved]

/-- Если все энергии разные и у вектора есть доля на каждой оси энергии, то вектор на месте
оставляет только одно незаметное вращение: никакое. -/
theorem only_rest_fixes {ι : Type*} [Fintype ι] [DecidableEq ι] {H : E → E}
    (axes : OrthonormalBasis ι ℂ E) {energy : ι → ℂ} (different : Function.Injective energy)
    (law : ∀ Φ i, axes.repr (H Φ) i = energy i * axes.repr Φ i) {Ψ : E}
    (alive : ∀ i, axes.repr Ψ i ≠ 0) {W : E ≃ₗᵢ[ℂ] E} (unnoticed : Unnoticed H W)
    (fixed : W Ψ = Ψ) (Φ : E) : W Φ = Φ := by
  have level : ∀ i, H (axes i) = energy i • axes i := fun i => axes.repr.injective <| by
    ext k
    rw [law, _root_.map_smul, axes.repr_self, PiLp.smul_apply, smul_eq_mul]
    by_cases same : k = i
    · rw [same]
    · simp [EuclideanSpace.single_apply, same]
  have stays : ∀ i k, k ≠ i → axes.repr (W (axes i)) k = 0 := fun i k other => by
    have cell := law (W (axes i)) k
    rw [← unnoticed, level, _root_.map_smul, _root_.map_smul, PiLp.smul_apply, smul_eq_mul] at cell
    have : (energy i - energy k) * axes.repr (W (axes i)) k = 0 := by rw [sub_mul, cell, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun e => other (different e).symm)
  have coordinate : ∀ Θ i, axes.repr (W Θ) i = axes.repr Θ i * axes.repr (W (axes i)) i := by
    intro Θ i
    conv_lhs => rw [← axes.sum_repr Θ]
    simp only [map_sum, _root_.map_smul]
    refine (Finset.sum_apply i _ _).trans ?_
    exact Finset.sum_eq_single i (fun k _ other => by
      rw [PiLp.smul_apply, stays k i other.symm, smul_zero])
      (fun absent => (absent (Finset.mem_univ i)).elim)
  have one : ∀ i, axes.repr (W (axes i)) i = 1 := fun i => by
    have cell := coordinate Ψ i
    rw [fixed] at cell
    exact mul_left_cancel₀ (alive i) (by rw [← cell, mul_one])
  exact axes.repr.injective (by ext i; rw [coordinate, one, mul_one])

/-- 6. Теорема 5 — не о пустом месте: для такого вектора правило без имён существует, причём
с любым начальным разрезом. Значит, оно и не выбирает: начальный разрез всё равно надо назвать. -/
theorem nameless_rule_exists {ι : Type*} [Fintype ι] [DecidableEq ι] {H : E → E}
    (axes : OrthonormalBasis ι ℂ E) {energy : ι → ℂ} (different : Function.Injective energy)
    (law : ∀ Φ i, axes.repr (H Φ) i = energy i * axes.repr Φ i) {Ψ : E}
    (alive : ∀ i, axes.repr Ψ i ≠ 0) (cut : Cut n E) :
    ∃ rule : E → Cut n E, rule Ψ = cut ∧ Nameless H rule Ψ := by
  classical
  let rule : E → Cut n E := fun Φ =>
    if h : ∃ W : E ≃ₗᵢ[ℂ] E, Unnoticed H W ∧ W Ψ = Φ then cut.map h.choose else cut
  have carried : ∀ W, Unnoticed H W → rule (W Ψ) = cut.map W := fun W hW => by
    have h : ∃ W' : E ≃ₗᵢ[ℂ] E, Unnoticed H W' ∧ W' Ψ = W Ψ := ⟨W, hW, rfl⟩
    obtain ⟨hV, same⟩ := h.choose_spec
    have back : Unnoticed H (W.trans h.choose.symm) := fun Φ => h.choose.injective <| by
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply, hV _, hW Φ]
    have rest := only_rest_fixes axes different law alive back
      (h.choose.injective (by simpa using same.symm))
    have equal : h.choose = W := LinearIsometryEquiv.ext fun Φ => by
      have := congrArg h.choose (rest Φ)
      simpa using this.symm
    simp only [rule, dif_pos h, equal]
  have start : rule Ψ = cut := by
    have := carried (.refl ℂ E) fun _ => rfl
    simp only [LinearIsometryEquiv.coe_refl, id] at this
    rw [this]
    exact congrArg OrthonormalBasis.ofRepr (LinearIsometryEquiv.ext fun _ => rfl)
  refine ⟨rule, start, fun W hW => ?_⟩
  rw [start, carried W hW]
  exact ⟨1, one_mem _, 1, one_mem _, .inl fun _ => by simp⟩

/-! ## Одно имя -/

/-- Величина `O` принадлежит части A: она действует на строки таблицы и не трогает B. -/
def BelongsToA (O : E → E) (cut : Cut n E) : Prop :=
  ∃ Z : Matrix n n ℂ, ∀ Ψ, table cut (O Ψ) = Z * table cut Ψ

/-- Физическая величина: действует одинаково на обе стороны скалярного произведения (эрмитова). -/
def Physical (O : E → E) : Prop := ∀ Φ Ψ, inner (𝕜 := ℂ) (O Φ) Ψ = inner (𝕜 := ℂ) Φ (O Ψ)

/-- Вектор мира, у которого в этом разрезе ровно такая таблица. -/
noncomputable def world (cut : Cut n E) (M : Matrix n n ℂ) : E :=
  cut.repr.symm fun p => M p.1 p.2

omit [DecidableEq n] in
theorem table_world (cut : Cut n E) (M : Matrix n n ℂ) : table cut (world cut M) = M := by
  ext i j
  simp [table, world]

omit [DecidableEq n] in
theorem world_table (cut : Cut n E) (Ψ : E) : world cut (table cut Ψ) = Ψ :=
  cut.repr.symm_apply_apply Ψ

omit [DecidableEq n] in
theorem inner_eq_trace (cut : Cut n E) (Φ Ψ : E) :
    inner (𝕜 := ℂ) Φ Ψ = ((table cut Φ)ᴴ * table cut Ψ).trace := by
  rw [← cut.repr.inner_map_map, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp [trace, mul_apply, table, mul_comm]

/-- Перевод таблицы из одного разреза в другой. -/
noncomputable def carry (first second : Cut n E) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun M := table second (world first M)
  map_add' M N := by
    have : world first (M + N) = world first M + world first N := by
      rw [world, world, world, ← map_add]; rfl
    ext i j
    simp [this, table]
  map_smul' c M := by
    have : world first (c • M) = c • world first M := by
      rw [world, world, ← _root_.map_smul]; rfl
    ext i j
    simp [this, table]

/-- Если перевод уважает все действия на A, он сам — действие на A и действие на B. -/
theorem carry_splits [Nonempty n] (τ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (injective : Function.Injective τ)
    (respects : ∀ A, ∃ A', ∀ M, τ (A * M) = A' * τ M) :
    ∃ U V : Matrix n n ℂ, ∀ M, τ M = U * M * V := by
  obtain ⟨o⟩ := ‹Nonempty n›
  have alive : τ (stdBasisMatrix o o 1) ≠ 0 := fun zero => by
    have := congrFun (congrFun (injective (zero.trans (map_zero τ).symm)) o) o
    simp at this
  obtain ⟨p, q, hpq⟩ : ∃ p q, τ (stdBasisMatrix o o 1) p q ≠ 0 := by
    by_contra none
    push_neg at none
    exact alive (by ext i j; exact none i j)
  let U : Matrix n n ℂ := fun i k => τ (stdBasisMatrix k o 1) i q
  have moves : ∀ A A', (∀ M, τ (A * M) = A' * τ M) → U * A = A' * U := fun A A' h => by
    ext i k
    have column : A * stdBasisMatrix k o 1 = ∑ l, A l k • stdBasisMatrix l o 1 := by
      ext a b
      by_cases hb : b = o
      · subst hb
        simp [Matrix.sum_apply, stdBasisMatrix, mul_apply]
      · simp [Matrix.sum_apply, stdBasisMatrix, mul_apply, Ne.symm hb]
    have cell := congrFun (congrFun (h (stdBasisMatrix k o 1)) i) q
    rw [column, map_sum, Matrix.sum_apply] at cell
    simp only [_root_.map_smul, smul_apply, smul_eq_mul] at cell
    rw [mul_apply, mul_apply] at *
    rw [← cell]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have only_zero : ∀ x, U *ᵥ x = 0 → x = 0 := fun x dead => by
    by_contra hx
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
    obtain ⟨A', h⟩ := respects (stdBasisMatrix o k 1)
    have : U *ᵥ (stdBasisMatrix o k 1 *ᵥ x) = 0 := by
      rw [mulVec_mulVec, moves _ _ h, ← mulVec_mulVec, dead, mulVec_zero]
    have hit : stdBasisMatrix o k 1 *ᵥ x = fun a => if o = a then x k else 0 := by
      ext a
      by_cases h : o = a <;> simp [mulVec, dotProduct, stdBasisMatrix, h]
    rw [hit] at this
    have cell := congrFun this p
    simp only [mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Pi.zero_apply] at cell
    exact (mul_ne_zero hpq hk) cell
  have unit : IsUnit U.det := (isUnit_iff_isUnit_det U).1 <| mulVec_injective_iff_isUnit.1
    fun x y same => sub_eq_zero.1 (only_zero _ (by rw [mulVec_sub, sub_eq_zero]; exact same))
  refine ⟨U, U⁻¹ * τ 1, fun M => ?_⟩
  obtain ⟨M', h⟩ := respects M
  have := h 1
  rw [Matrix.mul_one] at this
  rw [this, moves M M' h, Matrix.mul_assoc, ← Matrix.mul_assoc U, mul_nonsing_inv U unit,
    Matrix.one_mul]

/-- След с матрицей-щупом читает одну клетку. -/
theorem trace_probe (P : Matrix n n ℂ) (i j : n) : ((stdBasisMatrix i j 1)ᴴ * P).trace = P i j := by
  simp [trace, mul_apply, stdBasisMatrix, ite_and, apply_ite (starRingEnd ℂ)]

omit [DecidableEq n] in
/-- Сумма квадратов всех клеток равна нулю только у нулевой матрицы. -/
theorem eq_zero_of_trace {A : Matrix n n ℂ} (h : (Aᴴ * A).trace = 0) : A = 0 := by
  have squares : (Aᴴ * A).trace = ((∑ j, ∑ i, Complex.normSq (A i j) : ℝ) : ℂ) := by
    simp [trace, mul_apply, Complex.normSq_eq_conj_mul_self]
  rw [squares, Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _] at h
  ext i j
  exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    Complex.normSq_nonneg _).1 (h j (Finset.mem_univ j)) i (Finset.mem_univ i))

/-- Если действие `U · M · V` сохраняет длины, то `U` и `V` можно взять унитарными. -/
theorem unitary_parts [Nonempty n] {U V : Matrix n n ℂ}
    (lengths : ∀ M N : Matrix n n ℂ, ((U * M * V)ᴴ * (U * N * V)).trace = (Mᴴ * N).trace) :
    ∃ U' ∈ unitaryGroup n ℂ, ∃ V' ∈ unitaryGroup n ℂ, ∀ M, U * M * V = U' * M * V' := by
  obtain ⟨o⟩ := ‹Nonempty n›
  have sandwich : ∀ N, (Uᴴ * U) * N * (V * Vᴴ) = N := fun N => by
    ext i j
    have h := lengths (stdBasisMatrix i j 1) N
    have left : ((U * stdBasisMatrix i j 1 * V)ᴴ * (U * N * V)).trace =
        ((stdBasisMatrix i j 1)ᴴ * ((Uᴴ * U) * N * (V * Vᴴ))).trace := by
      rw [conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rwa [left, trace_probe, trace_probe] at h
  have inverse : (Uᴴ * U) * (V * Vᴴ) = 1 := by simpa using sandwich 1
  have inverse' := mul_eq_one_comm.1 inverse
  have commutes : ∀ N, (Uᴴ * U) * N = N * (Uᴴ * U) := fun N => by
    conv_rhs => rw [← sandwich N]
    rw [Matrix.mul_assoc _ (V * Vᴴ), inverse', Matrix.mul_one]
  let g : ℝ := ∑ k, Complex.normSq (U k o)
  have gram : Uᴴ * U = (g : ℂ) • (1 : Matrix n n ℂ) := by
    have corner : (Uᴴ * U) o o = g := by
      simp [mul_apply, g, Complex.normSq_eq_conj_mul_self]
    ext i j
    have cell := congrFun (congrFun (commutes (stdBasisMatrix j o 1)) i) o
    simp only [mul_apply (M := Uᴴ * U), mul_apply (N := Uᴴ * U), stdBasisMatrix, of_apply, ite_and,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Finset.sum_ite_irrel, Finset.sum_const_zero, corner] at cell
    rw [cell, smul_apply, one_apply]
    by_cases same : i = j
    · simp [same]
    · simp [same, Ne.symm same]
  have positive : 0 < g := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) fun zero => ?_
    rw [gram, ← zero] at inverse
    have := congrFun (congrFun inverse o) o
    simp at this
  let r : ℂ := (Real.sqrt g : ℂ)
  have square : r * r = g := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt positive.le]
  have rne : r ≠ 0 := by
    simpa [r] using (Real.sqrt_pos.2 positive).ne'
  have real : star r = r := Complex.conj_ofReal _
  refine ⟨r⁻¹ • U, ?_, r • V, ?_, fun M => ?_⟩
  · rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, gram, smul_smul, smul_smul, star_inv₀, real, ← square]
    rw [show r⁻¹ * r⁻¹ * (r * r) = 1 by field_simp, one_smul]
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, real, square, ← inverse, gram, Matrix.smul_mul, Matrix.one_mul]
  · rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ rne, one_smul]

/-- Две матрицы 2×2 и их коммутатор дают любую матрицу: явная формула. -/
theorem qubit_span (a b M : Matrix (Fin 2) (Fin 2) ℂ) (ha : a.trace = 0) (hb : b.trace = 0) :
    ((a * a).trace * (b * b).trace - (a * b).trace ^ 2) • M =
      (((a * a).trace * (b * b).trace - (a * b).trace ^ 2) * (M.trace / 2)) • 1 +
      ((M * a).trace * (b * b).trace - (M * b).trace * (a * b).trace) • a +
      ((M * b).trace * (a * a).trace - (M * a).trace * (a * b).trace) • b -
      ((M * (a * b - b * a)).trace / 2) • (a * b - b * a) := by
  have ha' : a 1 1 = - a 0 0 := by rw [trace_fin_two] at ha; linear_combination ha
  have hb' : b 1 1 = - b 0 0 := by rw [trace_fin_two] at hb; linear_combination hb
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [trace_fin_two, mul_apply, Fin.sum_univ_two, ha', hb'] <;> ring

omit [DecidableEq n] in
/-- Сопряжённая величина части A записана сопряжённой матрицей. -/
theorem adjoint_table [DecidableEq n] [Nonempty n] (cut : Cut n E) {P Q : E → E}
    {Z Z' : Matrix n n ℂ}
    (hP : ∀ Ψ, table cut (P Ψ) = Z * table cut Ψ) (hQ : ∀ Ψ, table cut (Q Ψ) = Z' * table cut Ψ)
    (pair : ∀ Φ Ψ, inner (𝕜 := ℂ) (P Φ) Ψ = inner (𝕜 := ℂ) Φ (Q Ψ)) : Zᴴ = Z' := by
  obtain ⟨o⟩ := ‹Nonempty n›
  ext i j
  have h := pair (world cut (stdBasisMatrix i o 1)) (world cut (stdBasisMatrix j o 1))
  rw [inner_eq_trace cut, inner_eq_trace cut, hP, hQ, table_world, table_world, conjTranspose_mul,
    Matrix.mul_assoc] at h
  simpa [trace, mul_apply, stdBasisMatrix, ite_and, Finset.sum_ite_eq] using h

/-- 7. Одного имени хватает. Мир — два кубита, части не взаимодействуют, про одну величину `O`
известно, что она принадлежит A, и закон её меняет. Тогда все такие разрезы — один и тот же. -/
theorem one_name_fixes_the_cut {H O : E → E} (physicalH : Physical H) (physicalO : Physical O)
    (changes : ∃ Ψ, H (O Ψ) ≠ O (H Ψ)) {first second : Cut (Fin 2) E}
    (quiet₁ : Quiet H first) (name₁ : BelongsToA O first)
    (quiet₂ : Quiet H second) (name₂ : BelongsToA O second) : SameParts first second := by
  -- [H, O] тоже принадлежит A: действие на B сокращается
  have commutator : ∀ {cut : Cut (Fin 2) E}, Quiet H cut →
      ∀ {Z}, (∀ Ψ, table cut (O Ψ) = Z * table cut Ψ) →
      ∃ X : Matrix (Fin 2) (Fin 2) ℂ, ∀ Ψ,
        table cut (H (O Ψ) - O (H Ψ)) = (X * Z - Z * X) * table cut Ψ := by
    rintro cut ⟨X, Y, hX⟩ Z hZ
    refine ⟨X, fun Ψ => ?_⟩
    have : table cut (H (O Ψ) - O (H Ψ)) = table cut (H (O Ψ)) - table cut (O (H Ψ)) := by
      ext i j; simp [table]
    rw [this, hX, hZ, hZ, hX]
    noncomm_ring
  obtain ⟨Z, hZ⟩ := name₁
  obtain ⟨Z₂, hZ₂⟩ := name₂
  obtain ⟨X, hK⟩ := commutator quiet₁ hZ
  obtain ⟨X₂, hK₂⟩ := commutator quiet₂ hZ₂
  set K := X * Z - Z * X with defK
  have hermitian : Zᴴ = Z := adjoint_table first hZ hZ physicalO
  have antihermitian : Kᴴ = -K := by
    refine adjoint_table first (P := fun Ψ => H (O Ψ) - O (H Ψ)) (Q := fun Ψ => -(H (O Ψ) - O (H Ψ)))
      hK (fun Ψ => ?_) fun Φ Ψ => ?_
    · rw [Matrix.neg_mul, ← hK]; ext i j; simp [table]
    · rw [inner_sub_left, inner_neg_right, inner_sub_right, physicalH, physicalO, physicalO, physicalH]
      ring
  have Kne : K ≠ 0 := fun zero => by
    obtain ⟨Ψ, h⟩ := changes
    refine h (sub_eq_zero.1 ?_)
    rw [← world_table first (H (O Ψ) - O (H Ψ)), hK, zero, Matrix.zero_mul]
    simp [world]
    rfl
  -- бесследовая часть O
  let a := Z - (Z.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have trace_a : a.trace = 0 := by simp [a, trace_sub, trace_smul]
  have trace_K : K.trace = 0 := by rw [defK, trace_sub, trace_mul_comm, sub_self]
  have trace_aK : (a * K).trace = 0 := by
    have : (Z * K).trace = 0 := by
      rw [defK, Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, trace_mul_comm (Z * X) Z, sub_self]
    simp [a, Matrix.sub_mul, trace_sub, this, trace_K]
  have a_hermitian : aᴴ = a := by
    have : star Z.trace = Z.trace := by rw [← trace_conjTranspose, hermitian]
    simp only [a, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hermitian, star_div₀, this]
    simp
  have a_ne : a ≠ 0 := fun zero => Kne <| by
    rw [defK, sub_eq_zero.1 zero]; simp
  have size : (a * a).trace * (K * K).trace - (a * K).trace ^ 2 ≠ 0 := by
    rw [trace_aK]
    have one : (a * a).trace ≠ 0 := fun h => a_ne <|
      eq_zero_of_trace (by rw [a_hermitian, h])
    have two : (K * K).trace ≠ 0 := fun h => Kne <|
      eq_zero_of_trace (by rw [antihermitian, Matrix.neg_mul, trace_neg, h, neg_zero])
    simpa using ⟨one, two⟩
  -- что переводится из разреза в разрез, замкнуто по сложению и умножению, поэтому это всё
  let τ := carry first second
  let Respected (A : Matrix (Fin 2) (Fin 2) ℂ) : Prop := ∃ A', ∀ M, τ (A * M) = A' * τ M
  have named : ∀ {P : E → E} {A A' : Matrix (Fin 2) (Fin 2) ℂ},
      (∀ Ψ, table first (P Ψ) = A * table first Ψ) →
      (∀ Ψ, table second (P Ψ) = A' * table second Ψ) → Respected A := fun {P A A'} h h' =>
    ⟨A', fun M => by
      show table second (world first (A * M)) = A' * table second (world first M)
      rw [← h', ← world_table first (P (world first M)), h, table_world]⟩
  have one : Respected 1 := ⟨1, fun M => by simp⟩
  have add : ∀ {A B}, Respected A → Respected B → Respected (A + B) := fun ⟨A', h⟩ ⟨B', h'⟩ =>
    ⟨A' + B', fun M => by rw [Matrix.add_mul, map_add, h, h', Matrix.add_mul]⟩
  have scale : ∀ (c : ℂ) {A}, Respected A → Respected (c • A) := fun c _ ⟨A', h⟩ =>
    ⟨c • A', fun M => by rw [Matrix.smul_mul, _root_.map_smul, h, Matrix.smul_mul]⟩
  have mul : ∀ {A B}, Respected A → Respected B → Respected (A * B) := fun ⟨A', h⟩ ⟨B', h'⟩ =>
    ⟨A' * B', fun M => by rw [Matrix.mul_assoc, h, h', Matrix.mul_assoc]⟩
  have sub : ∀ {A B}, Respected A → Respected B → Respected (A - B) := fun {A B} h h' => by
    have := add h (scale (-1) h')
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  have hK' : Respected K := named hK hK₂
  have ha : Respected a := sub (named hZ hZ₂) (scale _ one)
  have all : ∀ A, Respected A := fun A => by
    rw [← one_smul ℂ A, ← inv_mul_cancel₀ size, ← smul_smul, qubit_span a K A trace_a trace_K]
    exact scale _ (sub (add (add (scale _ one) (scale _ ha)) (scale _ hK'))
      (scale _ (sub (mul ha hK') (mul hK' ha))))
  have back : ∀ Ψ, τ (table first Ψ) = table second Ψ := fun Ψ => by
    show table second (world first (table first Ψ)) = _
    rw [world_table]
  have injective : Function.Injective τ := fun M N same => by
    have := congrArg (world second) same
    change world second (table second (world first M)) =
      world second (table second (world first N)) at this
    rw [world_table, world_table] at this
    rw [← table_world first M, this, table_world]
  obtain ⟨U, V, form⟩ := carry_splits τ injective all
  obtain ⟨U', hU, V', hV, same⟩ := unitary_parts (U := U) (V := V) fun M N => by
    rw [← form, ← form]
    show ((table second (world first M))ᴴ * table second (world first N)).trace = _
    rw [← inner_eq_trace, inner_eq_trace first, table_world, table_world]
  exact ⟨U', hU, V', hV, .inl fun Ψ => by rw [← back, form, same]⟩

/-- 8. То же словами «признак выбирает разрез». Сравните с `quiet_does_not_choose`: без имени
признак не выбирает, а с одним именем выбирает. -/
theorem one_name_chooses {H O : E → E} (physicalH : Physical H) (physicalO : Physical O)
    (changes : ∃ Ψ, H (O Ψ) ≠ O (H Ψ)) {cut : Cut (Fin 2) E}
    (quiet : Quiet H cut) (name : BelongsToA O cut) :
    Chooses fun other : Cut (Fin 2) E => Quiet H other ∧ BelongsToA O other :=
  ⟨cut, ⟨quiet, name⟩, fun _ h =>
    one_name_fixes_the_cut physicalH physicalO changes quiet name h.1 h.2⟩

/-- Величина части A, заданная матрицей. -/
noncomputable def onlyA (cut : Cut n E) (Z : Matrix n n ℂ) (Ψ : E) : E :=
  world cut (Z * table cut Ψ)

omit [DecidableEq n] in
theorem onlyA_physical (cut : Cut n E) {Z : Matrix n n ℂ} (hermitian : Zᴴ = Z) :
    Physical (onlyA cut Z) := fun Φ Ψ => by
  rw [inner_eq_trace cut, inner_eq_trace cut, onlyA, onlyA, table_world, table_world,
    conjTranspose_mul, hermitian, Matrix.mul_assoc]

/-- 9. И эта теорема не о пустом месте: в любом разрезе есть закон и величина, для которых все
условия выполнены. Например, закон — матрица Паули X, а величина — матрица Паули Z. -/
theorem one_name_is_possible (cut : Cut (Fin 2) E) :
    ∃ H O : E → E, Physical H ∧ Physical O ∧ (∃ Ψ, H (O Ψ) ≠ O (H Ψ)) ∧
      Quiet H cut ∧ BelongsToA O cut := by
  refine ⟨onlyA cut !![0, 1; 1, 0], onlyA cut !![1, 0; 0, -1],
    onlyA_physical cut (by ext i j; fin_cases i <;> fin_cases j <;> simp),
    onlyA_physical cut (by ext i j; fin_cases i <;> fin_cases j <;> simp),
    ⟨world cut 1, fun same => ?_⟩, ⟨_, 0, fun Ψ => by
      rw [onlyA, table_world, Matrix.mul_zero, add_zero]⟩,
    ⟨_, fun Ψ => table_world cut _⟩⟩
  have cell := congrFun (congrFun (congrArg (table cut) same) 0) 1
  simp only [onlyA, table_world] at cell
  norm_num [mul_apply, Fin.sum_univ_two] at cell

end Split
