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

end Split
