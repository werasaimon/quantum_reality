import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Запутанность как свойство одной таблицы

Состояние двух частей A и B — таблица `M`: строки принадлежат A, столбцы принадлежат B.
Физика не используется: `K` — любое поле, для комплексных чисел `star` — сопряжение.
Длину таблицы до 1 не нормируем: ни одно утверждение от неё не зависит.
-/

namespace Entanglement

open Matrix

variable {K : Type*} [Field K] {a b : Type*}

/-- Части независимы: таблица — это столбец, умноженный на строку. -/
def Independent (M : Matrix a b K) : Prop :=
  ∃ (column : a → K) (row : b → K), M = vecMulVec column row

/-- Тень части A: всё, что можно узнать о целом, не трогая B. -/
def shadow [Fintype b] [StarRing K] (M : Matrix a b K) : Matrix a a K := M * Mᴴ

/-- У B есть зеркало: любое действие `X` на A можно заменить действием `Y` на B. -/
def Mirror [Fintype a] [Fintype b] (M : Matrix a b K) : Prop :=
  ∀ X : Matrix a a K, ∃ Y : Matrix b b K, X * M = M * Y

/-- 1. Проверка `a·d − b·c`: ноль ровно у независимых. -/
theorem independent_iff_det_eq_zero (M : Matrix (Fin 2) (Fin 2) K) :
    Independent M ↔ M.det = 0 := by
  constructor
  · rintro ⟨column, row, rfl⟩
    simp only [det_fin_two, vecMulVec_apply]
    ring
  · intro flat
    rw [det_fin_two] at flat
    by_cases first : M 0 0 = 0
    · by_cases second : M 0 1 = 0
      · refine ⟨![0, 1], M 1, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, first, second]
      · refine ⟨![1, M 1 1 / M 0 1], M 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, first, second]
        simpa [first, second] using flat
    · refine ⟨![1, M 1 0 / M 0 0], M 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, first]
      field_simp
      linear_combination flat

/-- 2. Обратимыми действиями на A и B по отдельности запутанность не создать и не убрать. -/
theorem independent_turn_iff [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (U : Matrix a a K) (V : Matrix b b K) (hU : IsUnit U.det) (hV : IsUnit V.det)
    (M : Matrix a b K) : Independent (U * M * V) ↔ Independent M := by
  have forward : ∀ (U : Matrix a a K) (V : Matrix b b K) (M : Matrix a b K),
      Independent M → Independent (U * M * V) := by
    rintro U V _ ⟨column, row, rfl⟩
    refine ⟨U *ᵥ column, row ᵥ* V, ?_⟩
    ext i j
    simp only [mul_apply, vecMulVec_apply, mulVec, vecMul, dotProduct, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
  refine ⟨fun turned => ?_, forward U V M⟩
  have back := forward U⁻¹ V⁻¹ _ turned
  rwa [show U⁻¹ * (U * M * V) * V⁻¹ = (U⁻¹ * U) * M * (V * V⁻¹) by simp only [Matrix.mul_assoc],
    nonsing_inv_mul U hU, mul_nonsing_inv V hV, Matrix.one_mul, Matrix.mul_one] at back

section Shadow

variable [StarRing K]

/-- 3. Что ни делай с B поворотами, тень A не изменится: по тени целое не восстановить. -/
theorem shadow_turn [Fintype b] [DecidableEq b] (M : Matrix a b K) (V : Matrix b b K)
    (turn : V * Vᴴ = 1) : shadow (M * V) = shadow M := by
  rw [shadow, shadow, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, turn,
    Matrix.one_mul]

/-- 4. Но сам факт запутанности изнутри виден: он записан в определителе своей тени. -/
theorem shadow_detects (M : Matrix (Fin 2) (Fin 2) K) :
    (shadow M).det = 0 ↔ Independent M := by
  rw [independent_iff_det_eq_zero, shadow, det_mul, det_conjTranspose, mul_eq_zero, star_eq_zero,
    or_self]

end Shadow

/-- 5. Обратимая таблица любого размера — зеркало. -/
theorem mirror_of_isUnit_det [Fintype a] [DecidableEq a] (M : Matrix a a K) (h : IsUnit M.det) :
    Mirror M := fun X =>
  ⟨M⁻¹ * (X * M), by rw [← Matrix.mul_assoc, mul_nonsing_inv M h, Matrix.one_mul]⟩

section Reflection

variable [Fintype a] [DecidableEq a]

/-- Отражение: какое действие на B заменяет действие `X` на A. -/
noncomputable def reflect (M X : Matrix a a K) : Matrix a a K := M⁻¹ * (X * M)

/-- Отражение сохраняет устройство действий: «сделать оба» отражается в «сделать оба отражения».
Порядок для B обратный, как в настоящем зеркале: `M * (R₁ * R₂)` значит сначала `R₁`. -/
theorem reflect_mul (M X₁ X₂ : Matrix a a K) (h : IsUnit M.det) :
    reflect M (X₁ * X₂) = reflect M X₁ * reflect M X₂ := by
  simp only [reflect, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc M M⁻¹, mul_nonsing_inv M h, Matrix.one_mul]

/-- Зеркало как симметрия: подействуй на A чем угодно обратимым, на B — обратным отражением,
и целое не изменится. -/
theorem mirror_symmetry (M X : Matrix a a K) (hM : IsUnit M.det) (hX : IsUnit X.det) :
    X * M * (reflect M X)⁻¹ = M := by
  have unit : IsUnit (reflect M X).det := by
    rw [reflect, det_mul, det_mul]
    exact (isUnit_nonsing_inv_det M hM).mul (hX.mul hM)
  have mirrored : X * M = M * reflect M X := by
    rw [reflect, ← Matrix.mul_assoc, mul_nonsing_inv M hM, Matrix.one_mul]
  rw [mirrored, Matrix.mul_assoc, mul_nonsing_inv _ unit, Matrix.mul_one]

end Reflection

/-- 6. Независимые части зеркала не дают: действие на A некому повторить. Верно для любых размеров,
лишь бы у A было хотя бы два состояния, а таблица не была пустой. -/
theorem not_mirror_of_independent [Fintype a] [Fintype b] [DecidableEq a] [Nontrivial a]
    (M : Matrix a b K) (nonzero : M ≠ 0) (independent : Independent M) : ¬ Mirror M := by
  obtain ⟨column, row, rfl⟩ := independent
  intro mirror
  have entry : ∃ i j, column i * row j ≠ 0 := by
    by_contra none
    push_neg at none
    exact nonzero (by ext i j; simpa [vecMulVec_apply] using none i j)
  obtain ⟨i, j, filled⟩ := entry
  obtain ⟨other, different⟩ := exists_ne i
  -- действие «перенести строку i в строку other, остальное стереть» B повторить не может
  obtain ⟨Y, same⟩ := mirror (stdBasisMatrix other i 1)
  have hi : (0 : K) = column i * (row ᵥ* Y) j := by
    have := congrFun (congrFun same i) j
    simpa [mul_apply, stdBasisMatrix, vecMulVec_apply, vecMul, dotProduct, Finset.mul_sum,
      mul_assoc, different] using this
  have ho : column i * row j = column other * (row ᵥ* Y) j := by
    have := congrFun (congrFun same other) j
    simpa [mul_apply, stdBasisMatrix, vecMulVec_apply, vecMul, dotProduct, Finset.mul_sum,
      mul_assoc] using this
  have silent : (row ᵥ* Y) j = 0 :=
    (mul_eq_zero.mp hi.symm).resolve_left (left_ne_zero_of_mul filled)
  exact filled (by rw [ho, silent, mul_zero])

/-- Итог для 2×2: запутанность и зеркало — одно и то же. -/
theorem entangled_iff_mirror (M : Matrix (Fin 2) (Fin 2) K) (nonzero : M ≠ 0) :
    ¬ Independent M ↔ Mirror M := by
  refine ⟨fun entangled => mirror_of_isUnit_det M ?_, fun mirror independent =>
    not_mirror_of_independent M nonzero independent mirror⟩
  exact isUnit_iff_ne_zero.mpr fun flat => entangled ((independent_iff_det_eq_zero M).mpr flat)

section ThreeParts

/-! Три части: вместо таблицы куб чисел `T i j k`, где `i` — состояние A, `j` — B, `k` — C. -/

variable {c : Type*} [Fintype a] [Fintype b] [Fintype c]

/-- Действие на одну только A. -/
def onA (X : Matrix a a K) (T : a → b → c → K) : a → b → c → K :=
  fun i j k => ∑ i', X i i' * T i' j k

/-- Действие на одну только B. -/
def onB (Y : Matrix b b K) (T : a → b → c → K) : a → b → c → K :=
  fun i j k => ∑ j', T i j' k * Y j' j

/-- Действие на одну только C. -/
def onC (Z : Matrix c c K) (T : a → b → c → K) : a → b → c → K :=
  fun i j k => ∑ k', T i j k' * Z k' k

omit [Fintype c] in
theorem onA_onB (X : Matrix a a K) (Y : Matrix b b K) (T : a → b → c → K) :
    onA X (onB Y T) = onB Y (onA X T) := by
  ext i j k
  simp only [onA, onB, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

omit [Fintype b] in
theorem onA_onC (X : Matrix a a K) (Z : Matrix c c K) (T : a → b → c → K) :
    onA X (onC Z T) = onC Z (onA X T) := by
  ext i j k
  simp only [onA, onC, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

omit [Fintype a] in
theorem onB_onC (Y : Matrix b b K) (Z : Matrix c c K) (T : a → b → c → K) :
    onB Y (onC Z T) = onC Z (onB Y T) := by
  ext i j k
  simp only [onB, onC, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

/-- 7. Если одно действие на A отражено в B, а другое в C, их порядок для целого не важен. -/
theorem order_does_not_matter (T : a → b → c → K) {X₁ X₂ : Matrix a a K} {Y : Matrix b b K}
    {Z : Matrix c c K} (inB : onA X₁ T = onB Y T) (inC : onA X₂ T = onC Z T) :
    onA X₁ (onA X₂ T) = onA X₂ (onA X₁ T) := by
  rw [inC, onA_onC, inB, ← onB_onC, ← inC, onA_onB]

/-- 8. Два полных зеркала невозможны: если все действия на A отражены и в B, и в C,
а у A хотя бы два состояния, то целое пусто. Размеры B и C любые. -/
theorem no_two_mirrors [DecidableEq a] [Nontrivial a] (T : a → b → c → K)
    (inB : ∀ X : Matrix a a K, ∃ Y, onA X T = onB Y T)
    (inC : ∀ X : Matrix a a K, ∃ Z, onA X T = onC Z T) : T = 0 := by
  ext i j k
  obtain ⟨other, different⟩ := exists_ne i
  -- «перенеси i в other, потом обратно» и те же шаги в другом порядке дают на строке i разное
  obtain ⟨Y, hY⟩ := inB (stdBasisMatrix i other 1)
  obtain ⟨Z, hZ⟩ := inC (stdBasisMatrix other i 1)
  have same := congrFun (congrFun (congrFun (order_does_not_matter T hY hZ) i) j) k
  simpa [onA, stdBasisMatrix, different, different.symm, ite_and] using same

/-- Куб, где ответы всех трёх частей всегда совпадают. -/
def allAgree [DecidableEq a] : a → a → a → K := fun i j k => if i = j ∧ i = k then 1 else 0

/-- 9. Зато диагональ копируется: действие «на диагонали» отражается и в B, и в C сразу. -/
theorem diagonal_is_copied [DecidableEq a] (weights : a → K) :
    onA (diagonal weights) allAgree = onB (diagonal weights) allAgree ∧
    onA (diagonal weights) allAgree = onC (diagonal weights) allAgree := by
  constructor <;> ext i j k <;> by_cases hj : i = j <;> by_cases hk : i = k <;>
    simp_all [onA, onB, onC, allAgree, diagonal_apply]
  all_goals exact Finset.sum_eq_zero fun x _ => if_neg fun ⟨left, right⟩ => hk (left ▸ right)

end ThreeParts

end Entanglement
