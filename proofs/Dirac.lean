import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.LinearCombination

/-!
# Уравнение Дирака как корень из `p² + m²`

Ищем `H`, линейное по импульсу и массе, с `H² = p² + m²`. Среди чисел его нет, среди таблиц есть.
-/

namespace Dirac

open Matrix

variable {K : Type*} [Field K]

/-- 1. Числами корень не извлечь: перекрёстный член `2·a·b·p·m` не исчезает. -/
theorem no_root_in_numbers (two : (2 : K) ≠ 0) (a b : K)
    (root : ∀ p m : K, (a * p + b * m) ^ 2 = p ^ 2 + m ^ 2) : False := by
  have ha : a ^ 2 = 1 := by simpa using root 1 0
  have hb : b ^ 2 = 1 := by simpa using root 0 1
  have cross : 2 * (a * b) = 0 := by linear_combination root 1 1 - ha - hb
  have product : a * b = 0 := (mul_eq_zero.mp cross).resolve_left two
  have : (1 : K) = 0 := by linear_combination -(b ^ 2) * ha - hb + a * b * product
  exact one_ne_zero this

/-- Частица на прямой: корень — таблица 2×2. -/
def line (p m : K) : Matrix (Fin 2) (Fin 2) K := !![m, p; p, -m]

/-- 2. Таблицей корень извлекается. -/
theorem line_squared (p m : K) : line p m * line p m = (p ^ 2 + m ^ 2) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [line, mul_apply, Fin.sum_univ_two] <;> ring

/-- Импульс в пространстве, `σ·p`: та же таблица, что поворачивает спин; `I * I = -1`. -/
def spin (I x y z : K) : Matrix (Fin 2) (Fin 2) K := !![z, x - I * y; x + I * y, -z]

/-- 3. `(σ·p)² = p²`: корень из длины вектора импульса извлекает спин. -/
theorem spin_squared (I x y z : K) (hI : I * I = -1) :
    spin I x y z * spin I x y z = (x ^ 2 + y ^ 2 + z ^ 2) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin, mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination -(y ^ 2) * hI | ring

/-- Таблица единичного направления — зеркало: применил дважды, и всё вернулось. -/
theorem mirror_twice (I x y z : K) (hI : I * I = -1) (unit : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    spin I x y z * spin I x y z = 1 := by
  rw [spin_squared I x y z hI, unit, one_smul]

/-- Отражение: определитель −1. -/
theorem mirror_det (I x y z : K) (hI : I * I = -1) (unit : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (spin I x y z).det = -1 := by
  simp only [spin, det_fin_two_of]
  linear_combination y ^ 2 * hI - unit

/-- Два зеркала подряд — уже не отражение, а поворот: определитель +1. -/
theorem two_mirrors_turn (I x y z x' y' z' : K) (hI : I * I = -1)
    (unit : x ^ 2 + y ^ 2 + z ^ 2 = 1) (unit' : x' ^ 2 + y' ^ 2 + z' ^ 2 = 1) :
    (spin I x y z * spin I x' y' z').det = 1 := by
  rw [det_mul, mirror_det I x y z hI unit, mirror_det I x' y' z' hI unit', neg_mul_neg, one_mul]

/-- Уравнение Дирака в пространстве: четыре числа в пикселе, две пары по два. -/
def space (I x y z m : K) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K :=
  fromBlocks (m • 1) (spin I x y z) (spin I x y z) (-(m • 1))

/-- 4. И в трёх измерениях с массой: `H² = p² + m²`. -/
theorem space_squared (I x y z m : K) (hI : I * I = -1) :
    space I x y z m * space I x y z m = (x ^ 2 + y ^ 2 + z ^ 2 + m ^ 2) • 1 := by
  rw [space, fromBlocks_multiply, spin_squared I x y z hI, ← fromBlocks_one, fromBlocks_smul]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp <;> ring

/-- 5. Энергия любой стоячей волны — один из двух корней: `E² = p² + m²`, знак любой. -/
theorem energy_has_two_signs (I x y z m E : K) (hI : I * I = -1) (v : Fin 2 ⊕ Fin 2 → K)
    (nonzero : v ≠ 0) (wave : space I x y z m *ᵥ v = E • v) :
    E ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + m ^ 2 := by
  have twice : space I x y z m *ᵥ (space I x y z m *ᵥ v) = (E ^ 2) • v := by
    rw [wave, mulVec_smul, wave, smul_smul, sq]
  rw [mulVec_mulVec, space_squared I x y z m hI, smul_mulVec_assoc, one_mulVec] at twice
  obtain ⟨i, hi⟩ := Function.ne_iff.mp nonzero
  exact (mul_right_cancel₀ hi (congrFun twice i)).symm

end Dirac
