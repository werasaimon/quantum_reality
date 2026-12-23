import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# Повороты спина как группа Ли

Поворот — точка `(w, x, y, z)` гиперсферы `w² + x² + y² + z² = 1`; `I * I = -1`.
Гладкость группы здесь не формализуем: доказаны сфера, умножение на ней и скобка Ли.
-/

namespace LieGroup

open Matrix

variable {K : Type*} [Field K]

/-- Направление бесконечно малого поворота: таблица `σ·v`. -/
def direction (I x y z : K) : Matrix (Fin 2) (Fin 2) K := !![z, x - I * y; x + I * y, -z]

/-- Поворот `w − I·(σ·v)`. -/
def turn (I w x y z : K) : Matrix (Fin 2) (Fin 2) K :=
  !![w - I * z, -(I * x) - y; -(I * x) + y, w + I * z]

/-- 1. Определитель поворота — квадрат расстояния точки от центра: повороты лежат на гиперсфере. -/
theorem turn_det (I w x y z : K) (hI : I * I = -1) :
    (turn I w x y z).det = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 := by
  simp only [turn, det_fin_two_of]
  linear_combination -(z ^ 2 + x ^ 2) * hI

/-- 2. Умножение не выводит со сферы: два поворота подряд — снова поворот, и точка известна. -/
theorem turn_mul (I w x y z w' x' y' z' : K) (hI : I * I = -1) :
    turn I w x y z * turn I w' x' y' z' =
      turn I (w * w' - x * x' - y * y' - z * z') (w * x' + x * w' + y * z' - z * y')
        (w * y' - x * z' + y * w' + z * x') (w * z' + x * y' - y * x' + z * w') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn, mul_apply, Fin.sum_univ_two]
  · linear_combination (z * z' + x * x') * hI
  · linear_combination (z * x' - x * z') * hI
  · linear_combination (x * z' - z * x') * hI
  · linear_combination (z * z' + x * x') * hI

/-- 3. Противоположные точки сферы — один и тот же поворот кубика, но разный знак спина. -/
theorem turn_neg (I w x y z : K) : turn I (-w) (-x) (-y) (-z) = -turn I w x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn] <;> ring

/-- 4. Скобка Ли: разница двух порядков — поворот вокруг третьей, перпендикулярной оси. -/
theorem bracket (I x y z x' y' z' : K) (hI : I * I = -1) :
    direction I x y z * direction I x' y' z' - direction I x' y' z' * direction I x y z =
      (2 * I) • direction I (y * z' - z * y') (z * x' - x * z') (x * y' - y * x') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [direction, mul_apply, Fin.sum_univ_two]
  · ring
  · linear_combination 2 * (z * x' - x * z') * hI
  · linear_combination -2 * (z * x' - x * z') * hI
  · ring

end LieGroup
