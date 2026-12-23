import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# Спин 1/2: поворот, который помнит знак

Кубик поворачивается таблицей `U` дважды, `X ↦ U * X * U⁻¹`, а спин — один раз, `v ↦ U * v`.
`I` — любое число поля с `I * I = -1`, для комплексных чисел это мнимая единица.
-/

namespace Spin

open Matrix

variable {K : Type*} [Field K]

/-- Поворот спина на 180° вокруг оси z. -/
def halfTurnZ (I : K) : Matrix (Fin 2) (Fin 2) K := !![I, 0; 0, -I]

/-- Поворот спина на 180° вокруг оси x. -/
def halfTurnX (I : K) : Matrix (Fin 2) (Fin 2) K := !![0, I; I, 0]

/-- Пара спинов, где ответы всегда противоположны. -/
def opposite : Matrix (Fin 2) (Fin 2) K := !![0, 1; -1, 0]

/-- 1. Полный оборот, 360°, меняет спину знак. -/
theorem full_turn (I : K) (hI : I * I = -1) : halfTurnZ I * halfTurnZ I = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [halfTurnZ, mul_apply, Fin.sum_univ_two, hI]

/-- 2. Два полных оборота, 720°, возвращают всё как было. -/
theorem two_full_turns (I : K) (hI : I * I = -1) :
    (halfTurnZ I * halfTurnZ I) * (halfTurnZ I * halfTurnZ I) = 1 := by
  rw [full_turn I hI, neg_mul_neg, Matrix.one_mul]

/-- 3. Кубик этого знака не видит: `U` и `-U` поворачивают его одинаково. -/
theorem cube_misses_sign (U X : Matrix (Fin 2) (Fin 2) K) (hU : IsUnit U.det) :
    -U * X * (-U)⁻¹ = U * X * U⁻¹ := by
  have inverse : (-U)⁻¹ = -U⁻¹ :=
    inv_eq_right_inv (by rw [neg_mul_neg, mul_nonsing_inv U hU])
  rw [inverse, neg_mul, neg_mul_neg]

/-- 4. Порядок поворотов вокруг разных осей важен: перестановка меняет знак. -/
theorem order_flips_sign (I : K) :
    halfTurnX I * halfTurnZ I = -(halfTurnZ I * halfTurnX I) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [halfTurnX, halfTurnZ, mul_apply, Fin.sum_univ_two]

/-- 5. Зеркало с симметрией: поверни оба спина одинаково, и противоположная пара не изменится. -/
theorem opposite_pair_unmoved (U : Matrix (Fin 2) (Fin 2) K) (hU : U.det = 1) :
    U * opposite * Uᵀ = opposite := by
  rw [det_fin_two] at hU
  ext i j
  fin_cases i <;> fin_cases j <;> simp [opposite, mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination hU | linear_combination -hU | ring

end Spin
