import Mathlib.Tactic.LinearCombination

/-!
# Импульс как сдвиг одновременности

Скорость света 1. `g` — множитель Лоренца: `g² · (1 − v²) = 1`.
Наблюдатель летит со скоростью `v`; его координаты `t'`, `x'`, а `t = g(t' + v x')`, `x = g(x' + v t')`.
-/

namespace Relativity

variable {K : Type*} [Field K] (m g v t' x' : K)

/-- 1. Цвет стоячей частицы `m · t` для летящего зависит и от места: появились энергия и импульс. -/
theorem uniform_colour_becomes_stripes :
    m * (g * (t' + v * x')) = (g * m) * t' + (g * m * v) * x' := by ring

/-- 2. На линии «сейчас» (`t' = 0`) полосы даёт один только импульс. -/
theorem stripes_on_now_line : m * (g * (0 + v * x')) = (g * m * v) * x' := by ring

/-- 3. Эти энергия и импульс связаны формулой СТО: `E² − p² = m²`. -/
theorem energy_momentum (lorentz : g ^ 2 * (1 - v ^ 2) = 1) :
    (g * m) ^ 2 - (g * m * v) ^ 2 = m ^ 2 := by linear_combination m ^ 2 * lorentz

/-- 4. Интервал `t² − x²` у всех наблюдателей один. -/
theorem interval (lorentz : g ^ 2 * (1 - v ^ 2) = 1) :
    (g * (t' + v * x')) ^ 2 - (g * (x' + v * t')) ^ 2 = t' ^ 2 - x' ^ 2 := by
  linear_combination (t' ^ 2 - x' ^ 2) * lorentz

end Relativity
