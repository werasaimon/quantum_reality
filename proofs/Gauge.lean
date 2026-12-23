import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Калибровка: свой поворот в каждом пикселе

Группа `G` любая: круг цветов U(1), SU(2), SU(3) или кубик Рубика. На ребре между пикселями `i` и `j`
стоит правило сравнения `u`. Перекраска пикселей `g` меняет его так: `g i * u * (g j)⁻¹`.
-/

namespace Gauge

variable {G : Type*}

/-- Правило сравнения после перекраски концов ребра. -/
def repaint [Group G] (gi gj u : G) : G := gi * u * gj⁻¹

/-- Обход квадрата по кругу. -/
def loop [Group G] (u₁₂ u₂₃ u₃₄ u₄₁ : G) : G := u₁₂ * u₂₃ * u₃₄ * u₄₁

/-- 1. Для любой группы перекраска меняет ответ обхода только «взглядом» из начальной точки. -/
theorem loop_repaint [Group G] (g₁ g₂ g₃ g₄ u₁₂ u₂₃ u₃₄ u₄₁ : G) :
    loop (repaint g₁ g₂ u₁₂) (repaint g₂ g₃ u₂₃) (repaint g₃ g₄ u₃₄) (repaint g₄ g₁ u₄₁) =
      g₁ * loop u₁₂ u₂₃ u₃₄ u₄₁ * g₁⁻¹ := by
  simp only [loop, repaint, mul_assoc, inv_mul_cancel_left]

/-- 2. Для круга цветов порядок не важен, и ответ обхода не меняется совсем: это магнитное поле. -/
theorem field_unchanged [CommGroup G] (g₁ g₂ g₃ g₄ u₁₂ u₂₃ u₃₄ u₄₁ : G) :
    loop (repaint g₁ g₂ u₁₂) (repaint g₂ g₃ u₂₃) (repaint g₃ g₄ u₃₄) (repaint g₄ g₁ u₄₁) =
      loop u₁₂ u₂₃ u₃₄ u₄₁ := by
  rw [loop_repaint, mul_inv_cancel_comm]

/-- 3. Сравнение соседних цветов по правилу от перекраски тоже не зависит. -/
theorem comparison_unchanged [Group G] (gi gj u ci cj : G) :
    (gi * ci)⁻¹ * repaint gi gj u * (gj * cj) = ci⁻¹ * u * cj := by
  simp only [repaint, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- 4. Поля нет ровно тогда, когда все правила на квадрате можно убрать одной перекраской. -/
theorem no_field_iff [Group G] (u₁₂ u₂₃ u₃₄ u₄₁ : G) :
    loop u₁₂ u₂₃ u₃₄ u₄₁ = 1 ↔ ∃ g₁ g₂ g₃ g₄ : G, repaint g₁ g₂ u₁₂ = 1 ∧ repaint g₂ g₃ u₂₃ = 1 ∧
      repaint g₃ g₄ u₃₄ = 1 ∧ repaint g₄ g₁ u₄₁ = 1 := by
  constructor
  · intro flat
    refine ⟨1, u₁₂, u₁₂ * u₂₃, u₁₂ * u₂₃ * u₃₄, ?_, ?_, ?_, ?_⟩
    · simp [repaint, mul_assoc]
    · simp [repaint, mul_assoc]
    · simp [repaint, mul_assoc]
    · simpa [repaint, loop] using flat
  · rintro ⟨g₁, g₂, g₃, g₄, h₁, h₂, h₃, h₄⟩
    have turned := loop_repaint g₁ g₂ g₃ g₄ u₁₂ u₂₃ u₃₄ u₄₁
    rw [h₁, h₂, h₃, h₄] at turned
    simpa [loop, mul_inv_eq_one] using turned.symm

/-- 5. Обходы двух соседних клеток складываются в обход их общей границы: правило `m` на общем ребре
сокращается. Поэтому путь далеко вокруг поля чувствует всё, что внутри, хотя сам поля не касается. -/
theorem far_path_feels_field [Group G] (a b c d e f m : G) :
    loop b c d m⁻¹ * loop m e f a = b * c * d * e * f * a := by
  simp [loop, mul_assoc]

end Gauge
