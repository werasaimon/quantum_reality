import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Запутанность на гиперкубе

Три части — куб: вершина `(i, j, k)` светится числом `T i j k`, ребро меняет состояние одной части.
-/

namespace Hypercube

variable {K : Type*} [Field K] {a b c : Type*}

/-- Все три части независимы: яркость вершины — произведение трёх чисел. -/
def Independent (T : a → b → c → K) : Prop :=
  ∃ (f : a → K) (g : b → K) (h : c → K), ∀ i j k, T i j k = f i * g j * h k

/-- На каждой грани параллельные рёбра меняют число в одинаковое число раз (`a·d = b·c`). -/
def FacesAgree (T : a → b → c → K) : Prop :=
  (∀ i i' j j' k, T i j k * T i' j' k = T i j' k * T i' j k) ∧
  (∀ i i' j k k', T i j k * T i' j k' = T i j k' * T i' j k) ∧
  (∀ i j j' k k', T i j k * T i j' k' = T i j k' * T i j' k)

/-- 1. Если светятся все вершины, запутанность целиком видна по рёбрам. -/
theorem independent_iff_faces [Nonempty a] [Nonempty b] [Nonempty c] (T : a → b → c → K)
    (bright : ∀ i j k, T i j k ≠ 0) : Independent T ↔ FacesAgree T := by
  constructor
  · rintro ⟨f, g, h, product⟩
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp only [product] <;> ring
  · rintro ⟨ij, ik, jk⟩
    obtain ⟨i₀⟩ := ‹Nonempty a›
    obtain ⟨j₀⟩ := ‹Nonempty b›
    obtain ⟨k₀⟩ := ‹Nonempty c›
    refine ⟨fun i => T i j₀ k₀, fun j => T i₀ j k₀ / T i₀ j₀ k₀, fun k => T i₀ j₀ k / T i₀ j₀ k₀, ?_⟩
    intro i j k
    have corner := bright i₀ j₀ k₀
    have key : T i j k * T i₀ j₀ k₀ ^ 2 = T i j₀ k₀ * T i₀ j k₀ * T i₀ j₀ k := by
      apply mul_right_cancel₀ (bright i₀ j₀ k)
      linear_combination T i₀ j₀ k₀ ^ 2 * ij i i₀ j j₀ k +
        T i₀ j₀ k₀ * T i₀ j k * ik i i₀ j₀ k k₀ + T i j₀ k₀ * T i₀ j₀ k * jk i₀ j j₀ k k₀
    field_simp
    linear_combination key

/-- Светятся только две противоположные вершины. -/
def twoCorners : Fin 2 → Fin 2 → Fin 2 → K := fun i j k => if i = j ∧ j = k then 1 else 0

/-- 2. С тёмными вершинами рёбер мало: здесь все грани согласны, а части всё равно запутаны. -/
theorem dark_corners_hide : FacesAgree (twoCorners (K := K)) ∧ ¬ Independent (twoCorners (K := K)) := by
  constructor
  · refine ⟨?_, ?_, ?_⟩ <;> intro x₁ x₂ x₃ x₄ x₅ <;> fin_cases x₁ <;> fin_cases x₂ <;>
      fin_cases x₃ <;> fin_cases x₄ <;> fin_cases x₅ <;> simp [twoCorners]
  · rintro ⟨f, g, h, product⟩
    have h000 : f 0 * g 0 * h 0 = 1 := by simpa [twoCorners] using (product 0 0 0).symm
    have h111 : f 1 * g 1 * h 1 = 1 := by simpa [twoCorners] using (product 1 1 1).symm
    have h001 : f 0 * g 0 * h 1 = 0 := by simpa [twoCorners] using (product 0 0 1).symm
    have : (1 : K) = 0 := by
      linear_combination -h000 * (f 1 * g 1 * h 1) - h111 + f 1 * g 1 * h 0 * h001
    exact one_ne_zero this

end Hypercube
