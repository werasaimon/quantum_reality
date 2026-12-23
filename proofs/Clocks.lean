import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Видна только разница частот

Фаза каждой волны крутится, как стрелка часов. Глаз видит яркость суммы, а не сами стрелки.
-/

namespace Clocks

/-- Стрелка: фаза волны с частотой `speed` в момент `t`. -/
noncomputable def hand (speed t : ℝ) : ℂ := ⟨Real.cos (speed * t), Real.sin (speed * t)⟩

/-- Определение верное: стрелка — это `e^(i·speed·t)` из учебника. -/
theorem hand_eq_exp (speed t : ℝ) : hand speed t = Complex.exp ((speed * t : ℝ) * Complex.I) := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, hand]
  · rw [Complex.exp_ofReal_mul_I_im, hand]

/-- Что видно: яркость пикселя, в котором сложились две волны. -/
noncomputable def seen (first second t : ℝ) : ℝ := Complex.normSq (hand first t + hand second t)

/-- 0. Одна стрелка крутится, а яркость её волны всегда 1: вращение не видно. -/
theorem one_hand_is_invisible (speed t : ℝ) : Complex.normSq (hand speed t) = 1 := by
  simp only [hand, Complex.normSq_mk]
  linear_combination Real.sin_sq_add_cos_sq (speed * t)

/-- 1. В яркость входит только разность частот. -/
theorem only_difference_is_seen (first second t : ℝ) :
    seen first second t = 2 + 2 * Real.cos ((first - second) * t) := by
  rw [sub_mul, Real.cos_sub]
  simp only [seen, hand, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  linear_combination Real.sin_sq_add_cos_sq (first * t) + Real.sin_sq_add_cos_sq (second * t)

/-- 2. Картинка стоит на месте ровно тогда, когда частоты одинаковы. -/
theorem still_iff_same_speed (first second : ℝ) :
    (∀ t, seen first second t = seen first second 0) ↔ first = second := by
  simp only [only_difference_is_seen]
  constructor
  · intro still
    by_contra different
    have half := still (Real.pi / (first - second))
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 different), Real.cos_pi, mul_zero, Real.cos_zero] at half
    norm_num at half
  · rintro rfl t
    simp

/-! ## Все стрелки сразу: вращение в многомерном пространстве -/

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Вращение мира за время `t`: столбцы `V` — оси энергии, `E i` — скорость стрелки на оси `i`.
Это `e^(−iHt)` для закона `H = V · diag(E) · V†`. -/
noncomputable def turn (V : Matrix n n ℂ) (E : n → ℝ) (t : ℝ) : Matrix n n ℂ :=
  V * diagonal (fun i => hand (-E i) t) * star V

theorem hand_add (speed s t : ℝ) : hand speed (s + t) = hand speed s * hand speed t := by
  apply Complex.ext <;> simp only [hand, Complex.mul_re, Complex.mul_im, mul_add, Real.cos_add,
    Real.sin_add]
  ring

theorem hand_mul_star (speed t : ℝ) : hand speed t * star (hand speed t) = 1 := by
  rw [← starRingEnd_apply, Complex.mul_conj, one_hand_is_invisible, Complex.ofReal_one]

/-- 3. Вращение унитарно: длина вектора не меняется, вероятности в сумме всегда дают 1. -/
theorem turn_is_unitary {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (E : n → ℝ) (t : ℝ) :
    turn V E t ∈ unitaryGroup n ℂ := by
  have hands : diagonal (fun i => hand (-E i) t) ∈ unitaryGroup n ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    exact congrArg diagonal (funext fun i => hand_mul_star _ _)
  exact mul_mem (mul_mem hV hands) (unitary.star_mem hV)

/-- 4. Повернуть на `s`, потом на `t` — то же, что сразу на `s + t`: вращение равномерное. -/
theorem turn_add {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (E : n → ℝ) (s t : ℝ) :
    turn V E (s + t) = turn V E s * turn V E t := by
  have hands : diagonal (fun i => hand (-E i) (s + t)) =
      diagonal (fun i => hand (-E i) s) * diagonal (fun i => hand (-E i) t) := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => hand_add _ _ _)
  simp only [turn, hands, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star V) V, mem_unitaryGroup_iff'.1 hV, Matrix.one_mul]

/-- 5. На каждой оси энергии вся большая матрица — просто одна стрелка со скоростью `E i`. -/
theorem every_axis_is_a_clock {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (E : n → ℝ)
    (t : ℝ) (i : n) : turn V E t *ᵥ (fun j => V j i) = hand (-E i) t • fun j => V j i := by
  have whole : turn V E t * V = V * diagonal (fun i => hand (-E i) t) := by
    rw [turn, Matrix.mul_assoc, mem_unitaryGroup_iff'.1 hV, Matrix.mul_one]
  ext j
  have cell := congrFun (congrFun whole j) i
  rw [mul_diagonal, mul_comm] at cell
  exact cell

/-- 6. Прибавить всем стрелкам одну скорость `c` — значит покрутить весь мир одной общей стрелкой. -/
theorem same_extra_speed (V : Matrix n n ℂ) (E : n → ℝ) (c t : ℝ) :
    turn V (fun i => E i + c) t = hand (-c) t • turn V E t := by
  have hands : diagonal (fun i => hand (-(E i + c)) t) =
      hand (-c) t • diagonal (fun i => hand (-E i) t) := by
    rw [← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    apply Complex.ext <;> simp only [hand, Pi.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.mul_im, neg_add, add_mul, Real.cos_add, Real.sin_add] <;> ring
  simp only [turn, hands, Matrix.mul_smul, Matrix.smul_mul]

/-- 7. Что остаётся, когда никто не подписал оси. Если у двух миров `c` и `d` на каждой оси энергии
одинаковая длина стрелки, их связывает вращение, которого закон не замечает при любых скоростях `E`.
Значит, миры отличаются только набором пар «скорость, длина стрелки». -/
theorem only_speeds_and_lengths (c d : n → ℂ)
    (same : ∀ i, Complex.normSq (c i) = Complex.normSq (d i)) :
    ∃ W ∈ unitaryGroup n ℂ, W *ᵥ c = d ∧ ∀ (E : n → ℝ) (t : ℝ), W * turn 1 E t = turn 1 E t * W := by
  let phase : n → ℂ := fun i => if c i = 0 then 1 else d i / c i
  refine ⟨diagonal phase, ?_, ?_, fun E t => ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    refine congrArg diagonal (funext fun i => ?_)
    show phase i * star (phase i) = 1
    rw [← starRingEnd_apply, Complex.mul_conj]
    by_cases zero : c i = 0
    · simp [phase, zero]
    · have : Complex.normSq (c i) ≠ 0 := by simpa using zero
      simp only [phase, zero, if_false, map_div₀, ← same i, div_self this, Complex.ofReal_one]
  · ext i
    rw [mulVec_diagonal]
    by_cases zero : c i = 0
    · have : d i = 0 := Complex.normSq_eq_zero.1 (by rw [← same i, zero, map_zero])
      simp [zero, this]
    · simp [phase, zero]
  · simp only [turn, star_one, Matrix.one_mul, Matrix.mul_one, diagonal_mul_diagonal, mul_comm]

end Clocks
