import Mathlib.Data.Matrix.Notation
import Mathlib.Logic.Equiv.Basic

/-!
# Загадка лампочек

Четыре лампочки в квадрате. Слева две кнопки строк, сверху две кнопки столбцов.
Лампочка горит, когда нажаты обе её кнопки.
-/

namespace Lamps

/-- Детское доказательство. Горит левая верхняя — нажаты верхняя строка и левый столбец.
Горит правая нижняя — нажаты нижняя строка и правый столбец. Значит, нажато всё, и горит всё. -/
theorem corners_light_everything (row column : Fin 2 → Bool)
    (first : (row 0 && column 0) = true) (last : (row 1 && column 1) = true) :
    ∀ i j, (row i && column j) = true := by
  simp only [Bool.and_eq_true] at first last
  simp [Fin.forall_fin_two, first, last]

/-- То же с настоящими числами вместо «горит / не горит»: это и есть запутанность. -/
theorem corners_light_everything_in_numbers {K : Type*} [Field K] (row column : Fin 2 → K)
    (first : row 0 * column 0 ≠ 0) (last : row 1 * column 1 ≠ 0) :
    ∀ i j, row i * column j ≠ 0 := by
  simp only [ne_eq, mul_eq_zero, not_or] at first last
  simp [Fin.forall_fin_two, first, last]

/-- Поменяем местами две правые лампочки. Теперь нужные две стоят в одной строке, и загадка решается. -/
theorem solvable_after_swap : ∃ row column : Fin 2 → Bool, ∀ i j,
    (row i && column j) = !![true, true; false, false] i j :=
  ⟨![true, false], ![true, true], by decide⟩

end Lamps
