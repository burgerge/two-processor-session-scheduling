import MO124631
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

open MO124631
open scoped BigOperators

namespace MO124631Tests

def yesWeights : Fin (3 * 2) → ℕ := ![4, 4, 5, 4, 4, 5]
def noWeights : Fin (3 * 2) → ℕ := ![4, 4, 4, 4, 4, 6]

-- 两组三元组均为 4 + 4 + 5，可达到排程工作量下界。
example : ∃ (n : ℕ) (s : Job 2 → Slot n),
    (∀ p, atSlot (weight yesWeights 13) s p ≤ cap 2 13) ∧
      (∑ r, duration yesWeights 13 s r ≤ limit 2 13) := by
  apply (three_partition_reduction (q := 2) (B := 13) (a := yesWeights)
    (by decide) (by decide) (by decide) (by decide)).2
  exact ⟨![0, 0, 0, 1, 1, 1], by decide⟩

-- 任何三元组的和只有 12 或 14，因此无法达到排程工作量下界。
example : ¬ ∃ (n : ℕ) (s : Job 2 → Slot n),
    (∀ p, atSlot (weight noWeights 13) s p ≤ cap 2 13) ∧
      (∑ r, duration noWeights 13 s r ≤ limit 2 13) := by
  intro h
  have hgroup := (three_partition_reduction (q := 2) (B := 13) (a := noWeights)
    (by decide) (by decide) (by decide) (by decide)).1 h
  have hnone : ¬ ∃ g : Fin (3 * 2) → Fin 2, ∀ i, atSlot noWeights g i = 13 ∧
      (Finset.univ.filter (fun j => g j = i)).card = 3 := by decide
  exact hnone hgroup

#print axioms MO124631.three_partition_reduction
#print axioms MO124631.size_bounds

end MO124631Tests
