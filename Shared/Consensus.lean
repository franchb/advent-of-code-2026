import Std

namespace Shared

/-- A nonempty list of predictions determines an answer when all predictions agree. -/
def consensus [DecidableEq α] : List α → Option α
  | [] => none
  | a :: rest => if rest.all (· == a) then some a else none

theorem consensus_eq_some_iff [DecidableEq α] {xs : List α} {v : α} :
    consensus xs = some v ↔ v ∈ xs ∧ ∀ w ∈ xs, w = v := by
  cases xs with
  | nil => simp [consensus]
  | cons a xs =>
    simp only [consensus, List.all_eq_true, beq_iff_eq]
    split <;> simp_all <;> grind

end Shared
