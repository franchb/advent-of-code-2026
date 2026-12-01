import Init.Data.List.Perm

namespace Shared

/-- The histogram of an inventory, viewed as a function on all possible IDs. -/
def histogram {α : Type} [DecidableEq α] (xs : List α) (i : α) : Nat :=
  xs.count i

@[simp] theorem histogram_nil [DecidableEq α] (i : α) : histogram [] i = 0 := rfl

@[simp] theorem histogram_singleton [DecidableEq α] (x i : α) :
    histogram [x] i = if x = i then 1 else 0 := by
  simp [histogram, List.count_cons]

theorem histogram_append [DecidableEq α] (xs ys : List α) (i : α) :
    histogram (xs ++ ys) i = histogram xs i + histogram ys i :=
  List.count_append

/-- An additive count is uniquely determined by its values on single containers. -/
theorem histogram_unique [DecidableEq α] (F : List α → α → Nat)
    (empty : ∀ i, F [] i = 0)
    (single : ∀ x i, F [x] i = if x = i then 1 else 0)
    (append : ∀ xs ys i, F (xs ++ ys) i = F xs i + F ys i) :
    F = histogram := by
  funext xs i
  induction xs with
  | nil => exact empty i
  | cons x xs ih =>
    rw [show x :: xs = [x] ++ xs from rfl, append, single, ih, histogram_append]
    simp

/-- Counting forgets exactly the order of the containers. -/
theorem histogram_eq_iff_perm [DecidableEq α] (xs ys : List α) :
    histogram xs = histogram ys ↔ xs.Perm ys := by
  rw [funext_iff, List.perm_iff_count]
  rfl

end Shared
