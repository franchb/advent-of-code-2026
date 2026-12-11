import Std

namespace Shared

/-- A finite sum of rational multiples of named scalar unknowns. -/
abbrev LinearForm (α : Type) := List (α × Rat)

namespace LinearForm

def eval (value : α → Rat) : LinearForm α → Rat
  | [] => 0
  | (k, a) :: rest => a * value k + eval value rest

/-- Add a coefficient to its variable, dropping the term if it cancels. -/
def addTerm [DecidableEq α] (k : α) (c : Rat) : LinearForm α → LinearForm α
  | [] => if c = 0 then [] else [(k, c)]
  | (j, a) :: rest =>
    if k = j then
      if c + a = 0 then rest else (j, c + a) :: rest
    else (j, a) :: addTerm k c rest

theorem eval_addTerm [DecidableEq α] (v : α → Rat) (k : α) (c : Rat) (s : LinearForm α) :
    eval v (addTerm k c s) = c * v k + eval v s := by
  induction s with
  | nil => simp [addTerm]; split <;> simp_all [eval] <;> grind
  | cons t ts ih =>
    obtain ⟨j, a⟩ := t
    simp only [addTerm]
    split
    · subst j
      split <;> simp [eval] <;> grind
    · simp [eval, ih]; grind

/-- Form the sparse sum of a row and a multiple of a second row. -/
def addScaled [DecidableEq α] (c : Rat) (dst : LinearForm α) : LinearForm α → LinearForm α
  | [] => dst
  | (k, a) :: rest => addScaled c (addTerm k (c * a) dst) rest

theorem eval_addScaled [DecidableEq α] (v : α → Rat) (c : Rat) (dst src : LinearForm α) :
    eval v (addScaled c dst src) = eval v dst + c * eval v src := by
  induction src generalizing dst with
  | nil => simp [addScaled, eval]; grind
  | cons t _ ih =>
    obtain ⟨k, a⟩ := t
    rw [addScaled, ih, eval_addTerm, eval]
    grind

end LinearForm
end Shared
