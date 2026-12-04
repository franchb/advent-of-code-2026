import PerilousPier
import Shared.Kleisli

namespace Day04

variable {p : Nat} (hp : 0 < p) (word : Fin p → Color)

private def advance (r : Fin p) (n : Nat) : Fin p := slot hp (r.val + n)

/-- The partial transition for one mark of the barcode, at a fixed printer word. -/
def readMark (r : Fin p) (mark : Option Color) : Option (Fin p) :=
  if mark = none ∨ mark = some (word r) then some (advance hp r 1) else none

/-- A fragment denotes a partial rotation. Its domain is precisely the set of
starting phases at which every visible mark agrees with the printer word. -/
noncomputable def fragmentMap (marks : List (Option Color)) (r : Fin p) : Option (Fin p) := by
  classical
  exact if Fits marks.toArray hp (shiftWord hp r.val word) then
    some (advance hp r marks.length)
  else none

private theorem shift_after (r : Fin p) (n : Nat) :
    shiftWord hp n (shiftWord hp r.val word) = shiftWord hp (advance hp r n).val word := by
  funext i
  simp [shiftWord, advance, slot, Nat.add_assoc]

theorem fragmentMap_append (xs ys : List (Option Color)) (r : Fin p) :
    fragmentMap hp word (xs ++ ys) r =
      (fragmentMap hp word xs r).bind (fragmentMap hp word ys) := by
  classical
  simp only [fragmentMap, ← List.append_toArray, fits_append_iff, List.size_toArray,
    shift_after, List.length_append]
  by_cases hx : Fits xs.toArray hp (shiftWord hp r.val word)
  · simp [hx, fragmentMap, advance, slot, Nat.add_assoc]
  · simp [hx]

private theorem fits_singleton (mark : Option Color) (r : Fin p) :
    Fits #[mark] hp (shiftWord hp r.val word) ↔ mark = none ∨ mark = some (word r) := by
  cases mark <;> simp [Fits, shiftWord, slot, Nat.mod_eq_of_lt r.isLt, eq_comm]

/-- The local transition fold and the global predicate define the same partial
map at every starting phase, including its exact ending phase on success. -/
theorem fragmentMap_eq_fold :
    fragmentMap hp word = fun xs r => xs.foldlM (readMark hp word) r := by
  apply Shared.Kleisli.foldlM_unique
  · intro r
    have hempty : Fits #[] hp (shiftWord hp r.val word) := fun i => i.elim0
    simp [fragmentMap, hempty, advance, slot, Nat.mod_eq_of_lt r.isLt]
  · intro mark r
    simp [fragmentMap, readMark, fits_singleton]
  · exact fragmentMap_append hp word

/-- The executable's feasibility test accepts exactly the periods for which
some word can read the entire barcode, starting at slot zero. -/
theorem accepts_iff_run (b : Barcode) :
    accepts b p ↔ ∃ w : Fin p → Color,
      (b.toList.foldlM (readMark hp w) (slot hp 0)).isSome := by
  rw [accepts_iff]
  have shift_zero (w : Fin p → Color) : shiftWord hp (slot hp 0).val w = w := by
    funext r
    simp [shiftWord, slot, Nat.mod_eq_of_lt r.isLt]
  have run (w : Fin p → Color) :
      (b.toList.foldlM (readMark hp w) (slot hp 0)).isSome ↔ Fits b hp w := by
    rw [← congrFun (congrFun (fragmentMap_eq_fold hp w) b.toList) (slot hp 0)]
    classical
    simp [fragmentMap, shift_zero]
  constructor
  · rintro ⟨_, w, hw⟩
    exact ⟨w, (run w).mpr hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨hp, w, (run w).mp hw⟩

end Day04
