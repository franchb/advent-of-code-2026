import Shared.Enumeration

namespace Day03

abbrev Forest := Array (Array Bool)

def width (f : Forest) : Nat := (f.getD 0 #[]).size

def tree (f : Forest) (r c : Nat) : Bool := (f.getD r #[]).getD c false

/-- A square is named by its top-left row, column and positive side length. -/
def IsSquare (f : Forest) (r c d : Nat) : Prop :=
  0 < d ∧ r + d < f.size ∧ c + d < width f ∧
  tree f r c ∧ tree f r (c + d) ∧ tree f (r + d) c ∧ tree f (r + d) (c + d)

def sidesAt (f : Forest) (r c : Nat) : List Nat :=
  if tree f r c then
    let limit := min (f.size - (r + 1)) (width f - (c + 1))
    (List.range' 1 limit).filter fun d ↦
      tree f r (c + d) && tree f (r + d) c && tree f (r + d) (c + d)
  else []

theorem mem_sidesAt {f : Forest} {r c d : Nat} : d ∈ sidesAt f r c ↔ IsSquare f r c d := by
  unfold sidesAt IsSquare
  split <;> rename_i h
  · have fits : (1 ≤ d ∧ d < 1 + min (f.size - (r + 1)) (width f - (c + 1))) ↔
        (0 < d ∧ r + d < f.size ∧ c + d < width f) := by omega
    simp only [List.mem_filter, List.mem_range'_1, fits, Bool.and_eq_true, h, true_and, and_assoc]
  · simp [h]

def squares (f : Forest) : List (Nat × Nat × Nat) :=
  Shared.indexedChoices f.size fun r ↦ Shared.indexedChoices (width f) (sidesAt f r)

theorem mem_squares {f : Forest} {r c d : Nat} : (r, c, d) ∈ squares f ↔ IsSquare f r c d := by
  simp only [squares, Shared.mem_indexedChoices, mem_sidesAt]
  constructor
  · exact fun h ↦ h.2.2
  · intro h
    have hr := h.2.1
    have hc := h.2.2.1
    exact ⟨by omega, by omega, h⟩

theorem nodup_squares (f : Forest) : (squares f).Nodup := by
  apply Shared.nodup_indexedChoices
  intro r
  apply Shared.nodup_indexedChoices
  intro c
  unfold sidesAt
  split
  · exact List.Pairwise.filter _ (List.nodup_range' 1)
  · exact List.nodup_nil

def countSquares (f : Forest) : Nat := (squares f).length

/-- The computed count agrees with the length of any exact, duplicate-free census. -/
theorem countSquares_spec (f : Forest) (census : List (Nat × Nat × Nat))
    (unique : census.Nodup) (complete : ∀ r c d, (r, c, d) ∈ census ↔ IsSquare f r c d) :
    countSquares f = census.length := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (nodup_squares f) unique).mpr
  intro ⟨r, c, d⟩
  exact mem_squares.trans (complete r c d).symm

end Day03
