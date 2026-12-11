import Std

namespace Shared

/-- A summary of a set of observations: empty, a singleton, or conflicting values. -/
inductive FlatEvidence (α : Type) where
  | unknown
  | known (value : α)
  | conflict
  deriving DecidableEq, Inhabited

namespace FlatEvidence

/-- An upper bound on the values represented by a summary. -/
def Allows : FlatEvidence α → α → Prop
  | .unknown, _ => False
  | .known a, b => a = b
  | .conflict, _ => True

/-- Whether the second summary includes all the information in the first. -/
def Fits [DecidableEq α] : FlatEvidence α → FlatEvidence α → Bool
  | .unknown, _ | _, .conflict => true
  | .known a, .known b => decide (a = b)
  | _, _ => false

theorem allows_of_fits [DecidableEq α] {a b : FlatEvidence α} {x : α}
    (h : Fits a b = true) (hx : a.Allows x) : b.Allows x := by
  cases a <;> cases b <;> simp_all [Fits, Allows]

/-- Combine independent observations of the same quantity. -/
def merge [DecidableEq α] : FlatEvidence α → FlatEvidence α → FlatEvidence α
  | .unknown, b => b
  | a, .unknown => a
  | .known a, .known b => if a = b then .known a else .conflict
  | _, _ => .conflict

/-- Apply a function to a known observation, propagating missing or conflicting inputs. -/
def map (f : α → β) : FlatEvidence α → FlatEvidence β
  | .unknown => .unknown
  | .known a => .known (f a)
  | .conflict => .conflict

/-- A binary rule can fire only if both premises have observations. -/
def map₂ (f : α → β → γ) : FlatEvidence α → FlatEvidence β → FlatEvidence γ
  | .unknown, _ | _, .unknown => .unknown
  | .known a, .known b => .known (f a b)
  | _, _ => .conflict

theorem allows_map {a : FlatEvidence α} (f : α → β) (h : a.Allows x) :
    (a.map f).Allows (f x) := by
  cases a <;> simp_all [map, Allows]

theorem allows_map₂ {a : FlatEvidence α} {b : FlatEvidence β} (f : α → β → γ)
    (ha : a.Allows x) (hb : b.Allows y) : (map₂ f a b).Allows (f x y) := by
  cases a <;> cases b <;> simp_all [map₂, Allows]

theorem known_of_merge [DecidableEq α] {a b : FlatEvidence α}
    (h : merge a b = .known x) : a = .known x ∨ b = .known x := by
  cases a <;> cases b <;> simp_all [merge] <;> split at h <;> simp_all

end FlatEvidence
end Shared
