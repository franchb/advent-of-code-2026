import LavaFlows
import Shared.LinearForm

namespace Day07

open Shared

/-- A layout assigns coordinates to all names and respects every original clue. -/
def Satisfies (rules : List Rule) (layout : String → Point) : Prop :=
  ∀ r ∈ rules, layout r.name = r.clue.position layout

instance (rules : List Rule) (layout : String → Point) : Decidable (Satisfies rules layout) :=
  inferInstanceAs (Decidable (∀ r ∈ rules, _))

namespace Equations

structure Row where
  terms : LinearForm String
  rhs : Point
  deriving DecidableEq

def Row.holds (r : Row) (v : String → Point) : Prop :=
  LinearForm.eval (fun k ↦ (v k).1) r.terms = r.rhs.1 ∧
  LinearForm.eval (fun k ↦ (v k).2) r.terms = r.rhs.2

def fixed (name : String) (p : Point) : Row := ⟨[(name, 1)], p⟩

def encode (r : Rule) : Row :=
  match r.clue with
  | .fixed p => fixed r.name p
  | .offset base d => ⟨LinearForm.addTerm base (-1) [(r.name, 1)], d⟩
  | .between a b =>
    ⟨LinearForm.addTerm a (-1) (LinearForm.addTerm b (-1) [(r.name, 2)]), (0, 0)⟩

theorem fixed_holds : (fixed k p).holds v ↔ v k = p := by
  simp [Row.holds, fixed, LinearForm.eval, Prod.ext_iff] <;> grind

theorem encode_holds (h : v r.name = r.clue.position v) : (encode r).holds v := by
  obtain ⟨name, clue⟩ := r
  cases clue with
  | fixed p => exact fixed_holds.mpr h
  | offset base d =>
    simp [Clue.position, translate] at h
    simp [encode, Row.holds, LinearForm.eval_addTerm, LinearForm.eval, h] <;> grind
  | between a b =>
    simp [Clue.position, midpoint] at h
    simp [encode, Row.holds, LinearForm.eval_addTerm, LinearForm.eval, h] <;> grind

def Row.addScaled (r : Row) (c : Rat) (s : Row) : Row :=
  ⟨LinearForm.addScaled c r.terms s.terms, (r.rhs.1 + c * s.rhs.1, r.rhs.2 + c * s.rhs.2)⟩

/-- Adding a multiple of an equation that holds preserves equivalence in both directions. -/
theorem addScaled_iff {r s : Row} (hs : s.holds v) : (r.addScaled c s).holds v ↔ r.holds v := by
  obtain ⟨hx, hy⟩ := hs
  simp only [Row.addScaled, Row.holds, LinearForm.eval_addScaled, hx, hy]
  grind

/-- Eliminate the pivot's leading variable from the current row. -/
def cancel (pivot row : Row) : Row :=
  match pivot.terms with
  | [] => row
  | (name, a) :: _ =>
    match row.terms.lookup name with
    | none => row
    | some b => row.addScaled (-b / a) pivot

theorem cancel_iff (hp : pivot.holds v) : (cancel pivot row).holds v ↔ row.holds v := by
  unfold cancel
  split
  · rfl
  · split
    · rfl
    · exact addScaled_iff hp

/-- Newest pivot first in storage, oldest first when reducing a row. -/
def reduce (pivots : List Row) (r : Row) : Row := pivots.foldr cancel r

theorem reduce_iff (hp : ∀ s ∈ pivots, Row.holds s v) :
    (reduce pivots r).holds v ↔ r.holds v := by
  induction pivots with
  | nil => rfl
  | cons s ss ih =>
    exact (cancel_iff (hp s (by simp))).trans (ih (fun t ht ↦ hp t (by simp [ht])))

/-- Each nonempty remainder introduces a new pivot. Original clues are rechecked in full. -/
def echelon : List Rule → List Row
  | [] => []
  | r :: rs =>
    let pivots := echelon rs
    let row := reduce pivots (encode r)
    if row.terms.isEmpty then pivots else row :: pivots

theorem echelon_holds (h : Satisfies rs v) : ∀ s ∈ echelon rs, Row.holds s v := by
  induction rs with
  | nil => simp [echelon]
  | cons r rs ih =>
    have hp := ih (fun t ht ↦ h t (by simp [ht]))
    have hr := (reduce_iff hp).mpr (encode_holds (h r (by simp)))
    simp only [echelon]
    split
    · exact hp
    · simpa [List.forall_mem_cons] using And.intro hr hp

abbrev Values := Std.HashMap String Point

/-- Free variables are set to the origin for one candidate layout. -/
def position (t : Values) (k : String) : Point := t[k]?.getD (0, 0)

def backSubstitute (t : Values) (r : Row) : Values :=
  match r.terms with
  | [] => t
  | (k, a) :: rest =>
    let x := LinearForm.eval (fun n ↦ (position t n).1) rest
    let y := LinearForm.eval (fun n ↦ (position t n).2) rest
    t.insert k ((r.rhs.1 - x) / a, (r.rhs.2 - y) / a)

/-- Check a witness layout and test whether the target equation reduces to the identity. -/
def solve (rules : List Rule) (name : String) : Option Point :=
  let pivots := echelon rules
  let layout := position (pivots.foldl backSubstitute ∅)
  let p := layout name
  if Satisfies rules layout ∧ reduce pivots (fixed name p) = ⟨[], (0, 0)⟩ then some p else none

theorem solve_spec (h : solve rules name = some p) :
    (∃ v, Satisfies rules v ∧ v name = p) ∧ ∀ v, Satisfies rules v → v name = p := by
  unfold solve at h
  dsimp only at h
  split at h
  next checks =>
    obtain ⟨witness, residual⟩ := checks
    cases h
    refine ⟨⟨_, witness, rfl⟩, fun v hv ↦ ?_⟩
    apply fixed_holds.mp
    apply (reduce_iff (echelon_holds hv)).mp
    rw [residual]
    exact ⟨rfl, rfl⟩
  next => contradiction

end Equations

/-- Locate the barrel beneath the location named X. -/
def part2 (rules : List Rule) : Option Point := Equations.solve rules "X"

/-- The reported X occurs in a satisfying layout and agrees with every satisfying layout. -/
theorem part2_spec (h : part2 rules = some p) :
    (∃ v, Satisfies rules v ∧ v "X" = p) ∧ ∀ v, Satisfies rules v → v "X" = p :=
  Equations.solve_spec h

end Day07
