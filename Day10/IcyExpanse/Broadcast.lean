import IcyExpanse
import Shared.ShortestWord

namespace Day10.Broadcast
open Shared.ShortestWord

inductive Direction where
  | up | down | left | right
  deriving DecidableEq, Repr

def directions : List Direction := [.up, .down, .left, .right]

def Direction.next (a : Direction) (p : Cell) : Cell :=
  match a with
  | .up => (p.1 - 1, p.2)
  | .down => (p.1 + 1, p.2)
  | .left => (p.1, p.2 - 1)
  | .right => (p.1, p.2 + 1)

/-- A row of robots can advance together exactly when the first cell beyond it is free. -/
private def canEnter (r : Region) (ps : List Cell) (a : Direction) (q : Cell) : Nat → Bool
  | 0 => false
  | n + 1 => r.floor.contains q &&
      (!ps.contains q || canEnter r ps a (a.next q) n)

private def advance (r : Region) (ps : List Cell) (a : Direction) (fuel : Nat) (p : Cell) : Cell :=
  let q := a.next p
  if canEnter r ps a q fuel then q else p

/-- Every robot receives the same direction. Sheltered robots obey it too. -/
def step (r : Region) (ps : List Cell) (a : Direction) : List Cell :=
  ps.map (advance r ps a ps.length)

def machine (r : Region) : Machine (List Cell) Direction where
  step := step r
  alphabet := directions
  accept := fun ps ↦ decide (Safe r ps)

private abbrev Field := Std.HashMap Cell Nat

private def distance (field : Field) (p : Cell) : Nat := field[p]?.getD 0

private def farthest (field : Field) : List Cell → Nat
  | [] => 0
  | p :: ps => max (distance field p) (farthest field ps)

private def valid (r : Region) (field : Field) : Bool :=
  r.shelters.all (fun p ↦ distance field p == 0) &&
  field.toList.all fun (p, d) ↦ directions.all fun a ↦
    !r.floor.contains (a.next p) || d ≤ distance field (a.next p) + 1

private theorem advance_bound {r : Region} {field : Field} (hv : valid r field = true)
    {a : Direction} (ha : a ∈ directions) (ps : List Cell) (p : Cell) (n : Nat) :
    distance field p ≤ distance field (advance r ps a n p) + 1 := by
  simp only [advance]
  split
  next moved =>
    have inside : r.floor.contains (a.next p) = true := by
      cases n with
      | zero => simp [canEnter] at moved
      | succ => exact (Bool.and_eq_true_iff.mp moved).1
    cases hp : field[p]? with
    | none => simp [distance, hp]
    | some d =>
      have checked := (Bool.and_eq_true_iff.mp hv).2
      have atCell := List.all_eq_true.mp checked (p, d)
        (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hp)
      have bound := List.all_eq_true.mp atCell a ha
      rw [show distance field p = d by simp [distance, hp]]
      apply of_decide_eq_true
      simpa only [inside, Bool.not_true, Bool.false_or] using bound
  next => omega

private theorem step_bound {r : Region} {field : Field} (hv : valid r field = true)
    (ps : List Cell) {a : Direction} (ha : a ∈ directions) :
    farthest field ps ≤ farthest field (step r ps a) + 1 := by
  suffices ∀ xs, farthest field xs ≤
      farthest field (xs.map (advance r ps a ps.length)) + 1 from this ps
  intro xs
  induction xs with
  | nil => simp [farthest]
  | cons p tail ih =>
    have h := advance_bound hv ha ps p ps.length
    simp only [farthest, List.map_cons]
    omega

private theorem safe_zero {r : Region} {field : Field} (hv : valid r field = true)
    {ps : List Cell} (inside : ps ⊆ r.shelters) : farthest field ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp, rest⟩ := List.cons_subset.mp inside
    have zero := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hv).1 p hp
    simp [farthest, eq_of_beq zero, ih rest]

private theorem admissible {r : Region} {field : Field} (hv : valid r field = true) :
    Admissible (machine r) (farthest field) := by
  intro ps w ok
  induction w generalizing ps with
  | nil =>
    have done : Safe r ps := of_decide_eq_true ok.2
    simp [safe_zero hv done.2]
  | cons a w ih =>
    obtain ⟨ha, rest⟩ := List.cons_subset.mp ok.1
    have tail := ih (ps := step r ps a) ⟨rest, ok.2⟩
    have first := step_bound hv ps ha
    simp only [List.length_cons]
    omega

abbrev Minimum (r : Region) := Shared.ShortestWord.Minimum (machine r) r.robots

def regionMinimum (r : Region) : Option {k // Minimum r k} := do
  guard (r.robots.length ≤ r.shelters.length)
  let field := distancesFrom r r.shelters
  guard (r.robots.all field.contains)
  if check : valid r field = true then
    shortest (machine r) r.robots (farthest field) (admissible check)
  else none

/-- One factor per independent group, in file order. -/
inductive ProductMinimum : List Region → Nat → Prop where
  | nil : ProductMinimum [] 1
  | cons : Minimum r k → ProductMinimum rs p → ProductMinimum (r :: rs) (k * p)

private def solve : (rs : List Region) → Option {p // ProductMinimum rs p}
  | [] => some ⟨1, .nil⟩
  | r :: rs => do
    let here ← regionMinimum r
    let rest ← solve rs
    return ⟨here.val * rest.val, .cons here.property rest.property⟩

end Broadcast

def part2 (rs : List Region) : Option Nat := (Broadcast.solve rs).map Subtype.val

theorem part2_spec {rs : List Region} {p : Nat} (h : part2 rs = some p) :
    Broadcast.ProductMinimum rs p := by
  obtain ⟨result, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact result.property

end Day10
