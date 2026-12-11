import Shared.Assignment

namespace Day10
open Shared.Assignment

abbrev Cell := Int × Int

structure Region where
  floor : Std.HashSet Cell
  robots : List Cell
  shelters : List Cell

def Region.neighbors (r : Region) (p : Cell) : List Cell :=
  let (y, x) := p
  [(y - 1, x), (y + 1, x), (y, x - 1), (y, x + 1)].filter r.floor.contains

/-- One labeled robot moves to a free neighboring cell. The other robots stay put. -/
inductive Step (r : Region) : List Cell → List Cell → Prop where
  | head {p q tail} : p ∈ r.floor → q ∈ r.neighbors p → q ∉ tail →
      Step r (p :: tail) (q :: tail)
  | tail {x ps qs} : Step r ps qs → x ∉ qs → Step r (x :: ps) (x :: qs)

inductive Run (r : Region) : List Cell → Nat → List Cell → Prop where
  | stop (ps) : Run r ps 0 ps
  | move {ps qs final n} : Step r ps qs → Run r qs n final → Run r ps (n+1) final

def Safe (r : Region) (ps : List Cell) : Prop := ps.Nodup ∧ ps ⊆ r.shelters

instance (r : Region) (ps : List Cell) : Decidable (Safe r ps) := by
  unfold Safe
  infer_instance

def Attainable (r : Region) (time : Nat) : Prop :=
  ∃ final, Run r r.robots time final ∧ Safe r final

def Minimum (r : Region) (time : Nat) : Prop :=
  Attainable r time ∧ ∀ k, Attainable r k → time ≤ k

abbrev Distances := Cell → Cell → Option Nat

/-- Breadth-first distances to the nearest source, leaving disconnected cells absent. -/
def distancesFrom (r : Region) (sources : List Cell) : Std.HashMap Cell Nat := Id.run do
  let mut seen := Std.HashMap.ofList (sources.map fun p ↦ (p, 0))
  let mut frontier := sources
  for depth in [:r.floor.size] do
    if frontier.isEmpty then break
    let mut next := []
    for p in frontier do
      for q in r.neighbors p do
        unless seen.contains q do
          seen := seen.insert q (depth + 1)
          next := q :: next
    frontier := next
  return seen

/-- An edge into a cell of finite cost k certifies a finite predecessor cost at most k+1. -/
private def edgeBound (before after : Option Nat) : Bool :=
  match after with
  | none => true
  | some k => before.any (· ≤ k + 1)

private def Admissible (r : Region) (d : Distances) : Prop :=
  ∀ g ∈ r.shelters, d g g = some 0 ∧
    ∀ p ∈ r.floor.toList, ∀ q ∈ r.neighbors p, edgeBound (d p g) (d q g) = true

instance (r : Region) (d : Distances) : Decidable (Admissible r d) := by
  unfold Admissible
  infer_instance

private theorem step_bound {r : Region} {d : Distances} (good : Admissible r d)
    {ps qs} (move : Step r ps qs) {gs k} (allowed : gs ⊆ r.shelters)
    (after : Feasible d qs gs k) : ∃ j, Feasible d ps gs j ∧ j ≤ k + 1 := by
  induction move generalizing gs k with
  | head hp hq _ =>
    cases after with
    | cons hb hd tail =>
      have bound := (good _ (allowed hb)).2 _ (Std.HashSet.mem_toList.mpr hp) _ hq
      rw [hd] at bound
      obtain ⟨j, finite, le⟩ := Option.any_eq_true _ _ |>.mp bound
      refine ⟨_, .cons hb finite tail, ?_⟩
      simp at le
      omega
  | tail _ _ ih =>
    cases after with
    | cons hb hd tail =>
      obtain ⟨j, matchTail, le⟩ := ih (List.Subset.trans List.erase_subset allowed) tail
      exact ⟨_, .cons hb hd matchTail, by omega⟩

private theorem zero_assignment {d : Distances} {ps gs : List Cell} (distinct : ps.Nodup)
    (inside : ps ⊆ gs) (zero : ∀ p ∈ ps, d p p = some 0) : Feasible d ps gs 0 := by
  induction ps generalizing gs with
  | nil => exact .nil _
  | cons p ps ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp distinct
    apply Feasible.cons (inside (by simp)) (zero p (by simp)) (d := 0) (k := 0)
    apply ih nodup
    · intro q hq
      have ne : q ≠ p := fun eq ↦ fresh (eq ▸ hq)
      exact (List.mem_erase_of_ne ne).mpr (inside (by simp [hq]))
    · intro q hq
      exact zero q (by simp [hq])

private theorem run_bound {r : Region} {d : Distances} (good : Admissible r d)
    {ps n final} (run : Run r ps n final) (safe : Safe r final) :
    ∃ k, Feasible d ps r.shelters k ∧ k ≤ n := by
  induction run with
  | stop =>
    exact ⟨0, zero_assignment safe.1 safe.2 (fun p hp ↦ (good p (safe.2 hp)).1), by omega⟩
  | move step _ ih =>
    obtain ⟨k, assigned, le⟩ := ih safe
    obtain ⟨j, before, bound⟩ := step_bound good step (fun _ h ↦ h) assigned
    exact ⟨j, before, by omega⟩

abbrev Edge := Cell × Cell

/-- Read a path down the distance field, one unit at a time. -/
private def pathTo (r : Region) (d : Distances) (goal : Cell) :
    Cell → Nat → Option (List Edge)
  | p, 0 => if p = goal then some [] else none
  | p, k + 1 => do
    let q ← (r.neighbors p).find? (fun q ↦ d q goal == some k)
    return (p, q) :: (← pathTo r d goal q k)

private def assignedEdges (r : Region) (d : Distances) (goals : List Cell) : Option (List Edge) :=
  return (← (r.robots.zip goals).mapM fun (p, g) ↦ do pathTo r d g p (← d p g)).flatten

/-- Execute one unit of flow using whichever robot occupies its source. -/
private def slide (r : Region) (u v : Cell) :
    (ps : List Cell) → Option {qs // Step r ps qs}
  | [] => none
  | p :: ps => do
    if p = u then
      if legal : p ∈ r.floor ∧ v ∈ r.neighbors p ∧ v ∉ ps then
        return ⟨v :: ps, .head legal.1 legal.2.1 legal.2.2⟩
    else
      let moved ← slide r u v ps
      if free : p ∉ moved.val then return ⟨p :: moved.val, .tail moved.property free⟩
    none

private def schedule (r : Region) (ps : List Cell) (edges : List Edge) :
    (k : Nat) → Option {qs // Run r ps k qs}
  | 0 => some ⟨ps, .stop _⟩
  | k + 1 => do
    let edge ← edges.find? fun (u, v) ↦ ps.contains u && !ps.contains v
    let moved ← slide r edge.1 edge.2 ps
    let rest ← schedule r moved.val (edges.erase edge) k
    return ⟨rest.val, .move moved.property rest.property⟩

/-- The same number is a lower bound on all legal runs and the length of a checked run. -/
def regionMinimum (r : Region) : Option {k // Minimum r k} := do
  let fields : Std.HashMap Cell (Std.HashMap Cell Nat) :=
    .ofList (r.shelters.map fun g ↦ (g, distancesFrom r [g]))
  let d : Distances := fun p g ↦ (fields[g]?).bind (fun field ↦ field[p]?)
  if good : Admissible r d then
    match found : best d r.robots r.shelters with
    | none => none
    | some (k, goals) =>
      let edges ← assignedEdges r d goals
      let finished ← schedule r r.robots edges k
      if safe : Safe r finished.val then
        return ⟨k, ⟨finished.val, finished.property, safe⟩, by
          rintro n ⟨final, run, done⟩
          obtain ⟨j, feasible, lower⟩ := run_bound good run done
          obtain ⟨ans, computed, cheapest⟩ := best_le d feasible
          rw [found] at computed
          cases computed
          exact Nat.le_trans cheapest lower⟩
  none

/-- Regions are independent and the puzzle requests the product of their minima. -/
inductive ProductMinimum : List Region → Nat → Prop where
  | nil : ProductMinimum [] 1
  | cons : Minimum r k → ProductMinimum rs p → ProductMinimum (r :: rs) (k * p)

private def solve : (rs : List Region) → Option {p // ProductMinimum rs p}
  | [] => some ⟨1, .nil⟩
  | r :: rs => do
    let here ← regionMinimum r
    let rest ← solve rs
    return ⟨here.val * rest.val, .cons here.property rest.property⟩

def part1 (rs : List Region) : Option Nat := (solve rs).map Subtype.val

theorem part1_spec {rs : List Region} {p : Nat} (h : part1 rs = some p) : ProductMinimum rs p := by
  obtain ⟨result, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact result.property

end Day10
