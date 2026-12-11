import Shared.StepFunction
import SprawlingWarehouse

namespace Day11
open Shared

def Update.undo : Update → Int → Int
  | .add n, y => y - n
  | .reflect n, y => n - y

private theorem undo_iff (u : Update) (x y : Int) : x = u.undo y ↔ u.apply x = y := by
  cases u <;> simp [Update.undo, Update.apply] <;> omega

/-- The executed and skipped branches, each tested on its own candidate input. -/
def predecessors (i : Instruction) (y : Int) : List Int :=
  let x := i.update.undo y
  (if i.guard.Holds x then [x] else []) ++ (if i.guard.Holds y then [] else [y])

theorem mem_predecessors (i : Instruction) (x y : Int) :
    x ∈ predecessors i y ↔ step x i = y := by
  simp only [predecessors, step]
  split <;> split <;> split <;> simp_all [← undo_iff] <;> grind

private theorem predecessors_nodup (i : Instruction) (y : Int) : (predecessors i y).Nodup := by
  simp only [predecessors]
  split <;> split <;> simp_all <;> grind

/-- A finite reference enumeration of the full fibre. Only the specification uses this list. -/
def locations : List Instruction → Int → List Int
  | [], target => [target]
  | i :: rest, target => (locations rest target).flatMap (predecessors i ·)

theorem mem_locations (p : List Instruction) (x y : Int) :
    x ∈ locations p y ↔ run p x = y := by
  induction p generalizing x with
  | nil => simp [locations, run]
  | cons i rest ih =>
    simp only [locations, List.mem_flatMap, mem_predecessors, ih]
    change (∃ z, run rest z = y ∧ step x i = z) ↔ run rest (step x i) = y
    grind

theorem locations_nodup (p : List Instruction) (y : Int) : (locations p y).Nodup := by
  induction p with
  | nil => simp [locations]
  | cons i rest ih =>
    apply List.pairwise_flatMap.mpr
    refine ⟨fun z _ ↦ predecessors_nodup i z, ih.imp ?_⟩
    intro a b diff x hx z hz equal
    apply diff
    rw [← (mem_predecessors i x a).mp hx, ← (mem_predecessors i z b).mp hz, equal]

/-- Transport multiplicities along one unconditional bijection. -/
private def Update.push (u : Update) (f : StepFunction) : StepFunction :=
  match u with
  | .add n => f.translate n
  | .reflect n => f.reflect n

private theorem Update.eval_push (u : Update) (f : StepFunction) (y : Int) :
    (u.push f).eval y = f.eval (u.undo y) := by
  cases u <;> simp [Update.push, Update.undo]

def push (f : StepFunction) (i : Instruction) : StepFunction :=
  match i.guard with
  | .always => i.update.push f
  | .below t =>
    let (lo, hi) := f.splitAt t
    (i.update.push lo).add hi
  | .above t =>
    let (lo, hi) := f.splitAt (t + 1)
    (i.update.push hi).add lo

/-- The representation grows by at most two jumps per line, regardless of fibre size. -/
theorem jump_bound (p : List Instruction) (f : StepFunction) :
    (p.foldl push f).jumps.length ≤ f.jumps.length + 2 * p.length := by
  induction p generalizing f with
  | nil => simp
  | cons i rest ih =>
    have single : (push f i).jumps.length ≤ f.jumps.length + 2 := by
      obtain ⟨u, g⟩ := i
      cases g with
      | always => cases u <;> simp [push, Update.push, StepFunction.translate, StepFunction.reflect]
      | below t =>
        have h := f.splitAt_length t
        cases u <;> simp [push, Update.push, StepFunction.add, StepFunction.translate,
          StepFunction.reflect] <;> omega
      | above t =>
        have h := f.splitAt_length (t + 1)
        cases u <;> simp [push, Update.push, StepFunction.add, StepFunction.translate,
          StepFunction.reflect] <;> omega
    have tail := ih (push f i)
    simp only [List.foldl_cons, List.length_cons]
    omega

private theorem eval_push (f : StepFunction) (i : Instruction) (y : Int) :
    (push f i).eval y = ((predecessors i y).map f.eval).sum := by
  obtain ⟨u,g⟩ := i
  cases g with
  | always => simp [push, predecessors, Guard.Holds, Update.eval_push]
  | below t =>
    simp only [push, StepFunction.eval_add, Update.eval_push, predecessors, Guard.Holds]
    rw [(f.eval_splitAt t (u.undo y)).1, (f.eval_splitAt t y).2]
    by_cases hx : u.undo y < t <;> by_cases hy : y < t <;> simp [hx, hy]
  | above t =>
    simp only [push, StepFunction.eval_add, Update.eval_push, predecessors, Guard.Holds]
    rw [(f.eval_splitAt (t+1) (u.undo y)).2, (f.eval_splitAt (t+1) y).1]
    have cut (z : Int) : z < t + 1 ↔ ¬ t < z := by omega
    simp only [cut]
    by_cases hx : t < u.undo y <;> by_cases hy : t < y <;> simp [hx, hy]

private theorem sum_predecessors (f : StepFunction) (i : Instruction) (ys : List Int) :
    (ys.map (push f i).eval).sum = ((ys.flatMap (predecessors i ·)).map f.eval).sum := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [eval_push, ih]

theorem eval_program (p : List Instruction) (f : StepFunction) (y : Int) :
    (p.foldl push f).eval y = ((locations p y).map f.eval).sum := by
  induction p generalizing f with
  | nil => simp [locations]
  | cons i rest ih => exact (ih (push f i)).trans (sum_predecessors f i (locations rest y))

/-- At any cut, sum the prefix weights over the states accepted by the suffix. -/
theorem eval_append_at_cut (p q : List Instruction) (f : StepFunction) (y : Int) :
    ((p ++ q).foldl push f).eval y =
      ((locations q y).map (p.foldl push f).eval).sum := by
  rw [List.foldl_append, eval_program q]

def countLocations (p : List Instruction) (target : Int) : Nat :=
  ((p.foldl push (.const 1)).eval target).toNat

theorem countLocations_eq_length (p : List Instruction) (y : Int) :
    countLocations p y = (locations p y).length := by
  unfold countLocations
  rw [eval_program]
  generalize locations p y = xs
  suffices ((xs.map (StepFunction.const 1).eval).sum : Int) = xs.length by simp [this]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

def part2 (p : List Instruction) : Nat := countLocations p 2026

/-- The returned count is the size of a duplicate-free enumeration of all successful locations. -/
theorem part2_spec (p : List Instruction) :
    ∃ xs : List Int, xs.Nodup ∧ (∀ x, x ∈ xs ↔ Executes p x 2026) ∧ xs.length = part2 p :=
  ⟨locations p 2026, locations_nodup p 2026,
   fun x ↦ (mem_locations p x 2026).trans executes_iff.symm, (countLocations_eq_length p 2026).symm⟩

end Day11
