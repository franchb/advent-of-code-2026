import Shared.Kleisli

namespace Day11

inductive Update where
  | add (offset : Int)
  | reflect (constant : Int)
  deriving Repr

def Update.apply : Update → Int → Int
  | .add n, x => x + n
  | .reflect n, x => n - x

inductive Guard where
  | always
  | below (threshold : Int)
  | above (threshold : Int)
  deriving Repr

def Guard.Holds : Guard → Int → Prop
  | .always, _ => True
  | .below t, x => x < t
  | .above t, x => t < x

instance (g : Guard) (x : Int) : Decidable (g.Holds x) := by
  cases g <;> unfold Guard.Holds <;> infer_instance

structure Instruction where
  update : Update
  guard : Guard := .always
  deriving Repr

def step (x : Int) (i : Instruction) : Int :=
  if i.guard.Holds x then i.update.apply x else x

def run (program : List Instruction) (initial : Int) : Int := program.foldl step initial

/-- The three operational rules for a line, evaluated on the incoming accumulator. -/
inductive Step : Instruction → Int → Int → Prop where
  | add : g.Holds x → Step ⟨.add n, g⟩ x (x + n)
  | reflect : g.Holds x → Step ⟨.reflect n, g⟩ x (n - x)
  | skip : ¬ i.guard.Holds x → Step i x x

inductive Executes : List Instruction → Int → Int → Prop where
  | nil : Executes [] x x
  | cons : Step i x y → Executes rest y z → Executes (i :: rest) x z

private theorem step_iff {i : Instruction} {x y : Int} : Step i x y ↔ step x i = y := by
  constructor
  · intro h
    cases h with
    | add h => simp [step, h, Update.apply]
    | reflect h => simp [step, h, Update.apply]
    | skip h => simp [step, h]
  · rintro rfl
    by_cases h : i.guard.Holds x
    · simp [step, h]
      obtain ⟨op, g⟩ := i
      cases op with
      | add => exact .add h
      | reflect => exact .reflect h
    · simpa [step, h] using Step.skip (i := i) h

/-- The interpreter computes exactly the result of the instruction-by-instruction rules. -/
theorem executes_iff {program : List Instruction} {x y : Int} :
    Executes program x y ↔ run program x = y := by
  induction program generalizing x with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .nil
  | cons i rest ih =>
    constructor
    · intro h
      cases h with
      | cons first later =>
        change run rest (step x i) = y
        rw [step_iff.mp first]
        exact ih.mp later
    · intro h
      exact .cons (step_iff.mpr rfl) (ih.mpr h)

theorem run_append (p q : List Instruction) (x : Int) :
    run (p ++ q) x = run q (run p x) := List.foldl_append

/-- Any compositional interpretation agreeing on single lines agrees on every program. -/
theorem run_unique (interpret : List Instruction → Int → Int)
    (empty : ∀ x, interpret [] x = x)
    (single : ∀ i x, interpret [i] x = step x i)
    (append : ∀ p q x, interpret (p ++ q) x = interpret q (interpret p x)) :
    interpret = run := by
  have eqn := Shared.Kleisli.foldlM_unique (m := Id) step interpret empty single append
  funext p x
  exact (congrFun (congrFun eqn p) x).trans List.foldl_eq_foldlM.symm

def part1 (program : List Instruction) : Int := run program 2026

theorem part1_spec {program : List Instruction} {location : Int} :
    Executes program 2026 location ↔ location = part1 program :=
  executes_iff.trans eq_comm

end Day11
