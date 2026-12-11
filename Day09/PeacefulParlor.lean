import Shared.DomainFilter

namespace Day09
open Shared.DomainFilter

inductive Dir | north | east | south | west deriving DecidableEq

def Dir.all : List Dir := [.north, .east, .south, .west]

theorem Dir.mem_all (d : Dir) : d ∈ Dir.all := by cases d <;> decide

def Dir.opposite : Dir → Dir
  | .north => .south | .east => .west | .south => .north | .west => .east

inductive Tile | block | vertical | horizontal | f | seven | l | j deriving DecidableEq, Repr

def Tile.opens : Tile → Dir → Bool
  | .vertical, .north | .vertical, .south | .horizontal, .west | .horizontal, .east
  | .f, .south | .f, .east | .seven, .south | .seven, .west
  | .l, .north | .l, .east | .j, .north | .j, .west => true
  | _, _ => false

def Tile.cost : Tile → Nat
  | .block => 0 | .vertical => 2 | .horizontal => 3 | .f => 5
  | .seven => 7 | .l => 11 | .j => 13

structure Board where
  width : Nat
  height : Nat
  cells : Vector (Option Tile) (width * height)

def Board.initial (b : Board) : Domains Tile (b.width * b.height) :=
  b.cells.map fun
    | some tile => [tile]
    | none => [.vertical, .horizontal, .f, .seven, .l, .j]

/-- Row-major adjacency. Crossing either side of a row leaves the board. -/
def neighbor (width : Nat) (i : Fin n) (d : Dir) : Option (Fin n) := do
  let p := i.val
  let j ← match d with
    | .north => if p < width then none else some (p - width)
    | .east => if p % width + 1 < width then some (p + 1) else none
    | .south => some (p + width)
    | .west => if p % width = 0 then none else some (p - 1)
  if h : j < n then some ⟨j, h⟩ else none

private def adjacent (x : Domains Tile n) : Option (Fin n) → List Tile
  | none => [.block]
  | some j => x[j]

/-- On every edge some neighbor must agree about the presence or absence of a port. -/
def supported (width : Nat) (x : Domains Tile n) (i : Fin n) (t : Tile) : Bool :=
  Dir.all.all fun d ↦
    (adjacent x (neighbor width i d)).any fun u ↦ t.opens d == u.opens d.opposite

private theorem supported_mono (width : Nat) {x y : Domains Tile n} (sub : Below x y)
    (i : Fin n) (t : Tile) (h : supported width x i t) : supported width y i t := by
  apply List.all_eq_true.mpr
  intro d hd
  obtain ⟨u, hu, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp h d hd)
  refine List.any_eq_true.mpr ⟨u, ?_, eq⟩
  cases e : neighbor width i d with
  | none => simpa [e, adjacent] using hu
  | some j => exact sub j (by simpa [e, adjacent] using hu)

def repair (b : Board) := stabilize (supported b.width) b.initial

/-- A fully populated board obeys the sketch and agrees across every shared edge. -/
def Completion (b : Board) (layout : Fin (b.width * b.height) → Tile) : Prop :=
  (∀ i, layout i ∈ b.initial[i]) ∧ ∀ i d,
    (layout i).opens d = ((neighbor b.width i d).elim Tile.block layout).opens d.opposite

private def singletons (layout : Fin n → Tile) : Domains Tile n :=
  Vector.ofFn fun i ↦ [layout i]

private theorem completion_fixed (b : Board) {layout} (h : Completion b layout) :
    sweep (supported b.width) (singletons layout) = singletons layout := by
  apply Vector.ext
  intro k hk
  let i : Fin (b.width * b.height) := ⟨k, hk⟩
  have keep : supported b.width (singletons layout) i (layout i) := by
    apply List.all_eq_true.mpr
    intro d _
    have eq := h.2 i d
    cases e : neighbor b.width i d <;> simp_all [adjacent, singletons, Option.elim]
  simpa [sweep, singletons, i] using keep

theorem repair_spec (b : Board) :
    let out := repair b
    sweep (supported b.width) out = out ∧ Below out b.initial ∧
      ∀ z, Below z b.initial → sweep (supported b.width) z = z → Below z out :=
  stabilize_spec _ (supported_mono _) _

theorem completion_survives (b : Board) {layout} (h : Completion b layout) (i) :
    layout i ∈ (repair b)[i] := by
  have sub : Below (singletons layout) b.initial := by
    intro j a ha
    have eq : a = layout j := by simpa [singletons] using ha
    exact eq ▸ h.1 j
  apply (repair_spec b).2.2 _ sub (completion_fixed b h) i
  simp [singletons]

def tileTime (width : Nat) (index : Nat) (choices : List Tile) : Nat :=
  match choices with
  | [tile] => tile.cost * (1 + index / width + 1000 * (index % width))
  | _ => 0

def printTime (width : Nat) (x : Domains Tile n) : Nat :=
  ((List.finRange n).map fun i ↦ tileTime width i.val x[i]).sum

/-- Report a local contradiction if any cell loses all its candidates. -/
def part1 (b : Board) : Option Nat :=
  let out := repair b
  if out.toArray.any List.isEmpty then none else some (printTime b.width out)

/-- Every valid completion gives the very same shape at each cell billed by the solver. -/
theorem part1_spec (b : Board) {layout} (h : Completion b layout) :
    part1 b = some (printTime b.width (repair b)) ∧
    ∀ i t, (repair b)[i] = [t] → layout i = t := by
  constructor
  · have nonempty : (repair b).toArray.any List.isEmpty = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      obtain ⟨k, hk, hempty⟩ := Array.any_eq_true.mp he
      have survives := completion_survives b h ⟨k, by simpa using hk⟩
      change layout _ ∈ (repair b).toArray[k] at survives
      rw [List.isEmpty_iff.mp hempty] at survives
      exact List.not_mem_nil survives
    simp only [part1, nonempty, Bool.false_eq_true, ite_false]
  · intro i t eq
    simpa [eq] using completion_survives b h i

end Day09
