import Shared.Consensus

namespace Day06

abbrev Graph := Std.HashMap Nat (List Nat)
abbrev Point := Int × Int

/-- Recover a cell from its distances to (0,0) and (w,0). -/
def recover (w a b : Int) : Point :=
  ((a - b + w) / 2, (a + b - w) / 2)

theorem recover_corner_distances (w x y : Int) :
    recover w (x + y) (w - x + y) = (x, y) := by
  unfold recover
  congr 1 <;> omega

private def distances (g : Graph) (start : Nat) : Std.HashMap Nat Nat := Id.run do
  let mut seen := (∅ : Std.HashMap Nat Nat).insert start 0
  let mut frontier := [start]
  for depth in [:g.size] do
    if frontier.isEmpty then break
    let mut next := []
    for id in frontier do
      for neighbor in g.getD id [] do
        unless seen.contains neighbor do
          seen := seen.insert neighbor (depth + 1)
          next := neighbor :: next
    frontier := next
  return seen

structure Chart where
  side : Nat
  positions : Std.HashMap Nat Point
  labels : Std.HashMap Point Nat

private def onBoard (side : Nat) (p : Point) : Bool :=
  0 ≤ p.1 && p.1 < (side : Int) && 0 ≤ p.2 && p.2 < (side : Int)

private def neighbors (c : Chart) (p : Point) : List Nat :=
  let (x, y) := p
  let steps : List Point := [(x - 1, y), (x + 1, y), (x, y - 1), (x, y + 1)]
  (steps.filter (onBoard c.side)).filterMap (fun q ↦ c.labels[q]?)

/-- Every light and cell round-trips, and each neighbor list is exactly its grid neighborhood. -/
def Chart.Valid (c : Chart) (g : Graph) : Prop :=
  (∀ id ∈ g.keys, (c.positions[id]?).any fun p ↦
    onBoard c.side p && c.labels[p]? == some id && (g.getD id []).isPerm (neighbors c p)) ∧
  (∀ id ∈ c.positions.keys, id ∈ g) ∧
  (∀ x ∈ List.range c.side, ∀ y ∈ List.range c.side,
    (c.labels[((x : Int), (y : Int))]?).any fun id ↦
      g.contains id && c.positions[id]? == some ((x : Int), (y : Int)))

instance (c : Chart) (g : Graph) : Decidable (c.Valid g) := by
  unfold Chart.Valid
  infer_instance

theorem Chart.Valid.label_of_position {c : Chart} {g : Graph} (valid : c.Valid g)
    {id : Nat} {p : Point} (hp : c.positions[id]? = some p) : c.labels[p]? = some id := by
  have hid : id ∈ c.positions.keys := by
    simpa using (Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hp]) : id ∈ c.positions)
  have roundTrip := valid.1 id (by simpa using valid.2.1 id hid)
  simp [hp, Bool.and_assoc] at roundTrip
  exact roundTrip.2.1

private def candidate (g : Graph) : Option Chart := do
  let side := g.size.sqrt
  guard (side > 0 && side * side == g.size)
  let corners := g.keys.filter fun id ↦ (g.getD id []).length == 2
  let first ← if side == 1 then g.keys.head? else corners.head?
  let a := distances g first
  let w := side - 1
  let second ← if side == 1 then some first else corners.find? fun id ↦ a[id]? == some w
  let b := distances g second
  let mut positions := ∅
  let mut labels := ∅
  for id in g.keys do
    let da ← a[id]?
    let db ← b[id]?
    let p := recover w da db
    positions := positions.insert id p
    labels := labels.insert p id
  return ⟨side, positions, labels⟩

/-- A successful reconstruction carries a proof about the actual input graph. -/
def reconstruct (g : Graph) : Option {c : Chart // c.Valid g} := do
  let c ← candidate g
  if h : c.Valid g then some ⟨c, h⟩ else none

def Chart.middle (c : Chart) : Point := (↑(c.side / 2), ↑(c.side / 2))

def part1 (g : Graph) : Option Nat := do
  let ⟨c, _⟩ ← reconstruct g
  if c.side % 2 = 1 then c.labels[c.middle]? else none

theorem part1_spec {g : Graph} {id : Nat} (h : part1 g = some id) :
    ∃ c : Chart, c.Valid g ∧ c.side % 2 = 1 ∧ id ∈ g ∧ c.positions[id]? = some c.middle ∧
      ∀ other, c.positions[other]? = some c.middle → other = id := by
  cases hc : reconstruct g with
  | none => simp [part1, hc] at h
  | some c =>
    by_cases odd : c.val.side % 2 = 1
    · have hm : c.val.labels[c.val.middle]? = some id := by simpa [part1, hc, odd] using h
      have half : c.val.side / 2 ∈ List.range c.val.side := List.mem_range.mpr (by omega)
      have cover := c.property.2.2 _ half _ half
      change (c.val.labels[c.val.middle]?).any _ = true at cover
      rw [hm] at cover
      have ⟨present, atMiddle⟩ : id ∈ g ∧ c.val.positions[id]? = some c.val.middle := by
        simpa [Chart.middle] using cover
      refine ⟨c.val, c.property, odd, present, atMiddle, ?_⟩
      intro other ho
      exact Option.some.inj ((c.property.label_of_position ho).symm.trans hm)
    · simp [part1, hc, odd] at h

/-- The linear part of a square symmetry permutes the axes and chooses their signs. -/
structure Frame where
  swap : Bool
  negateX : Bool
  negateY : Bool

def Frame.place (f : Frame) (origin anchor p : Point) : Point :=
  let d := (p.1 - origin.1, p.2 - origin.2)
  let (x, y) := if f.swap then (d.2, d.1) else d
  (anchor.1 + (if f.negateX then -x else x), anchor.2 + (if f.negateY then -y else y))

@[simp] theorem Frame.place_origin (f : Frame) (origin anchor : Point) :
    f.place origin anchor origin = anchor := by
  obtain ⟨s, x, y⟩ := f
  cases s <;> simp [Frame.place]

private def frames : List Frame :=
  [false, true].flatMap fun s ↦ [false, true].flatMap fun x ↦
    [false, true].map fun y ↦ ⟨s, x, y⟩

private theorem mem_frames (f : Frame) : f ∈ frames := by
  obtain ⟨s, x, y⟩ := f
  cases s <;> cases x <;> cases y <;> simp [frames]

structure Survey where
  first : Point
  second : Point
  third : Point
  target : Nat

def personal : Survey := ⟨(47, 30), (29, 59), (56, 35), 2026⟩
def exampleSurvey : Survey := ⟨(11, 20), (10, 22), (12, 20), 7⟩

/-- Positions consistent with the three fixed lights in this chart. -/
def Possible (c : Chart) (s : Survey) (p : Point) : Prop :=
  ∃ a b d t, c.positions[1]? = some a ∧ c.positions[2]? = some b ∧
    c.positions[3]? = some d ∧ c.positions[s.target]? = some t ∧
    ∃ f : Frame, f.place a s.first b = s.second ∧ f.place a s.first d = s.third ∧
      f.place a s.first t = p

private def predictions (c : Chart) (s : Survey) : List Point :=
  match c.positions[1]?, c.positions[2]?, c.positions[3]?, c.positions[s.target]? with
  | some a, some b, some d, some t =>
    (frames.filter fun f ↦ f.place a s.first b == s.second && f.place a s.first d == s.third).map
      fun f ↦ f.place a s.first t
  | _, _, _, _ => []

private theorem mem_predictions (c : Chart) (s : Survey) (p : Point) :
    p ∈ predictions c s ↔ Possible c s p := by
  cases ha : c.positions[1]? <;> cases hb : c.positions[2]? <;>
    cases hd : c.positions[3]? <;> cases ht : c.positions[s.target]? <;>
    simp [predictions, Possible, ha, hb, hd, ht, mem_frames, and_assoc]

def part2 (g : Graph) (s : Survey := personal) : Option Point := do
  let c ← reconstruct g
  Shared.consensus (predictions c.val s)

theorem part2_spec {g : Graph} {s : Survey} {p : Point} :
    part2 g s = some p ↔
      ∃ c, reconstruct g = some c ∧ Possible c.val s p ∧ ∀ q, Possible c.val s q → q = p := by
  cases hc : reconstruct g with
  | none => simp [part2, hc]
  | some c => simp [part2, hc, Shared.consensus_eq_some_iff, mem_predictions]

end Day06
