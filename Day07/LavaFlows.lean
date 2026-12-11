import Shared.FlatEvidence

namespace Day07

open Shared

abbrev Point := Rat × Rat

def translate (p d : Point) : Point := (p.1 + d.1, p.2 + d.2)

def midpoint (p q : Point) : Point := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)

inductive Clue where
  | fixed (p : Point)
  | offset (base : String) (delta : Point)
  | between (left right : String)

structure Rule where
  name : String
  clue : Clue

/-- A finite tree of forward applications of instructions in the document. -/
inductive Derives (rules : List Rule) : String → Point → Prop where
  | fixed : ⟨name, .fixed p⟩ ∈ rules → Derives rules name p
  | offset : ⟨name, .offset base d⟩ ∈ rules → Derives rules base p →
      Derives rules name (translate p d)
  | between : ⟨name, .between left right⟩ ∈ rules →
      Derives rules left p → Derives rules right q → Derives rules name (midpoint p q)

/-- The geometric reading of an instruction in a proposed layout of all locations. -/
def Clue.position (layout : String → Point) : Clue → Point
  | .fixed p => p
  | .offset base d => translate (layout base) d
  | .between left right => midpoint (layout left) (layout right)

/-- A finite derivation agrees with every layout satisfying the document's equations. -/
theorem Derives.in_layout (h : Derives rules name p)
    (fits : ∀ r ∈ rules, layout r.name = r.clue.position layout) : layout name = p := by
  induction h with
  | fixed hr => exact fits _ hr
  | offset hr _ ih => simpa [Clue.position, ih] using fits _ hr
  | between hr _ _ ih₁ ih₂ => simpa [Clue.position, ih₁, ih₂] using fits _ hr

abbrev Table := Std.HashMap String (FlatEvidence Point)

def lookup (t : Table) (name : String) : FlatEvidence Point := t[name]?.getD .unknown

def Clue.eval (t : Table) : Clue → FlatEvidence Point
  | .fixed p => .known p
  | .offset base d => (lookup t base).map (translate · d)
  | .between left right => FlatEvidence.map₂ midpoint (lookup t left) (lookup t right)

/-- Each singleton in the table has a finite derivation. -/
def Supported (rules : List Rule) (t : Table) : Prop :=
  ∀ name p, lookup t name = .known p → Derives rules name p

/-- Every enabled rule already fits the information at its destination. -/
def Closed (rules : List Rule) (t : Table) : Prop :=
  ∀ r ∈ rules, (r.clue.eval t).Fits (lookup t r.name) = true

instance (rules : List Rule) (t : Table) : Decidable (Closed rules t) :=
  inferInstanceAs (Decidable (∀ r ∈ rules, _))

theorem Closed.allows (closed : Closed rules t) (h : Derives rules name p) :
    (lookup t name).Allows p := by
  induction h with
  | fixed hr => exact FlatEvidence.allows_of_fits (closed _ hr) rfl
  | offset hr _ ih => exact FlatEvidence.allows_of_fits (closed _ hr) (FlatEvidence.allows_map _ ih)
  | between hr _ _ ih₁ ih₂ =>
    exact FlatEvidence.allows_of_fits (closed _ hr) (FlatEvidence.allows_map₂ _ ih₁ ih₂)

private theorem eval_supported (supp : Supported rules t) (hr : r ∈ rules)
    (h : r.clue.eval t = .known p) : Derives rules r.name p := by
  obtain ⟨name, clue⟩ := r
  cases clue with
  | fixed v =>
    simp [Clue.eval] at h
    exact h ▸ Derives.fixed hr
  | offset base d =>
    cases hb : lookup t base <;> simp_all [Clue.eval, FlatEvidence.map]
    subst p
    exact .offset hr (supp _ _ hb)
  | between left right =>
    cases hl : lookup t left <;> cases hh : lookup t right <;>
      simp_all [Clue.eval, FlatEvidence.map₂]
    subst p
    exact .between hr (supp _ _ hl) (supp _ _ hh)

/-- One forward sweep immediately makes each new observation available to later rules. -/
def record (t : Table) (r : Rule) : Table :=
  let old := lookup t r.name
  let next := r.clue.eval t
  if next.Fits old then t else t.insert r.name (old.merge next)

private theorem record_supported (supp : Supported rules t) (hr : r ∈ rules) :
    Supported rules (record t r) := by
  unfold record
  dsimp only
  split
  · exact supp
  · intro name p h
    by_cases he : r.name = name
    · subst name
      simp [lookup] at h
      rcases FlatEvidence.known_of_merge h with old | new
      · exact supp _ _ old
      · exact eval_supported supp hr new
    · exact supp _ _ (by simpa [lookup, Std.HashMap.getElem?_insert, he] using h)

private theorem sweep_supported (supp : Supported rules t) (rs : List Rule)
    (sub : rs ⊆ rules) : Supported rules (rs.foldl record t) := by
  induction rs generalizing t with
  | nil => exact supp
  | cons r rs ih =>
    exact ih (record_supported supp (sub (by simp))) (fun _ h ↦ sub (by simp [h]))

/-- Each productive sweep advances some name from unknown to known or on to conflict. -/
private def saturate (rules : List Rule) (t : Table) (supp : Supported rules t) (fuel : Nat) :
    Option { u : Table // Supported rules u ∧ Closed rules u } :=
  if h : Closed rules t then some ⟨t, supp, h⟩ else
    match fuel with
    | 0 => none
    | n + 1 => saturate rules (rules.foldl record t) (sweep_supported supp rules (fun _ h ↦ h)) n

private theorem empty_supported (rules : List Rule) : Supported rules ∅ := by
  simp [Supported, lookup]

/-- Return a coordinate only if saturation assigns the shovel a singleton. -/
def part1 (rules : List Rule) : Option Point := do
  let t ← saturate rules ∅ (empty_supported rules) (2 * rules.length)
  let .known p := lookup t.val "SHOVEL" | none
  return p

/-- The returned point has a derivation, and every finite derivation for the shovel agrees. -/
theorem part1_spec (h : part1 rules = some p) :
    Derives rules "SHOVEL" p ∧ ∀ q, Derives rules "SHOVEL" q → q = p := by
  unfold part1 at h
  cases hs : saturate rules ∅ (empty_supported rules) (2 * rules.length) with
  | none => simp [hs] at h
  | some t =>
    cases hv : lookup t.val "SHOVEL" with
    | unknown | conflict => simp [hs, hv] at h
    | known v =>
      have eq : v = p := by simpa [hs, hv] using h
      subst v
      refine ⟨t.property.1 _ _ hv, fun q dq ↦ ?_⟩
      have bound := t.property.2.allows dq
      rw [hv] at bound
      exact bound.symm

end Day07
