import Std

/-! Shortest accepted words in a deterministic transition system, with checked A* certificates. -/
namespace Shared.ShortestWord

structure Machine (σ α : Type) where
  step : σ → α → σ
  alphabet : List α
  accept : σ → Bool

variable {σ α : Type} (m : Machine σ α)

def Accepts (s : σ) (word : List α) : Prop :=
  word ⊆ m.alphabet ∧ m.accept (word.foldl m.step s) = true

def Minimum (s : σ) (k : Nat) : Prop :=
  (∃ w, Accepts m s w ∧ w.length = k) ∧ ∀ w, Accepts m s w → k ≤ w.length

def Admissible (estimate : σ → Nat) : Prop :=
  ∀ s w, Accepts m s w → estimate s ≤ w.length

variable [BEq σ] [Hashable σ]

private abbrev Labels (σ : Type) [BEq σ] [Hashable σ] := Std.HashMap σ Nat

/-- At a prefix of length g, the heuristic suffices or a stored label covers that prefix. -/
private def covered (h : σ → Nat) (labels : Labels σ) (k g : Nat) (s : σ) : Bool :=
  k ≤ g + h s || labels[s]?.any (· ≤ g)

private def closed (h : σ → Nat) (labels : Labels σ) (k : Nat) : Bool :=
  labels.toList.all fun (s, g) ↦
    k ≤ g + h s || (!m.accept s && m.alphabet.all fun a ↦ covered h labels k (g + 1) (m.step s a))

private theorem covered_cases [LawfulBEq σ] {h : σ → Nat} {labels : Labels σ} {k g : Nat} {s : σ}
    (hc : closed m h labels k = true) (cover : covered h labels k g s = true) :
    k ≤ g + h s ∨ (m.accept s = false ∧ ∃ j ≤ g,
      ∀ a ∈ m.alphabet, covered h labels k (j + 1) (m.step s a) = true) := by
  simp only [covered, Bool.or_eq_true, decide_eq_true_eq, Option.any_eq_true] at cover
  obtain enough | ⟨j, lookup, cheaper⟩ := cover
  · exact .inl enough
  · have entry := List.all_eq_true.mp hc (s, j)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr lookup)
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true'] at entry
    obtain enough | ⟨unsafeState, successors⟩ := entry
    · exact .inl (by omega)
    · exact .inr ⟨unsafeState, j, cheaper, List.all_eq_true.mp successors⟩

private theorem covered_bound [LawfulBEq σ] {h : σ → Nat} (admissible : Admissible m h)
    {labels : Labels σ} {k : Nat} (hc : closed m h labels k = true)
    {w : List α} {s : σ} {g : Nat} (cover : covered h labels k g s = true)
    (ok : Accepts m s w) : k ≤ g + w.length := by
  induction w generalizing s g with
  | nil =>
    obtain enough | ⟨blocked, _⟩ := covered_cases m hc cover
    · exact Nat.le_trans enough (Nat.add_le_add_left (admissible s [] ok) g)
    · have accepted : m.accept s = true := ok.2
      simp [accepted] at blocked
  | cons a w ih =>
    obtain enough | ⟨_, j, cheaper, successors⟩ := covered_cases m hc cover
    · exact Nat.le_trans enough (Nat.add_le_add_left (admissible s (a :: w) ok) g)
    · obtain ⟨ha, tail⟩ := List.cons_subset.mp ok.1
      have next := ih (successors a ha) ⟨tail, ok.2⟩
      simp only [List.length_cons]
      omega

private structure Entry (σ α : Type) where
  state : σ
  depth : Nat
  reversed : List α

private abbrev Queue (σ α : Type) := Std.TreeMap Nat (List (Entry σ α))

private def enqueue (q : Queue σ α) (f : Nat) (e : Entry σ α) : Queue σ α :=
  q.alter f fun bucket ↦ some (e :: bucket.getD [])

/-- Each entry retains its word in reverse order, sharing its tail with its parent. -/
private partial def search (h : σ → Nat) (q : Queue σ α) (labels : Labels σ) :
    Option (List α × Labels σ) := do
  let (f, bucket) ← q.minEntry?
  let e :: rest := bucket | none
  let q := if rest.isEmpty then q.erase f else q.insert f rest
  if labels[e.state]? != some e.depth then return ← search h q labels
  if m.accept e.state then return (e.reversed.reverse, labels)
  let depth := e.depth + 1
  let mut queue := q
  let mut best := labels
  for a in m.alphabet do
    let s := m.step e.state a
    unless best[s]?.any (· ≤ depth) do
      best := best.insert s depth
      queue := enqueue queue (depth + h s) ⟨s, depth, a :: e.reversed⟩
  search h queue best

/-- Replay a witness and certify its lower bound against all accepted words. -/
def shortest [LawfulBEq σ] [DecidableEq α] (start : σ) (h : σ → Nat)
    (admissible : Admissible m h) : Option {k // Minimum m start k} := do
  let initial := enqueue ∅ (h start) ⟨start, 0, []⟩
  let (w, labels) ← search m h initial ((∅ : Labels σ).insert start 0)
  if word : w ⊆ m.alphabet ∧ m.accept (w.foldl m.step start) = true then
    if cert : covered h labels w.length 0 start = true ∧ closed m h labels w.length = true then
      return ⟨w.length, ⟨w, word, rfl⟩, fun _ ok ↦ by
        simpa using covered_bound m admissible cert.2 cert.1 ok⟩
  none

end Shared.ShortestWord
