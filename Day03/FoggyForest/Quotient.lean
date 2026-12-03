import FoggyForest.Rotation

namespace Day03

/-- An ordering of the four vertices of an occupied square. Geometric validity is a proof,
so the data do not privilege a particular address or a traversal of the boundary. -/
structure Presentation (f : Forest) where
  vertices : List (Nat × Nat)
  valid : ∃ r c u v, IsOrientedSquare f r c u v ∧ vertices.Perm (corners r c u v)

theorem Presentation.nodup {f : Forest} (p : Presentation f) : p.vertices.Nodup := by
  obtain ⟨r, c, u, v, legal, perm⟩ := p.valid
  apply perm.symm.nodup
  have hv := legal.1
  simp [corners, List.nodup_cons] <;> omega

def reordering (f : Forest) : Setoid (Presentation f) where
  r p q := p.vertices.Perm q.vertices
  iseqv := ⟨fun p ↦ .refl p.vertices, fun h ↦ h.symm, fun h k ↦ h.trans k⟩

abbrev SquareClass (f : Forest) := Quotient (reordering f)

def forgetOrder {f : Forest} (p : Presentation f) : SquareClass f :=
  Quotient.mk (reordering f) p

/-- The quotient map coequalizes the two projections from pairs of reorderings. -/
theorem forgetOrder_eq_iff {f : Forest} (p q : Presentation f) :
    forgetOrder p = forgetOrder q ↔ p.vertices.Perm q.vertices :=
  ⟨Quotient.exact, Quotient.sound (s := reordering f)⟩

/-- Every observable invariant under reordering descends uniquely to unlabelled squares. -/
theorem square_descent {f : Forest} {X : Type u} (g : Presentation f → X)
    (invariant : ∀ p q, p.vertices.Perm q.vertices → g p = g q) :
    ∃ h : SquareClass f → X, h ∘ forgetOrder = g ∧
      ∀ k : SquareClass f → X, k ∘ forgetOrder = g → k = h := by
  refine ⟨Quotient.lift g (fun {p q} ↦ invariant p q), rfl, ?_⟩
  intro k hk
  funext square
  induction square using Quotient.ind with
  | _ p => exact congrFun hk p

/-- Whether a fixed tree is a corner is independent of all four vertex labels. -/
def hasCorner {f : Forest} (t : Nat × Nat) : SquareClass f → Prop :=
  Quotient.lift (fun p : Presentation f ↦ t ∈ p.vertices)
    (fun {_ _} perm ↦ propext (List.Perm.mem_iff perm))

@[simp] theorem hasCorner_forgetOrder {f : Forest} (t : Nat × Nat) (p : Presentation f) :
    hasCorner t (forgetOrder p) ↔ t ∈ p.vertices := Iff.rfl

private def verticesOf (a : Nat × Nat × Nat × Nat) : List (Nat × Nat) :=
  corners a.1 a.2.1 a.2.2.1 a.2.2.2

private def listedPresentation (f : Forest) (i : Fin (countAllSquares f)) : Presentation f where
  vertices := verticesOf ((orientedSquares f).get i)
  valid := by
    have mem := List.get_mem (orientedSquares f) i
    generalize (orientedSquares f).get i = a at mem ⊢
    obtain ⟨r, c, u, v⟩ := a
    exact ⟨r, c, u, v, mem_orientedSquares.mp mem, .refl _⟩

/-- Interpret an index of the list counted by the executable as an unlabelled square. -/
def classAt (f : Forest) (i : Fin (countAllSquares f)) : SquareClass f :=
  forgetOrder (listedPresentation f i)

private theorem address_eq_of_perm {f : Forest} {a b : Nat × Nat × Nat × Nat}
    (ha : a ∈ orientedSquares f) (hb : b ∈ orientedSquares f)
    (perm : (verticesOf a).Perm (verticesOf b)) : a = b := by
  obtain ⟨r, c, u, v⟩ := a
  obtain ⟨r', c', u', v'⟩ := b
  obtain ⟨rfl, rfl, rfl, rfl⟩ := corners_unique
    (mem_orientedSquares.mp ha).1 (mem_orientedSquares.mp hb).1 (fun _ ↦ perm.mem_iff)
  rfl

/-- Each quotient class occurs at exactly one index below the executable's answer. -/
theorem unique_index (f : Forest) (square : SquareClass f) :
    ∃ i : Fin (countAllSquares f), classAt f i = square ∧
      ∀ j, classAt f j = square → j = i := by
  induction square using Quotient.ind with
  | _ p =>
    obtain ⟨r, c, u, v, legal, perm⟩ := p.valid
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (mem_orientedSquares.mpr legal)
    have found : classAt f i = forgetOrder p := by
      apply Quotient.sound
      change ((verticesOf ((orientedSquares f).get i)).Perm p.vertices)
      rw [hi]
      exact perm.symm
    refine ⟨i, found, ?_⟩
    intro j hj
    have same := (forgetOrder_eq_iff _ _).mp (hj.trans found.symm)
    have eq := address_eq_of_perm (List.get_mem _ j) (List.get_mem _ i) same
    exact Fin.ext ((nodup_orientedSquares f).getElem_inj.mp eq)

end Day03
