import FoggyForest

namespace Day03

/-- Clockwise corners, starting at the leftmost of the top vertices. -/
def corners (r c u v : Nat) : List (Nat × Nat) :=
  [(r, c + u), (r + u, c + u + v), (r + u + v, c + v), (r + v, c)]

def IsOrientedSquare (f : Forest) (r c u v : Nat) : Prop :=
  0 < v ∧ r + u + v < f.size ∧ c + u + v < width f ∧
  ∀ p ∈ corners r c u v, tree f p.1 p.2

theorem zero_offset_iff {f : Forest} {r c d : Nat} :
    IsOrientedSquare f r c 0 d ↔ IsSquare f r c d := by
  simp [IsOrientedSquare, IsSquare, corners, and_comm, and_left_comm, and_assoc]

private theorem corner_bounds {r c u v x y : Nat} (hv : 0 < v)
    (h : (x, y) ∈ corners r c u v) :
    r ≤ x ∧ c ≤ y ∧ x ≤ r + u + v ∧ (x = r → c + u ≤ y) := by
  simp [corners] at h
  omega

/-- Unordered corner sets determine the box and both offsets, including for horizontal edges. -/
theorem corners_unique {r c u v r' c' u' v' : Nat} (hv : 0 < v) (hv' : 0 < v')
    (same : ∀ p, p ∈ corners r c u v ↔ p ∈ corners r' c' u' v') :
    r = r' ∧ c = c' ∧ u = u' ∧ v = v' := by
  have forward := fun {x y} (h : (x, y) ∈ corners r c u v) ↦
    corner_bounds hv' ((same _).mp h)
  have backward := fun {x y} (h : (x, y) ∈ corners r' c' u' v') ↦
    corner_bounds hv ((same _).mpr h)
  have top := forward (x := r) (y := c + u) (by simp [corners])
  have top' := backward (x := r') (y := c' + u') (by simp [corners])
  have left := forward (x := r + v) (y := c) (by simp [corners])
  have left' := backward (x := r' + v') (y := c') (by simp [corners])
  have bottom := forward (x := r + u + v) (y := c + v) (by simp [corners])
  have bottom' := backward (x := r' + u' + v') (y := c' + v') (by simp [corners])
  omega

/-- At a fixed box origin, test all offsets that fit. A missing top tree rules out every v. -/
def orientedOffsets (f : Forest) (r c : Nat) : List (Nat × Nat) :=
  let room := min (f.size - (r + 1)) (width f - (c + 1))
  Shared.indexedChoices room fun u ↦
    if tree f r (c + u) then
      (List.range' 1 (room - u)).filter fun v ↦
        tree f (r + u) (c + u + v) && tree f (r + u + v) (c + v) && tree f (r + v) c
    else []

theorem mem_orientedOffsets {f : Forest} {r c u v : Nat} :
    (u, v) ∈ orientedOffsets f r c ↔ IsOrientedSquare f r c u v := by
  simp only [orientedOffsets, Shared.mem_indexedChoices]
  split <;> rename_i h
  · let room := min (f.size - (r + 1)) (width f - (c + 1))
    have fits : (u < room ∧ 1 ≤ v ∧ v < 1 + (room - u)) ↔
        (0 < v ∧ r + u + v < f.size ∧ c + u + v < width f) := by
      dsimp [room]
      omega
    simp [IsOrientedSquare, corners, h, room] at fits ⊢
    grind
  · simp [IsOrientedSquare, corners, h]

def orientedSquares (f : Forest) : List (Nat × Nat × Nat × Nat) :=
  Shared.indexedChoices f.size fun r ↦ Shared.indexedChoices (width f) (orientedOffsets f r)

theorem mem_orientedSquares {f : Forest} {r c u v : Nat} :
    (r, c, u, v) ∈ orientedSquares f ↔ IsOrientedSquare f r c u v := by
  simp only [orientedSquares, Shared.mem_indexedChoices, mem_orientedOffsets]
  refine ⟨fun h ↦ h.2.2, fun h ↦ ?_⟩
  have hr := h.2.1
  have hc := h.2.2.1
  exact ⟨by omega, by omega, h⟩

theorem nodup_orientedSquares (f : Forest) : (orientedSquares f).Nodup := by
  apply Shared.nodup_indexedChoices
  intro r
  apply Shared.nodup_indexedChoices
  intro c
  apply Shared.nodup_indexedChoices
  intro u
  split
  · exact List.Pairwise.filter _ (List.nodup_range' 1)
  · exact List.nodup_nil

def countAllSquares (f : Forest) : Nat := (orientedSquares f).length

theorem countAllSquares_spec (f : Forest) (census : List (Nat × Nat × Nat × Nat))
    (unique : census.Nodup)
    (complete : ∀ r c u v, (r, c, u, v) ∈ census ↔ IsOrientedSquare f r c u v) :
    countAllSquares f = census.length := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (nodup_orientedSquares f) unique).mpr
  intro ⟨r, c, u, v⟩
  exact mem_orientedSquares.trans (complete r c u v).symm

end Day03
