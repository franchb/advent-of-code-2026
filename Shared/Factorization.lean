import Std

namespace Shared.Factorization

abbrev Image (q : D → R) := {r : R // ∃ d, q d = r}

def toImage (q : D → R) (d : D) : Image q := ⟨q d, d, rfl⟩

/-- The surjection onto the image coequalizes the kernel pair of `q`.
A map constant on its fibers factors uniquely, for any choice of codomain. -/
theorem descend_unique (q : D → R) (f : D → C)
    (agree : ∀ x y, q x = q y → f x = f y) :
    ∃ g : Image q → C, g ∘ toImage q = f ∧
      ∀ h : Image q → C, h ∘ toImage q = f → h = g := by
  let g := fun r : Image q => f r.property.choose
  have factors : g ∘ toImage q = f := by
    funext x
    exact agree _ x (toImage q x).property.choose_spec
  refine ⟨g, factors, ?_⟩
  intro h hh
  funext r
  obtain ⟨x, hx⟩ := r.property
  have hr : toImage q x = r := Subtype.ext hx
  rw [← hr]
  exact (congrFun hh x).trans (congrFun factors x).symm

/-- A default value extends the factor from the image to the entire target. -/
theorem factor_total (q : D → R) (f : D → C) (outside : C)
    (agree : ∀ x y, q x = q y → f x = f y) :
    ∃ w : R → C, ∀ d, w (q d) = f d := by
  classical
  obtain ⟨g, hg, _⟩ := descend_unique q f agree
  refine ⟨fun r => if h : ∃ d, q d = r then g ⟨r, h⟩ else outside, fun d => ?_⟩
  have seen : ∃ x, q x = q d := ⟨d, rfl⟩
  simpa [seen, Function.comp_apply, toImage] using congrFun hg d

end Shared.Factorization
