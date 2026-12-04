import Std

namespace Shared.Kleisli

/-- The free-monoid extension into the Kleisli endomorphisms of a state type.
The standard library's `List.foldlM_append` gives the composition law for the
fold. Conversely any interpretation with the three laws below equals that fold. -/
theorem foldlM_unique [Monad m] [LawfulMonad m] (step : σ → α → m σ)
    (interpret : List α → σ → m σ)
    (empty : ∀ s, interpret [] s = pure s)
    (single : ∀ a s, interpret [a] s = step s a)
    (append : ∀ xs ys s, interpret (xs ++ ys) s = interpret xs s >>= interpret ys) :
    interpret = fun xs s => xs.foldlM step s := by
  funext xs
  induction xs with
  | nil => funext s; exact empty s
  | cons a xs ih =>
    funext s
    rw [show a :: xs = [a] ++ xs from rfl, append, single, ih, List.foldlM_append]
    simp

end Shared.Kleisli
