import Std

namespace Shared

/-- Extending a prefix preserves every window contained in that prefix. -/
theorem window_of_prefix {xs ys : List α} (h : xs <+: ys) (fits : offset + width ≤ xs.length) :
    (ys.drop offset).take width = (xs.drop offset).take width := by
  obtain ⟨rest, rfl⟩ := h
  rw [List.take_drop, List.take_drop, List.take_append_of_le_length fits]

end Shared
