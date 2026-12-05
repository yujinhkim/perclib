module

public import PercLib.CriticalLRP.Tightness.I215

/-! # The corollary I.2.15 capstone at its actual upstream bound -/

@[expose] public section

namespace PercLib.CriticalLRP.Tightness

open PercLib.CriticalLRP Orchestration

set_option autoImplicit false

/-- The cutoff and uncut largest-cluster median bounds in Corollary I.2.15,
from the literal spatial two-point average assumed in Theorem I.2.13.
The predecessor bound is retained explicitly; it is not proved by this theorem. -/
theorem corollary_I_2_15_of_spatialTwoPointAverage (M : SourceModelData)
    (h : M2I215.SpatialTwoPointAverage M) :
    (∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      (M.Mr r : ℝ) ≤ C * r ^ (((M.d : ℝ) + M.α) / 2)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      (M2I215Uncut.MrCrit M r : ℝ) ≤ C * r ^ (((M.d : ℝ) + M.α) / 2) := by
  exact ⟨M2I215.Mr_le_rpow_of_spatialTwoPointAverage M h,
    M2I215Uncut.MrCrit_le_rpow_of_spatialTwoPointAverage M h⟩

end PercLib.CriticalLRP.Tightness
