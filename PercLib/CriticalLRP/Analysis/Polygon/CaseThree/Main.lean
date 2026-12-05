module

public import PercLib.CriticalLRP.Analysis.Polygon.CaseThree.Basic
public import PercLib.CriticalLRP.Analysis.Polygon.TailLog

/-! # Logarithmic-error form of the Case-3 polygon estimate -/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I418C

open Orchestration

/-- The all-positive-radius Case-3 polygon bound, together with the exact logarithmic-error
property consumed by the source's later differential arguments.  The same constants `c,C`
occur in the bound and in the error function; no rescaling is hidden in the statement. -/
theorem exists_uniform_source_polygon_bound_of_case3HDLarge_all_radii_logError
    (M : SourceModelData) (hHD3 : M.Case3HDLarge)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      Analysis.IsLogErrorFunction
        (fun r : ℝ => (M.nablaTail (r ^ c)).toReal + r ^ (-c)) ∧
      ∀ {ell : ℕ}, 4 ≤ ell → ∀ r : ℝ, 0 < r → ∀ x : M.V,
        (⨆ x : M.V, polyK (M.cutTwoPoint r) ell 0 x) = polyK (M.cutTwoPoint r) ell 0 0 ∧
        polyK (M.cutTwoPoint r) ell 0 x
          ≤ C * ((M.nablaTail (r ^ c)).toReal + r ^ (-c)) *
            ((M.cutMassAt r 0).toReal) ^ (ell - 3) := by
  obtain ⟨c, C, hc, hC, hbound⟩ :=
    exists_uniform_source_polygon_bound_of_case3HDLarge_all_radii M hHD3 hsub htop
  refine ⟨c, C, hc, hC, ?_, hbound⟩
  exact Analysis.isLogErrorFunction_nablaTail_add_rpow_neg M
    (M.isLogErrorFunction_nablaTail_of_case3HDLarge hHD3) hc

end PercLib.CriticalLRP.I418C
