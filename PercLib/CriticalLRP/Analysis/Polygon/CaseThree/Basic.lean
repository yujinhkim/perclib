/-
Source-faithful model instantiation of Lemma I.4.18, Case 3.
-/
module

public import PercLib.CriticalLRP.Analysis.Polygon.SmallRadius
public import PercLib.CriticalLRP.Analysis.Cutoff.I42.CaseThree.Basic

/-! # Case-3 model inputs for the polygon estimate -/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I418C

open Orchestration

/-- **Lemma I.4.18, triangle route, at an arbitrary normalized source model.**

The normalized first-moment limit is not assumed: it is the second component of
`PropositionI42Source.caseThree`, whose proof uses the actual cutoff ODE, absolute
continuity, subcritical finite mean, and uncut critical-mean divergence.  The other
inputs are the genuine finite open triangle and its vanishing model-norm tail.
The conclusion is the repaired source statement for every `ell ≥ 4` and every
positive radius.  The printed `ell = 3` display is false and is not claimed. -/
theorem exists_uniform_source_polygon_bound_of_caseThree_all_radii
    (M : SourceModelData) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤)
    (hTri : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤)
    (hTail : Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {ell : ℕ}, 4 ≤ ell → ∀ r : ℝ, 0 < r → ∀ x : M.V,
        (⨆ x : M.V, polyK (M.cutTwoPoint r) ell 0 x) = polyK (M.cutTwoPoint r) ell 0 0 ∧
        polyK (M.cutTwoPoint r) ell 0 x
          ≤ C * ((M.nablaTail (r ^ c)).toReal + r ^ (-c)) *
            ((M.cutMassAt r 0).toReal) ^ (ell - 3) := by
  have hP := (PropositionI42Source.caseThree M hsub htop hTri hTail).2
  exact exists_uniform_source_polygon_bound_of_triangle_first_moment_all_radii M hP hTri

/-- **Lemma I.4.18 from large-distance Case-3 (HD).**

`Case3HDLarge` supplies, through the genuine convolution chain, both the finite
uncut critical triangle and the vanishing triangle tail.  The criticality package
`hsub` and `htop` remains explicit; neither is inferred from (HD), zero percolation,
or a `toReal` convention. -/
theorem exists_uniform_source_polygon_bound_of_case3HDLarge_all_radii
    (M : SourceModelData) (hHD3 : M.Case3HDLarge)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {ell : ℕ}, 4 ≤ ell → ∀ r : ℝ, 0 < r → ∀ x : M.V,
        (⨆ x : M.V, polyK (M.cutTwoPoint r) ell 0 x) = polyK (M.cutTwoPoint r) ell 0 0 ∧
        polyK (M.cutTwoPoint r) ell 0 x
          ≤ C * ((M.nablaTail (r ^ c)).toReal + r ^ (-c)) *
            ((M.cutMassAt r 0).toReal) ^ (ell - 3) := by
  have hTri := M.openTriangleSelf_lt_top_of_case3HDLarge hHD3
  have hTail := (M.isLogErrorFunction_nablaTail_of_case3HDLarge hHD3).2
  exact exists_uniform_source_polygon_bound_of_caseThree_all_radii
    M hsub htop hTri hTail

end PercLib.CriticalLRP.I418C
