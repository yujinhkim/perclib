module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I53Uniform.Basic

/-! # Conditional source assembly for Proposition I.5.3

The extended marginal-Hydro proof of I.5.7 applies at `d = 3α ≥ 6`.  Its real
remaining inputs are the coordinate-basis pairwise-distinct second-window
limits.  From those inputs this file proves the exact spatial hypotheses of the
existing I.5.3 bridge and then the source radius conclusions.  No two-point HD
bound and no logarithmic-integrability assumption is added in this branch. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Real
open scoped Topology ENNReal NNReal BigOperators

namespace PercLib.CriticalLRP.I53Uniform

open PercLib.CriticalLRP Orchestration
open Analysis Analysis.Gyration Analysis.AE

namespace SourceModelData

variable (M : SourceModelData)

/-- The two exact spatial inputs of I.5.3, assembled from the basis distinct
second-window limits under `d = 3α`, `2 ≤ α`, and Hydro. -/
theorem gyration_spatial_package_of_basisDistinct
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) (hα2 : 2 ≤ M.α)
    (hDistinct : ∀ i : Fin M.d,
      I54Boundary.DistinctSecondWindowLimit M (Pi.single i (1 : ℝ))) :
    RegularlyVaryingAtTop (fun r : ℝ => (M2.gyrationMoment M r).toReal) (2 * M.α) ∧
      Tendsto (fun r : ℝ => (M2.gyrationMoment M r).toReal / r ^ (M.α + 2))
        atTop atTop := by
  classical
  let _ : Nonempty (Fin M.d) := ⟨⟨0, M.hd⟩⟩
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  have hcoordne (i : Fin M.d) : (Pi.single i (1 : ℝ) : Fin M.d → ℝ) ≠ 0 := by
    intro hzero
    have hi := congrFun hzero i
    simp at hi
  have hspatial (i : Fin M.d) :=
    spatial_package_of_exactErrorInterface M hsub htop (hcoordne i) hα2
      (I54Boundary.exists_boundary_exact_error_interface M (hcoordne i) hsub htop hd hH
        (I54Boundary.secondWindowLimit_of_distinct M (Pi.single i (1 : ℝ)) hsub htop hd hH
          (hDistinct i)))
  let f : Fin M.d → ℝ → ℝ := fun i r =>
    (M2.displacementMoment M 1 r (Pi.single i (1 : ℝ))).toReal
  have hpos (i : Fin M.d) : ∀ᶠ r : ℝ in atTop, 0 < f i r := by
    filter_upwards [(hspatial i).1.1] with r hr
    exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr)
  have hsumrv : RegularlyVaryingAtTop (fun r => ∑ i, f i r) (2 * M.α) :=
    regularlyVaryingAtTop_sum f (2 * M.α) hpos (fun i => (hspatial i).1)
  have hfin : ∀ᶠ r : ℝ in atTop, ∀ i : Fin M.d,
      M2.displacementMoment M 1 r (Pi.single i (1 : ℝ)) ≠ ⊤ := by
    apply Filter.eventually_all.mpr
    intro i
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact M.displacementMoment_one_ne_top_of_subcritical_first hβ hsub hr _
  have hsumEq : (fun r => ∑ i, f i r) =ᶠ[atTop]
      (fun r => (M2.gyrationMoment M r).toReal) := by
    filter_upwards [hfin] with r hr
    exact (M2.DirectionalCovariance.gyrationMoment_toReal_eq_sum_coordinate_displacementMoment
      M r hr).symm
  have hrv : RegularlyVaryingAtTop (fun r : ℝ => (M2.gyrationMoment M r).toReal) (2 * M.α) :=
    hsumrv.congr_of_eventuallyEq hsumEq
  let i0 : Fin M.d := ⟨0, M.hd⟩
  refine ⟨hrv, ?_⟩
  apply tendsto_atTop_mono' atTop _ (hspatial i0).2
  filter_upwards [hfin, eventually_gt_atTop (0 : ℝ)] with r hr hrpos
  have hrpow : 0 < r ^ (M.α + 2) := Real.rpow_pos_of_pos hrpos _
  rw [M2.DirectionalCovariance.gyrationMoment_toReal_eq_sum_coordinate_displacementMoment M r hr]
  apply (div_le_div_iff_of_pos_right hrpow).2
  change f i0 r ≤ ∑ i, f i r
  exact Finset.single_le_sum (s := Finset.univ) (f := fun j => f j r)
    (fun j _ => ENNReal.toReal_nonneg) (Finset.mem_univ i0)

/-- **Conditional source-faithful Proposition I.5.3.**

Under `d = 3α ≥ 6`, Hydro, subcritical sharpness and uncut critical-mean
divergence, the only remaining spatial inputs are the genuine basis
`DistinctSecondWindowLimit` estimates used by the source's extended Case-4
proof.  The conclusion is regular variation of `ξ₂` with index `α/2` and
`ξ₂(r)/r → ∞`.  No stronger I.5.2 constant or logarithmic error is claimed. -/
theorem propositionI53_of_basisDistinct
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (h6 : 6 ≤ (M.d : ℝ)) (hH : Hydro M)
    (hDistinct : ∀ i : Fin M.d,
      I54Boundary.DistinctSecondWindowLimit M (Pi.single i (1 : ℝ))) :
    RegularlyVaryingAtTop
        (fun r : ℝ => Real.sqrt (M2.xi2sq M r).toReal) (M.α / 2) ∧
      Tendsto (fun r : ℝ => Real.sqrt (M2.xi2sq M r).toReal / r) atTop atTop := by
  have hα2 : 2 ≤ M.α := by rw [hd] at h6; linarith
  obtain ⟨hF, hFtop⟩ := gyration_spatial_package_of_basisDistinct
    M hsub htop hd hH hα2 hDistinct
  exact I53.propositionI53_of_spatialMoment M hsub htop hd h6 hH hF hFtop

end SourceModelData
end PercLib.CriticalLRP.I53Uniform
