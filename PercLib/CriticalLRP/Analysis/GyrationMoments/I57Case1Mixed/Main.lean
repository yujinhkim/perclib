module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57Case1Mixed.Basic

/-!
# Source-facing Case-1 mixed spatial remainder package
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators Topology

@[expose] public section

namespace PercLib.CriticalLRP.I57Case1Mixed

open PercLib.CriticalLRP Orchestration I59

namespace Orchestration.SourceModelData

/-- The explicit Case-1 power-law bound for the source's second mixed error. -/
theorem eventually_mixedSpatialRatio_le_caseOne (M : SourceModelData)
    (u : Fin M.d → ℝ) (h3α : 3 * M.α < (M.d : ℝ))
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    ∀ᶠ r : ℝ in atTop, mixedSpatialRatio M u r ≤
      27 * 8 * (M.α / (M.betaCrit : ℝ)) ^ 3 * r ^ (3 * M.α - M.d) := by
  obtain ⟨_, hP, _⟩ := PropositionI42Source.caseOne M h3α hsub htop
  have h1 : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≠ ⊤ :=
    Filter.Eventually.of_forall (fun r => M.cutMoment_one_ne_top_of_asymptotic hP r)
  have hb := eventually_mixedSpatialRatio_le_rpow_of_firstMomentUpper
    M u h1 (CaseOne.firstMomentUpperAt_of_hP M M.hα hP)
  filter_upwards [hb] with r hr
  calc
    mixedSpatialRatio M u r ≤
        27 * (2 * (M.α / (M.betaCrit : ℝ))) ^ 3 * r ^ (3 * M.α - M.d) := hr
    _ = 27 * 8 * (M.α / (M.betaCrit : ℝ)) ^ 3 * r ^ (3 * M.α - M.d) := by ring

/-- The ratio is literally the second `dotR` remainder in the normalized I.5.8
capstone; only the two standard spellings of the lattice pairing are unfolded. -/
theorem mixedSpatialRatio_eq_i58_dotR (M : SourceModelData) (u : Fin M.d → ℝ) (r : ℝ) :
    mixedSpatialRatio M u r =
      (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
          spatialMomentENN (fun y => I58FluxTransport.dotR u y ^ 2) (0 : M.V) ω
        ∂(M.cutLaw r)).toReal /
        (r ^ M.d * (M.cutMoment 1 r).toReal *
          max (M2.displacementMoment M 1 r u).toReal
            (r ^ 2 * (M.cutMoment 1 r).toReal)) := by
  unfold mixedSpatialRatio
  simp only [I58Covariance.SourceModelData.dotR_eq_M2_dot]

/-- The mixed Case-1 error converges to zero. -/
theorem mixedSpatialRatio_tendsto_zero_of_caseOne (M : SourceModelData)
    (u : Fin M.d → ℝ) (h3α : 3 * M.α < (M.d : ℝ))
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    Tendsto (mixedSpatialRatio M u) atTop (𝓝 0) :=
  (isLogErrorFunction_mixedSpatialRatio_of_caseOne M u h3α hsub htop).2

/-- The mixed Case-1 error is logarithmically integrable. -/
theorem logarithmicallyIntegrable_mixedSpatialRatio_of_caseOne (M : SourceModelData)
    (u : Fin M.d → ℝ) (h3α : 3 * M.α < (M.d : ℝ))
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    Analysis.LogarithmicallyIntegrable (mixedSpatialRatio M u) :=
  (isLogErrorFunction_mixedSpatialRatio_of_caseOne M u h3α hsub htop).1

end Orchestration.SourceModelData
end PercLib.CriticalLRP.I57Case1Mixed
