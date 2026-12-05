/- Final arbitrary-source model statement of Hutchcroft Lemma I.4.10. -/
module

public import PercLib.CriticalLRP.Analysis.Cutoff.AllSubcritical.Basic
public import PercLib.CriticalLRP.VolumeMoments.I410.Capstone
public import PercLib.CriticalLRP.VolumeMoments.I410.ZeroBeta

/-!
# Hutchcroft Lemma I.4.10: supporting analysis in Final.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology Asymptotics

namespace PercLib.CriticalLRP.LemmaI410

open Orchestration

/-- **Lemma I.4.10 at the actual arbitrary normalized source model.**  If
`d = 3α` and the hydrodynamic condition holds, then the critical covariance
error `𝓔₁` tends to zero.  The only phase-transition input retained by the
positive-intensity branch is the named `SubcriticalFiniteMean`; no first-moment
asymptotic, critical-mean divergence, compact-AC, or ODE premise is supplied. -/
theorem tendsto_cutE1_of_hydro (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    Tendsto (PivotFlux.cutE1 M) atTop (𝓝 0) := by
  by_cases hβ : 0 < M.betaCrit
  · apply LemmaI410Assembly.tendsto_cutE1_of_add_delta_source_of_ac_ae
      M hβ hsub hd hH
    · intro β r R hβlo hβhi hr hR
      have hβle : β.toNNReal ≤ M.betaCrit := Real.toNNReal_le_iff_le_coe.2 hβhi
      have h2 : ∀ s : ℝ, 0 < s → M.cutMomentAt β.toNNReal 2 s ≠ ⊤ := by
        intro s hs
        exact M.cutMomentAt_ne_top_of_le_betaCrit_of_subcritical hβ hsub hβle 2 hs
      exact (I49AllSubcritical.ac_ae_cutMassRealAt_ode_of_moments M β.toNNReal
        (r₀ := r) (by linarith) h2).1 R hR
    · intro β r hβlo hβhi hr
      have hβle : β.toNNReal ≤ M.betaCrit := Real.toNNReal_le_iff_le_coe.2 hβhi
      have h2 : ∀ s : ℝ, 0 < s → M.cutMomentAt β.toNNReal 2 s ≠ ⊤ := by
        intro s hs
        exact M.cutMomentAt_ne_top_of_le_betaCrit_of_subcritical hβ hsub hβle 2 hs
      have hODE := (I49AllSubcritical.ac_ae_cutMassRealAt_ode_of_moments M β.toNNReal
        (r₀ := r) hr h2).2
      simpa only [Real.coe_toNNReal _ (by linarith : 0 ≤ β)] using hODE
  · have hzero : M.betaCrit = 0 := le_antisymm (le_of_not_gt hβ) bot_le
    exact LemmaI410Model.tendsto_cutE1_of_betaCrit_eq_zero M hzero

end PercLib.CriticalLRP.LemmaI410
