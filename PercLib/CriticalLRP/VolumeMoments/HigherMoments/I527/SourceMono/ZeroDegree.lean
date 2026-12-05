module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I527.SourceMono.Monomial
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420.CaseOne.Sharpness

/-! # The zero-total-degree branch of the I.5.27 precursor -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.haveILetI false

@[expose] public section

open scoped ENNReal NNReal BigOperators Topology
open MeasureTheory Filter

namespace PercLib.CriticalLRP.I527

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I59
open PercLib.CriticalLRP.Orchestration

noncomputable section

/-- **Case 1, total degree zero.**  The normalized monomial moment limit is
exactly the completed higher-moment theorem I.4.20.  Its only retained
non-geometric inputs are the named subcritical finite mean and the uncut
critical-mean divergence, just as in that completed theorem. -/
theorem source_monomial_asymptotic_caseOne_of_degree_zero (M : SourceModelData)
    (h3α : 3 * M.α < (M.d : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {n : ℕ} (hn : 1 ≤ n)
    (P : Fin n → SourceMonomial M.d) (hP : totalDegree M P = 0) :
    Tendsto (fun r =>
      (∫⁻ ω, clusterWeightedSum 0
        (fun x => ∏ i, ENNReal.ofReal |(P i).eval (x i)|) ω ∂(M.cutLaw r)).toReal /
        ((VolumeMoments.M (n - 1) : ℝ) *
          ((M.case1Mom 2 r / M.case1Mom 1 r) ^ ((n : ℝ) - 1) * M.case1Mom 1 r)))
      atTop (𝓝 1) := by
  have h := (CaseOne.propositionI420_caseOne_of_sharpness M h3α hsub htop n hn).1
  apply h.congr'
  filter_upwards with r
  rw [source_monomial_lintegral_eq_cutMoment_of_degree_zero M r P hP,
    M.case1Mom_eq_toReal_cutMoment]

end

end PercLib.CriticalLRP.I527

#print axioms PercLib.CriticalLRP.I527.source_monomial_asymptotic_caseOne_of_degree_zero
