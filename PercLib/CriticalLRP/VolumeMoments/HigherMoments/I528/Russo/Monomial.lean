module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.Russo.Finite

/-! # Finite Russo derivative with the complete monomial splitting RHS -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.hashCommand false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

@[expose] public section

open scoped BigOperators
open Finset

namespace PercLib.CriticalLRP.I528.FiniteVolume

open PercLib.CriticalLRP
open PercLib.CriticalLRP.FiniteVolume
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.I528

attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {n : ℕ}

/-- The finite one-edge monomial increment with every splitting and exact
multiplicity, in both edge orientations. -/
theorem clusterWeightMoment_flip_sub_eq_restoredIncrement
    {d : ℕ} [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ)
    (hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b)
    (s t : E → V) (P : Fin n → SourceMonomial d) (e : E) (ω : Finset E) (o : V) :
    clusterWeightMoment s t (fun i => orderedEval ell (P i)) o (insert e ω) -
        clusterWeightMoment s t (fun i => orderedEval ell (P i)) o ω =
      if Conn s t ω (s e) (t e) then 0
      else if Conn s t ω o (s e) then
        restoredIncrement ell (FiniteVolume.cluster s t ω (s e))
          (FiniteVolume.cluster s t ω (t e)) P (s e) (t e)
      else if Conn s t ω o (t e) then
        restoredIncrement ell (FiniteVolume.cluster s t ω (t e))
          (FiniteVolume.cluster s t ω (s e)) P (t e) (s e)
      else 0 := by
  classical
  by_cases hxy : Conn s t ω (s e) (t e)
  · have h := clusterWeightMoment_flip_sub_eq_partition s t
      (fun i => orderedEval ell (P i)) e ω o
    rw [ite_eq_left hxy] at h ⊢
    exact h
  · rw [ite_eq_right hxy]
    by_cases ho : Conn s t ω o (s e)
    · rw [ite_eq_left ho]
      exact clusterWeightMoment_flip_sub_eq_restoredIncrement_left
        ell hadd s t P e ω o hxy ho
    · rw [ite_eq_right ho]
      by_cases hot : Conn s t ω o (t e)
      · rw [ite_eq_left hot]
        exact clusterWeightMoment_flip_sub_eq_restoredIncrement_right
          ell hadd s t P e ω o hxy hot
      · rw [ite_eq_right hot]
        have h := clusterWeightMoment_flip_sub_eq_partition s t
          (fun i => orderedEval ell (P i)) e ω o
        rw [ite_eq_right hxy, ite_eq_right ho, ite_eq_right hot] at h
        exact h

/-- **Finite-volume monomial Russo derivative in complete I.5.28 algebraic
form.** This is an exact finite-volume statement, not the missing infinite
source-model limit or the asymptotic simplification I.5.29. -/
theorem hasDerivAt_expectation_clusterWeightMoment_restoredIncrement
    {d : ℕ} [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ)
    (hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b)
    (s t : E → V) (P : Fin n → SourceMonomial d) (o : V)
    (len : E → ℝ) (K : ℝ → ℝ) (K' : ℝ) {r β : ℝ}
    (hne : ∀ e, len e ≠ r) (hK : HasDerivAt K (-K') r) :
    HasDerivAt
      (fun r' => expectation (fun e => longRangeEdgeProbability β (cutoffProfile K r' (len e)))
        (clusterWeightMoment s t (fun i => orderedEval ell (P i)) o))
      (β * K' * ∑ e with len e ≤ r, ∑ τ with e ∉ τ,
        configurationLaw
            (fun e => longRangeEdgeProbability β (cutoffProfile K r (len e))) τ *
          (if Conn s t τ (s e) (t e) then 0
           else if Conn s t τ o (s e) then
             restoredIncrement ell (FiniteVolume.cluster s t τ (s e))
               (FiniteVolume.cluster s t τ (t e)) P (s e) (t e)
           else if Conn s t τ o (t e) then
             restoredIncrement ell (FiniteVolume.cluster s t τ (t e))
               (FiniteVolume.cluster s t τ (s e)) P (t e) (s e)
           else 0)) r := by
  classical
  have h := hasDerivAt_expectation_cutoff len K K' hne hK
    (clusterWeightMoment s t (fun i => orderedEval ell (P i)) o) (β := β)
  have hsum :
      (∑ e with len e ≤ r, ∑ τ with e ∉ τ,
        configurationLaw
            (fun e => longRangeEdgeProbability β (cutoffProfile K r (len e))) τ *
          (clusterWeightMoment s t (fun i => orderedEval ell (P i)) o (insert e τ) -
            clusterWeightMoment s t (fun i => orderedEval ell (P i)) o τ)) =
      ∑ e with len e ≤ r, ∑ τ with e ∉ τ,
        configurationLaw
            (fun e => longRangeEdgeProbability β (cutoffProfile K r (len e))) τ *
          (if Conn s t τ (s e) (t e) then 0
           else if Conn s t τ o (s e) then
             restoredIncrement ell (FiniteVolume.cluster s t τ (s e))
               (FiniteVolume.cluster s t τ (t e)) P (s e) (t e)
           else if Conn s t τ o (t e) then
             restoredIncrement ell (FiniteVolume.cluster s t τ (t e))
               (FiniteVolume.cluster s t τ (s e)) P (t e) (s e)
           else 0) := by
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro τ _
    rw [clusterWeightMoment_flip_sub_eq_restoredIncrement ell hadd]
  rw [hsum] at h
  exact h

end PercLib.CriticalLRP.I528.FiniteVolume

