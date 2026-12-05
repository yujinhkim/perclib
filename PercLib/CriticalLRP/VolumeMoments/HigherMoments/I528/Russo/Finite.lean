module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.Russo.Defs.Basic

/-! # Actual finite-volume Russo interface with nonempty old/restored parts -/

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

/-- The ordered-product observable depends only on the root's cluster. -/
theorem clusterWeightMoment_base_of_conn {s t : E → V} (q : Fin n → V → ℝ)
    {o x : V} {ω : Finset E} (h : Conn s t ω o x) :
    clusterWeightMoment s t q o ω = clusterWeightMoment s t q x ω := by
  unfold clusterWeightMoment
  rw [cluster_eq_of_conn h]

/-- **One-edge partition pivot.** When an edge merges two components, every
nonempty subset `I` records precisely which ordered factors come from the
restored component. The empty part is exactly the subtracted old moment. -/
theorem clusterWeightMoment_flip_sub_eq_partition (s t : E → V) (q : Fin n → V → ℝ)
    (e : E) (ω : Finset E) (o : V) :
    clusterWeightMoment s t q o (insert e ω) - clusterWeightMoment s t q o ω =
      if Conn s t ω (s e) (t e) then 0
      else if Conn s t ω o (s e) then
        ∑ I ∈ Finset.univ.filter fun I : Finset (Fin n) => I.Nonempty,
          finiteWeightPartition q (FiniteVolume.cluster s t ω (s e))
            (FiniteVolume.cluster s t ω (t e)) I
      else if Conn s t ω o (t e) then
        ∑ I ∈ Finset.univ.filter fun I : Finset (Fin n) => I.Nonempty,
          finiteWeightPartition q (FiniteVolume.cluster s t ω (t e))
            (FiniteVolume.cluster s t ω (s e)) I
      else 0 := by
  classical
  by_cases hxy : Conn s t ω (s e) (t e)
  · rw [ite_eq_left hxy]
    unfold clusterWeightMoment
    rw [cluster_insert_of_conn hxy]
    ring
  · rw [ite_eq_right hxy]
    by_cases ho : Conn s t ω o (s e)
    · rw [ite_eq_left ho]
      rw [clusterWeightMoment_base_of_conn q (conn_mono (subset_insert e ω) ho),
        clusterWeightMoment_base_of_conn q ho]
      unfold clusterWeightMoment
      rw [cluster_insert_union_of_not_conn hxy]
      exact finiteWeightSum_union_sub q _ _ (disjoint_cluster_of_not_conn hxy)
    · rw [ite_eq_right ho]
      by_cases hot : Conn s t ω o (t e)
      · rw [ite_eq_left hot]
        rw [clusterWeightMoment_base_of_conn q (conn_mono (subset_insert e ω) hot),
          clusterWeightMoment_base_of_conn q hot]
        have hunion : FiniteVolume.cluster s t (insert e ω) (t e) =
            FiniteVolume.cluster s t ω (t e) ∪ FiniteVolume.cluster s t ω (s e) := by
          ext w
          rw [mem_cluster_insert_right, Finset.mem_union]
        unfold clusterWeightMoment
        rw [hunion]
        exact finiteWeightSum_union_sub q _ _
          (_root_.disjoint_comm.mpr (disjoint_cluster_of_not_conn hxy))
      · rw [ite_eq_right hot]
        unfold clusterWeightMoment
        rw [cluster_insert_of_not_conn_both ho hot]
        ring

/-- Sum-level form of the one-edge ordered-product partition pivot. -/
theorem sum_pivotal_clusterWeightMoment_eq_partition
    (s t : E → V) (q : Fin n → V → ℝ) (o : V) (len : E → ℝ) (p : E → ℝ) (r : ℝ) :
    (∑ e with len e ≤ r, ∑ τ with e ∉ τ,
      configurationLaw p τ *
        (clusterWeightMoment s t q o (insert e τ) - clusterWeightMoment s t q o τ)) =
    ∑ e with len e ≤ r, ∑ τ with e ∉ τ,
      configurationLaw p τ *
        (if Conn s t τ (s e) (t e) then 0
         else if Conn s t τ o (s e) then
           ∑ I ∈ Finset.univ.filter fun I : Finset (Fin n) => I.Nonempty,
             finiteWeightPartition q (FiniteVolume.cluster s t τ (s e))
            (FiniteVolume.cluster s t τ (t e)) I
         else if Conn s t τ o (t e) then
           ∑ I ∈ Finset.univ.filter fun I : Finset (Fin n) => I.Nonempty,
             finiteWeightPartition q (FiniteVolume.cluster s t τ (t e))
            (FiniteVolume.cluster s t τ (s e)) I
         else 0) := by
  classical
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro τ _
  rw [clusterWeightMoment_flip_sub_eq_partition]

/-- **Finite-volume Russo derivative with the complete ordered old/restored
partition.** No positivity, boundedness, monotonicity, target-shaped moment, or
finite-window substitution in the infinite model is assumed. -/
theorem hasDerivAt_expectation_clusterWeightMoment_partition
    (s t : E → V) (q : Fin n → V → ℝ) (o : V) (len : E → ℝ) (K : ℝ → ℝ) (K' : ℝ)
    {r β : ℝ} (hne : ∀ e, len e ≠ r) (hK : HasDerivAt K (-K') r) :
    HasDerivAt
      (fun r' => expectation (fun e => longRangeEdgeProbability β (cutoffProfile K r' (len e)))
        (clusterWeightMoment s t q o))
      (β * K' * ∑ e with len e ≤ r, ∑ τ with e ∉ τ,
        configurationLaw
            (fun e => longRangeEdgeProbability β (cutoffProfile K r (len e))) τ *
          (if Conn s t τ (s e) (t e) then 0
           else if Conn s t τ o (s e) then
             ∑ I ∈ Finset.univ.filter fun I : Finset (Fin n) => I.Nonempty,
               finiteWeightPartition q (FiniteVolume.cluster s t τ (s e))
            (FiniteVolume.cluster s t τ (t e)) I
           else if Conn s t τ o (t e) then
             ∑ I ∈ Finset.univ.filter fun I : Finset (Fin n) => I.Nonempty,
               finiteWeightPartition q (FiniteVolume.cluster s t τ (t e))
            (FiniteVolume.cluster s t τ (s e)) I
           else 0)) r := by
  classical
  have h := hasDerivAt_expectation_cutoff len K K' hne hK
    (clusterWeightMoment s t q o) (β := β)
  rw [sum_pivotal_clusterWeightMoment_eq_partition s t q o len
    (fun e => longRangeEdgeProbability β (cutoffProfile K r (len e))) r] at h
  exact h

/-- On a genuinely merging oriented edge, the monomial ordered-product increment
is exactly the full `N(S)` splitting sum with attachment endpoint `x` and
restored endpoint `y`. -/
theorem clusterWeightMoment_flip_sub_eq_restoredIncrement_left
    {d : ℕ} [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ)
    (hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b)
    (s t : E → V) (P : Fin n → SourceMonomial d) (e : E) (ω : Finset E) (o : V)
    (hxy : ¬ Conn s t ω (s e) (t e)) (ho : Conn s t ω o (s e)) :
    clusterWeightMoment s t (fun i => orderedEval ell (P i)) o (insert e ω) -
        clusterWeightMoment s t (fun i => orderedEval ell (P i)) o ω =
      restoredIncrement ell (FiniteVolume.cluster s t ω (s e))
        (FiniteVolume.cluster s t ω (t e)) P (s e) (t e) := by
  classical
  rw [clusterWeightMoment_base_of_conn _ (conn_mono (subset_insert e ω) ho),
    clusterWeightMoment_base_of_conn _ ho]
  unfold clusterWeightMoment
  rw [cluster_insert_union_of_not_conn hxy]
  exact finiteWeightSum_union_sub_orderedEval ell hadd _ _
    (disjoint_cluster_of_not_conn hxy) P (s e) (t e)

/-- The symmetric merging-edge monomial identity, based at the second endpoint. -/
theorem clusterWeightMoment_flip_sub_eq_restoredIncrement_right
    {d : ℕ} [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ)
    (hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b)
    (s t : E → V) (P : Fin n → SourceMonomial d) (e : E) (ω : Finset E) (o : V)
    (hxy : ¬ Conn s t ω (s e) (t e)) (ho : Conn s t ω o (t e)) :
    clusterWeightMoment s t (fun i => orderedEval ell (P i)) o (insert e ω) -
        clusterWeightMoment s t (fun i => orderedEval ell (P i)) o ω =
      restoredIncrement ell (FiniteVolume.cluster s t ω (t e))
        (FiniteVolume.cluster s t ω (s e)) P (t e) (s e) := by
  classical
  rw [clusterWeightMoment_base_of_conn _ (conn_mono (subset_insert e ω) ho),
    clusterWeightMoment_base_of_conn _ ho]
  have hunion : FiniteVolume.cluster s t (insert e ω) (t e) =
      FiniteVolume.cluster s t ω (t e) ∪ FiniteVolume.cluster s t ω (s e) := by
    ext w
    rw [mem_cluster_insert_right, Finset.mem_union]
  unfold clusterWeightMoment
  rw [hunion]
  exact finiteWeightSum_union_sub_orderedEval ell hadd _ _
    (_root_.disjoint_comm.mpr (disjoint_cluster_of_not_conn hxy)) P (t e) (s e)

end PercLib.CriticalLRP.I528.FiniteVolume

