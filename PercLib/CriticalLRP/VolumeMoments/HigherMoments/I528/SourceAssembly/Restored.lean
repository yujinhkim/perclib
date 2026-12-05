/-
Integrated from `.ultramath/smx9u3mr3/m4/src/I528M4/Restored.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.Cutoff
public import PercLib.CriticalLRP.Analysis.Cutoff.FluxSupport

/-! # Restored-cluster windows and exact source-flux conversion -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

@[expose] public section

open MeasureTheory Measure Filter Finset
open scoped BigOperators ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I528

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.Orchestration

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Countable V] {n : ℕ}

/-- On finite actual old/restored clusters, vertex-exhausting spatial windows
stabilize the complete oriented trinomial increment.  No new partition identity
or summability assumption is introduced. -/
theorem tendsto_orientedRestoredIncrementReal_of_finite (A : ℕ → Finset V)
    (hAmono : Monotone A) (hA : ∀ x : V, ∃ k, x ∈ A k)
    {d : ℕ} [AddCommGroup V] (ell : (Fin d → ℝ) → V → ℝ)
    (P : Fin n → SourceMonomial d) (o : V) (x y : V) {ω : Config V}
    (hKo : (cluster ω o).Finite) (hKy : (cluster ω y).Finite) :
    Tendsto (fun k => orientedRestoredIncrement ell P o (A k) x y ω) atTop
      (𝓝 (restoredIncrementReal ell P o x y ω)) := by
  by_cases hx : x ∈ cluster ω o
  · by_cases hy : y ∈ cluster ω o
    · simp [orientedRestoredIncrement, restoredIncrementReal, hx, hy]
    · obtain ⟨K, hK⟩ := exists_finset_subset_of_exhausting hAmono hA
        (hKo.toFinset ∪ hKy.toFinset)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop K] with k hk
      have hsub : hKo.toFinset ∪ hKy.toFinset ⊆ A k := hK.trans (hAmono hk)
      have hsetO : truncatedCluster o (A k) ω = hKo.toFinset := by
        ext z
        simp only [truncatedCluster, Finset.mem_filter, hKo.mem_toFinset]
        constructor
        · exact fun hz => hz.2
        · intro hz
          exact ⟨hsub (Finset.mem_union_left _ (hKo.mem_toFinset.mpr hz)), hz⟩
      have hsetY : truncatedCluster y (A k) ω = hKy.toFinset := by
        ext z
        simp only [truncatedCluster, Finset.mem_filter, hKy.mem_toFinset]
        constructor
        · exact fun hz => hz.2
        · intro hz
          exact ⟨hsub (Finset.mem_union_right _ (hKy.mem_toFinset.mpr hz)), hz⟩
      simp only [orientedRestoredIncrement, restoredIncrementReal, hx, hy,
        hKo, hKy, ite_true, ite_false]
      rw [hsetO, hsetY]
      simp
  · simp [orientedRestoredIncrement, restoredIncrementReal, hx]

/-- **Exact conversion of the whole unordered edge series to the standardized
oriented restored flux.**  The literal `β_c |J'|` coefficient is outside the
series, while each source-supported integrand retains its closed-coordinate
event, both orientations and every splitting multiplicity. -/
theorem tsum_cutEdgeDeriv_mul_pivotalFlux_eq_sourceClosed
    (M : SourceModelData) {d : ℕ} (ell : (Fin d → ℝ) → M.V → ℝ)
    (hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b)
    (P : Fin n → SourceMonomial d) (A : Finset M.V) (r : ℝ) :
    (∑' e : Sym2 M.V, M.cutEdgeDeriv r e *
        pivotalFlux (M.cutLaw r)
          (clusterWeightTrunc (fun i => orderedEval ell (P i)) (0 : M.V) A) e) =
      (M.betaCrit : ℝ) * (-(deriv M.K r)) *
        ∑' e : Sym2 M.V, ∫ ω, sourceClosedRestoredIncrement M r ell P A e ω
          ∂(M.cutLaw r) := by
  have hper : ∀ e : Sym2 M.V, M.cutEdgeDeriv r e *
        pivotalFlux (M.cutLaw r)
          (clusterWeightTrunc (fun i => orderedEval ell (P i)) (0 : M.V) A) e =
      (M.betaCrit : ℝ) * (-(deriv M.K r)) *
        ∫ ω, sourceClosedRestoredIncrement M r ell P A e ω ∂(M.cutLaw r) := by
    intro e
    by_cases hs : inSupport M r e
    · obtain ⟨x, y, hxy, rfl, hdist⟩ := hs
      have hs' : inSupport M r s(x, y) := ⟨x, y, hxy, rfl, hdist⟩
      simpa only [sourceClosedRestoredIncrement, hs', ite_true,
        closedRestoredIncrement, Sym2.lift_mk] using
        PercLib.CriticalLRP.I528.SourceModelData.cutEdgeDeriv_mul_pivotalFlux_clusterWeightTrunc_oriented
          M ell hadd P A hxy hdist
    · rw [M.cutEdgeDeriv_eq_zero_of_not_support hs, zero_mul]
      simp [sourceClosedRestoredIncrement, hs]
  calc
    _ = ∑' e : Sym2 M.V, (M.betaCrit : ℝ) * (-(deriv M.K r)) *
        ∫ ω, sourceClosedRestoredIncrement M r ell P A e ω ∂(M.cutLaw r) :=
      tsum_congr hper
    _ = _ := tsum_mul_left

end PercLib.CriticalLRP.I528

#print axioms PercLib.CriticalLRP.I528.tendsto_orientedRestoredIncrementReal_of_finite
#print axioms PercLib.CriticalLRP.I528.tsum_cutEdgeDeriv_mul_pivotalFlux_eq_sourceClosed
