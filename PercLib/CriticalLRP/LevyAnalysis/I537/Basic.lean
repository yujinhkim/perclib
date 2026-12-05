/-
Integrated from member packet `smx9gn1vj/m5` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
module

public import PercLib.CriticalLRP.Analysis.MomentToChiSquare.Convergence
public import PercLib.CriticalLRP.LevyAnalysis.I534.Determinacy

/-!
# Moment-to-weak transfer for Lemma I.5.37

This module supplies the one-dimensional moment-problem step used in the proof of
Hutchcroft's Lemma I.5.37 (arXiv:2508.18807v1, pp. 98--99). A uniform factorial
bound does more than prove uniqueness of a putative limit: together with
convergence of every moment, it proves weak convergence of the probability laws.

The argument uses second-moment tightness and Prokhorov compactness. Every weak
subsequential limit has the prescribed moments, by the production clamping theorem
`SwarmM4.integral_pow_eq_of_tendsto`; factorial moment determinacy then identifies
it with the prescribed limit. A real-indexed form is included because both limits
in I.5.37 are radius limits at `atTop`.

No percolation-side internal limit, canonical-measure identity, or factorial bound
is asserted here. Those remain inputs to the transfer theorem.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

namespace PercLib.CriticalLRP.LevyAnalysis.I537

/-- **Uniform factorial moments upgrade moment convergence to weak convergence.**
All laws are supported in `[0,∞)`, all absolute moments are finite, and the
factorial bound holds with one constant for the whole sequence. The same bound
for the limit law is derived from moment convergence rather than assumed. -/
theorem tendsto_probabilityMeasure_of_moment_tendsto_of_factorial
    (Q : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hsupQ : ∀ n, ∀ᵐ x ∂(Q n : Measure ℝ), 0 ≤ x)
    (hsupν : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x)
    (hintQ : ∀ (n k : ℕ), Integrable (fun x : ℝ => |x| ^ k) (Q n : Measure ℝ))
    (hintν : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) (ν : Measure ℝ))
    (hmom : ∀ k : ℕ, Tendsto (fun n => ∫ x : ℝ, x ^ k ∂(Q n : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, x ^ k ∂(ν : Measure ℝ))))
    {C : ℝ} (hC : 0 < C)
    (hfacQ : ∀ (n k : ℕ), ∫ x : ℝ, |x| ^ k ∂(Q n : Measure ℝ) ≤
      C ^ k * (k.factorial : ℝ)) :
    Tendsto Q atTop (𝓝 ν) := by
  have hsignQ : ∀ (n k : ℕ), ∫ x : ℝ, x ^ k ∂(Q n : Measure ℝ) =
      ∫ x : ℝ, |x| ^ k ∂(Q n : Measure ℝ) := by
    intro n k
    apply integral_congr_ae
    filter_upwards [hsupQ n] with x hx
    rw [abs_of_nonneg hx]
  have hsignν : ∀ k : ℕ, ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) =
      ∫ x : ℝ, |x| ^ k ∂(ν : Measure ℝ) := by
    intro k
    apply integral_congr_ae
    filter_upwards [hsupν] with x hx
    rw [abs_of_nonneg hx]
  have hfacν : ∀ k : ℕ, ∫ x : ℝ, |x| ^ k ∂(ν : Measure ℝ) ≤
      C ^ k * (k.factorial : ℝ) := by
    intro k
    rw [← hsignν k]
    refine le_of_tendsto (hmom k) (Filter.Eventually.of_forall fun n => ?_)
    rw [hsignQ n k]
    exact hfacQ n k
  have hintSq : ∀ n, Integrable (fun x : ℝ => x ^ 2) (Q n : Measure ℝ) := by
    intro n
    simpa only [sq_abs] using hintQ n 2
  have hboundSq : ∀ n, ∫ x : ℝ, x ^ 2 ∂(Q n : Measure ℝ) ≤
      C ^ 2 * ((2 : ℕ).factorial : ℝ) := by
    intro n
    simpa only [sq_abs] using hfacQ n 2
  have htight : IsTightMeasureSet {μ : Measure ℝ | ∃ n, (Q n : Measure ℝ) = μ} :=
    SwarmM4.isTightMeasureSet_range_of_second_moment Q (by positivity) hintSq hboundSq
  have hcompact : IsCompact (closure (Set.range Q)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    convert htight using 2
    ext μ
    simp [eq_comm]
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hmem : ∀ n, Q (ns n) ∈ closure (Set.range Q) := fun n =>
    subset_closure ⟨ns n, rfl⟩
  obtain ⟨ν', -, φ, hφ, hconv⟩ := hcompact.tendsto_subseq hmem
  have hsub : Tendsto (fun n => ns (φ n)) atTop atTop := hns.comp hφ.tendsto_atTop
  have hmom' : ∀ k : ℕ,
      Integrable (fun x : ℝ => x ^ k) (ν' : Measure ℝ) ∧
      ∫ x : ℝ, x ^ k ∂(ν' : Measure ℝ) = ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) := by
    intro k
    refine SwarmM4.integral_pow_eq_of_tendsto hconv k
      (C := C ^ (2 * k) * ((2 * k).factorial : ℝ))
      (m := ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ)) (by positivity) ?_ ?_ ?_
    · intro n
      exact hintQ (ns (φ n)) (2 * k)
    · intro n
      exact hfacQ (ns (φ n)) (2 * k)
    · exact (hmom k).comp hsub
  have hsupν' : ∀ᵐ x ∂(ν' : Measure ℝ), 0 ≤ x :=
    SwarmM4.ae_nonneg_of_tendsto (fun n => Q (ns (φ n))) ν' hconv
      (fun n => hsupQ (ns (φ n)))
  have hintν' : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) (ν' : Measure ℝ) := by
    intro k
    simpa only [abs_pow] using (hmom' k).1.abs
  have heq : (ν' : Measure ℝ) = (ν : Measure ℝ) := by
    refine FactorialDeterminacy.Measure.eq_of_forall_moment_eq_of_factorial_bound
      hsupν' hsupν hintν' hintν (fun k => (hmom' k).2.symm) hC hfacν
  have heq' : ν' = ν := Subtype.ext heq
  refine ⟨φ, ?_⟩
  rwa [heq'] at hconv

/-- Real-radius form of `tendsto_probabilityMeasure_of_moment_tendsto_of_factorial`.
This is the form needed for each internal `R → ∞` limit in I.5.37. -/
theorem tendsto_probabilityMeasure_real_of_moment_tendsto_of_factorial
    (Q : ℝ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hsupQ : ∀ r, ∀ᵐ x ∂(Q r : Measure ℝ), 0 ≤ x)
    (hsupν : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x)
    (hintQ : ∀ (r : ℝ) (k : ℕ), Integrable (fun x : ℝ => |x| ^ k) (Q r : Measure ℝ))
    (hintν : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) (ν : Measure ℝ))
    (hmom : ∀ k : ℕ, Tendsto (fun r => ∫ x : ℝ, x ^ k ∂(Q r : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, x ^ k ∂(ν : Measure ℝ))))
    {C : ℝ} (hC : 0 < C)
    (hfacQ : ∀ (r : ℝ) (k : ℕ), ∫ x : ℝ, |x| ^ k ∂(Q r : Measure ℝ) ≤
      C ^ k * (k.factorial : ℝ)) :
    Tendsto Q atTop (𝓝 ν) := by
  rw [tendsto_iff_seq_tendsto]
  intro σ hσ
  apply tendsto_probabilityMeasure_of_moment_tendsto_of_factorial
    (fun n => Q (σ n)) ν (fun n => hsupQ (σ n)) hsupν
    (fun n k => hintQ (σ n) k) hintν
  · intro k
    exact (hmom k).comp hσ
  · exact hC
  · exact fun n k => hfacQ (σ n) k

/-- Bounded continuous tests converge under the real-radius moment hypotheses. -/
theorem tendsto_integral_of_moment_tendsto_of_factorial
    (Q : ℝ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hsupQ : ∀ r, ∀ᵐ x ∂(Q r : Measure ℝ), 0 ≤ x)
    (hsupν : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x)
    (hintQ : ∀ (r : ℝ) (k : ℕ), Integrable (fun x : ℝ => |x| ^ k) (Q r : Measure ℝ))
    (hintν : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) (ν : Measure ℝ))
    (hmom : ∀ k : ℕ, Tendsto (fun r => ∫ x : ℝ, x ^ k ∂(Q r : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, x ^ k ∂(ν : Measure ℝ))))
    {C : ℝ} (hC : 0 < C)
    (hfacQ : ∀ (r : ℝ) (k : ℕ), ∫ x : ℝ, |x| ^ k ∂(Q r : Measure ℝ) ≤
      C ^ k * (k.factorial : ℝ)) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun r => ∫ x : ℝ, f x ∂(Q r : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, f x ∂(ν : Measure ℝ))) := by
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_probabilityMeasure_real_of_moment_tendsto_of_factorial Q ν hsupQ hsupν
      hintQ hintν hmom hC hfacQ) f

/-- Extend a bounded function continuous on `[0,∞)` to a bounded continuous
function on `ℝ`, without changing its values on the support of the I.5.37 laws. -/
theorem exists_boundedContinuousFunction_extension_of_Ici (g : ℝ → ℝ)
    (hgcont : ContinuousOn g (Set.Ici 0))
    (hgbdd : ∃ C, ∀ x ∈ Set.Ici 0, |g x| ≤ C) :
    ∃ F : ℝ →ᵇ ℝ, ∀ x ∈ Set.Ici 0, F x = g x := by
  obtain ⟨C, hC⟩ := hgbdd
  have hcont : Continuous (fun x : ℝ => g (max x 0)) := by
    change Continuous (g ∘ fun x : ℝ => max x 0)
    exact hgcont.comp_continuous (continuous_id.max continuous_const)
      (fun x => Set.mem_Ici.mpr (le_max_right x 0))
  let F : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ => g (max x 0)) hcont C (fun x => by
      rw [Real.norm_eq_abs]
      exact hC (max x 0) (Set.mem_Ici.mpr (le_max_right x 0)))
  refine ⟨F, fun x hx => ?_⟩
  change g (max x 0) = g x
  rw [max_eq_left (Set.mem_Ici.mp hx)]

end PercLib.CriticalLRP.LevyAnalysis.I537
