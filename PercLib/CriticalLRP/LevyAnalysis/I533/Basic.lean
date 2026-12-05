/-
Drop-in expansion of `I533/Basic.lean`.  The previous uniform-truncation
core is retained verbatim.  Conditional source assembly for Lemma I.5.33.
The named remaining inputs are weighted uniform truncation, truncated I.5.37
limits, and convergence on the
canonical-measure side.  No one of these inputs is the untruncated I.5.33
conclusion.
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.UniformSpace.Real
public import PercLib.CriticalLRP.Orchestration.Defs
public import PercLib.CriticalLRP.LevyAnalysis.I536.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The source-functional assembly for Lemma I.5.33

The cutoff law is evaluated at `σ⁻¹(sR)`, while the cluster is rescaled by
`R⁻¹` and normalized by `ζ(R)`, exactly as in the paper.  The untruncated
observable is `g(μ(ℝ^d)) (μ[φ])^n`.  The `k`-th truncation is
`g(μ[ψ_k]) (μ[φ ψ_k])^n`, so it has the compactly supported mass and spatial
tests required by Lemma I.5.37.

The proof separates the two source domains.  Uniform approximation for
`s,R ≥ 1` supplies the outer limit.  A radius-only approximation at each fixed
`0 < s` supplies every internal limit.  No uniformity on all of `(0,∞)` is
assumed.

Ledger recommendation: FULL at the explicit conditional scope of
`lemma_I_5_33_conditional`.  This is not an unconditional construction or
instantiation of the canonical model.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace PercLib.CriticalLRP.LevyAnalysis.I533

open PercLib.CriticalLRP.Orchestration
open UltraM6

/-- **Uniform truncation gives the untruncated double limit and all internal
limits.** Here `T k` approximates `U`, `a k s` is the internal limit of
`T k s`, and `b k` is the outer limit of `a k`. The common limit of `b` is
`c`.

The outer scale, radius, and their filters are arbitrary, with the radius
filter nontrivial. For I.5.33 one can use positive scale and sufficiently
large radius subtypes with their `atTop` filters. -/
theorem exists_innerLimits_and_iteratedLimit_of_uniform_truncation
    {S R : Type*} {lS : Filter S} {lR : Filter R} [NeBot lR]
    (U : S → R → ℝ) (T : ℕ → S → R → ℝ)
    (a : ℕ → S → ℝ) (b : ℕ → ℝ) (c : ℝ)
    (hUT : TendstoUniformly (fun k (q : S × R) => T k q.1 q.2)
      (fun q => U q.1 q.2) atTop)
    (hinner : ∀ k s, Tendsto (fun r => T k s r) lR (𝓝 (a k s)))
    (houter : ∀ k, Tendsto (a k) lS (𝓝 (b k)))
    (hb : Tendsto b atTop (𝓝 c)) :
    ∃ L : S → ℝ, (∀ s, Tendsto (U s) lR (𝓝 (L s))) ∧
      Tendsto L lS (𝓝 c) := by
  have hC : UniformCauchySeqOn (fun k (q : S × R) => T k q.1 q.2)
      atTop Set.univ := by
    apply TendstoUniformlyOn.uniformCauchySeqOn
    exact tendstoUniformlyOn_univ.mpr hUT
  have hCa : UniformCauchySeqOn a atTop Set.univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.uniformCauchySeqOn_iff.mp hC (ε / 2) (half_pos hε)
    refine ⟨K, fun m hm n hn s _ => ?_⟩
    have hm_ev : ∀ᶠ r in lR, dist (T m s r) (a m s) < ε / 4 := by
      have h := (hinner m s).eventually
        (Metric.ball_mem_nhds (a m s) (show 0 < ε / 4 by positivity))
      simpa only [Metric.mem_ball] using h
    have hn_ev : ∀ᶠ r in lR, dist (T n s r) (a n s) < ε / 4 := by
      have h := (hinner n s).eventually
        (Metric.ball_mem_nhds (a n s) (show 0 < ε / 4 by positivity))
      simpa only [Metric.mem_ball] using h
    obtain ⟨r, hmr, hnr⟩ := (hm_ev.and hn_ev).exists
    have hm_dist : dist (a m s) (T m s r) < ε / 4 := by
      simpa only [dist_comm] using hmr
    have hn_dist : dist (T n s r) (a n s) < ε / 4 := hnr
    have hmn_dist : dist (T m s r) (T n s r) < ε / 2 :=
      hK m hm n hn (s, r) (Set.mem_univ _)
    calc
      dist (a m s) (a n s) ≤ dist (a m s) (T m s r) + dist (T m s r) (a n s) :=
        dist_triangle _ _ _
      _ ≤ dist (a m s) (T m s r) +
          (dist (T m s r) (T n s r) + dist (T n s r) (a n s)) :=
        by gcongr; exact dist_triangle _ _ _
      _ < ε / 4 + (ε / 2 + ε / 4) := by linarith
      _ = ε := by ring
  have hExists : ∀ s, ∃ l, Tendsto (fun k => a k s) atTop (𝓝 l) := by
    intro s
    exact cauchySeq_tendsto_of_complete (hCa.cauchySeq (Set.mem_univ s))
  choose L hL using hExists
  have hAL : TendstoUniformly a L atTop := by
    rw [← tendstoUniformlyOn_univ]
    exact hCa.tendstoUniformlyOn_of_tendsto (fun s _ => hL s)
  refine ⟨L, ?_, ?_⟩
  · intro s
    have hUs : TendstoUniformly (fun k R => T k s R) (U s) atTop := by
      simpa only [Function.comp_def] using hUT.comp (fun r : R => (s, r))
    exact hUs.tendsto_of_eventually_tendsto
      (Filter.Eventually.of_forall fun k => hinner k s) (hL s)
  · exact hAL.tendsto_of_eventually_tendsto
      (Filter.Eventually.of_forall houter) hb


/-- The finite or infinite random measure obtained from the source cluster.
The coefficient and spatial map are `ζ(R)⁻¹` and `x ↦ R⁻¹x`; restricted
counting measure makes every cluster vertex a Dirac atom. -/
noncomputable def scaledClusterMeasure (M : SourceModelData) (R ζ : ℝ)
    (ω : Config M.V) : Measure (Ec M.d) :=
  ENNReal.ofReal ζ⁻¹ • Measure.map (fun x : M.V => (R⁻¹ : ℝ) • toVec x)
    (Measure.count.restrict (cluster ω (0 : M.V)))

/-- Total mass of a random measure, as a real number. -/
noncomputable def totalMass {d : ℕ} (μ : Measure (Ec d)) : ℝ := μ.real Set.univ

/-- Pairing of a random measure with a real-valued test. -/
noncomputable def pairing {d : ℕ} (μ : Measure (Ec d)) (φ : Ec d → ℝ) : ℝ :=
  ∫ x, φ x ∂μ

/-- The literal untruncated observable in Lemma I.5.33. -/
noncomputable def untruncatedObservable {d : ℕ} (g : ℝ → ℝ) (φ : Ec d → ℝ)
    (n : ℕ) (μ : Measure (Ec d)) : ℝ :=
  g (totalMass μ) * (pairing μ φ) ^ n

/-- The compactly supported mass-and-space truncation used to apply I.5.37. -/
noncomputable def truncatedObservable {d : ℕ} (g : ℝ → ℝ) (φ ψ : Ec d → ℝ)
    (n : ℕ) (μ : Measure (Ec d)) : ℝ :=
  g (pairing μ ψ) * (pairing μ (fun x => φ x * ψ x)) ^ n

/-- The `η(R)⁻¹`-normalized expectation at cutoff `σ⁻¹(sR)`. -/
noncomputable def cutoffExpectation (M : SourceModelData) (σInv ζ η : ℝ → ℝ)
    (g : ℝ → ℝ) (φ : Ec M.d → ℝ) (n : ℕ) (s R : ℝ) : ℝ :=
  (η R)⁻¹ * ∫ ω, untruncatedObservable g φ n (scaledClusterMeasure M R (ζ R) ω)
    ∂(M.cutLaw (σInv (s * R)))

/-- The corresponding truncated cutoff expectation. -/
noncomputable def truncatedCutoffExpectation (M : SourceModelData)
    (σInv ζ η : ℝ → ℝ) (g : ℝ → ℝ) (φ : Ec M.d → ℝ) (ψ : ℕ → Ec M.d → ℝ)
    (n : ℕ) (k : ℕ) (s R : ℝ) : ℝ :=
  (η R)⁻¹ * ∫ ω, truncatedObservable g φ (ψ k) n
    (scaledClusterMeasure M R (ζ R) ω) ∂(M.cutLaw (σInv (s * R)))

/-- Canonical-measure integral of the untruncated observable. -/
noncomputable def canonicalExpectation {d : ℕ} (N : Measure (Measure (Ec d)))
    (g : ℝ → ℝ) (φ : Ec d → ℝ) (n : ℕ) : ℝ :=
  ∫ μ, untruncatedObservable g φ n μ ∂N

/-- Canonical-measure integral of the `k`-th truncated observable. -/
noncomputable def truncatedCanonicalExpectation {d : ℕ}
    (N : Measure (Measure (Ec d))) (g : ℝ → ℝ) (φ : Ec d → ℝ)
    (ψ : ℕ → Ec d → ℝ) (n : ℕ) (k : ℕ) : ℝ :=
  ∫ μ, truncatedObservable g φ (ψ k) n μ ∂N

/-- Rescaling and mass normalization act as claimed on every continuous test.
The underlying cluster measure need not be finite for this identity. -/
theorem integral_scaledClusterMeasure (M : SourceModelData) {R ζ : ℝ}
    (hζ : 0 ≤ ζ) (ω : Config M.V) {φ : Ec M.d → ℝ} (hφ : Continuous φ) :
    pairing (scaledClusterMeasure M R ζ ω) φ = ζ⁻¹ *
      ∫ x : M.V, φ ((R⁻¹ : ℝ) • toVec x)
        ∂(Measure.count.restrict (cluster ω (0 : M.V))) := by
  rw [pairing, scaledClusterMeasure, integral_smul_measure,
    integral_map (measurable_of_countable _).aemeasurable hφ.aestronglyMeasurable,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hζ)]
  rfl

/-- On a finite source cluster, total mass is exactly `ζ⁻¹ |K|`.  This is the
finite-cluster regime supplied by the source's critical-extinction input. -/
theorem totalMass_scaledClusterMeasure (M : SourceModelData) {R ζ : ℝ}
    (hζ : 0 ≤ ζ) (ω : Config M.V) (hfin : (cluster ω (0 : M.V)).Finite) :
    totalMass (scaledClusterMeasure M R ζ ω) = ζ⁻¹ * (clusterVol ω (0 : M.V)).toReal := by
  rw [totalMass, scaledClusterMeasure, Measure.real, Measure.smul_apply,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]
  simp only [Set.preimage_univ, Measure.restrict_apply_univ,
    Measure.count_apply_finite _ hfin, clusterVol_eq_encard,
    hfin.encard_eq_coe_toFinset_card, smul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hζ)]
  simp only [ENat.toENNReal_coe, ENNReal.toReal_natCast]

end PercLib.CriticalLRP.LevyAnalysis.I533


namespace PercLib.CriticalLRP.LevyAnalysis.I533

open PercLib.CriticalLRP.Orchestration
open UltraM6

/-- If truncations converge uniformly in the radius and every truncation has
an internal limit, then the untruncated radius limit exists.  This is the
fixed-scale part of the I.5.33 argument.  Instantiating the previous theorem
with bottom outer filter records that no outer assertion is needed here. -/
theorem exists_limit_of_radius_uniform_truncation
    {R : Type*} {lR : Filter R} [NeBot lR]
    (U : R → ℝ) (T : ℕ → R → ℝ) (a : ℕ → ℝ)
    (hUT : TendstoUniformly T U atTop)
    (hinner : ∀ k, Tendsto (T k) lR (𝓝 (a k))) :
    ∃ L, Tendsto U lR (𝓝 L) := by
  let U' : Unit → R → ℝ := fun _ => U
  let T' : ℕ → Unit → R → ℝ := fun k _ => T k
  let a' : ℕ → Unit → ℝ := fun k _ => a k
  have hUT' : TendstoUniformly (fun k (q : Unit × R) => T' k q.1 q.2)
      (fun q => U' q.1 q.2) atTop := by
    simpa only [T', U', Function.comp_def] using hUT.comp (fun q : Unit × R => q.2)
  have hi' : ∀ k s, Tendsto (T' k s) lR (𝓝 (a' k s)) := by
    intro k s
    simpa only [T', a'] using hinner k
  have ho' : ∀ k, Tendsto (a' k) (⊥ : Filter Unit) (𝓝 0) := by
    intro k
    exact tendsto_bot
  have hb : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  obtain ⟨L, hL, -⟩ := exists_innerLimits_and_iteratedLimit_of_uniform_truncation
    U' T' a' (fun _ => 0) 0 hUT' hi' ho' hb
  exact ⟨L Unit.unit, hL Unit.unit⟩

/-- Source-domain form of uniform truncation and limit interchange.  The
radius is the subtype `1 ≤ R`.  Uniformity is required jointly on `1 ≤ s` for
the outer limit, but only at each fixed `0 < s` for the internal limits. -/
theorem exists_innerLimits_and_iteratedLimit_on_sourceDomain
    (U : ℝ → ↥(Set.Ici (1 : ℝ)) → ℝ)
    (T : ℕ → ℝ → ↥(Set.Ici (1 : ℝ)) → ℝ)
    (A : ℕ → ℝ → ℝ) (B : ℕ → ℝ) (c : ℝ)
    (hUT : TendstoUniformly
      (fun k (q : ↥(Set.Ici (1 : ℝ)) × ↥(Set.Ici (1 : ℝ))) =>
        T k q.1.1 q.2)
      (fun q => U q.1.1 q.2) atTop)
    (hFixed : ∀ s, 0 < s → TendstoUniformly (fun k R => T k s R) (U s) atTop)
    (hinner : ∀ k s, 0 < s → Tendsto (T k s) atTop (𝓝 (A k s)))
    (houter : ∀ k, Tendsto (fun s : ↥(Set.Ici (1 : ℝ)) => A k s.1)
      atTop (𝓝 (B k)))
    (hB : Tendsto B atTop (𝓝 c)) :
    ∃ L : ℝ → ℝ,
      (∀ s, 0 < s → Tendsto (U s) atTop (𝓝 (L s))) ∧
      Tendsto L atTop (𝓝 c) := by
  have hspos : ∀ s : ↥(Set.Ici (1 : ℝ)), 0 < s.1 :=
    fun s => zero_lt_one.trans_le s.2
  obtain ⟨Lc, hLcInner, hLcOuter⟩ :=
    exists_innerLimits_and_iteratedLimit_of_uniform_truncation
      (fun (s : ↥(Set.Ici (1 : ℝ))) R => U s.1 R)
      (fun k (s : ↥(Set.Ici (1 : ℝ))) R => T k s.1 R)
      (fun k (s : ↥(Set.Ici (1 : ℝ))) => A k s.1) B c
      hUT (fun k s => hinner k s.1 (hspos s)) houter hB
  have hExists : ∀ s : ℝ, ∃ L, 0 < s → Tendsto (U s) atTop (𝓝 L) := by
    intro s
    by_cases hs : 0 < s
    · obtain ⟨L, hL⟩ := exists_limit_of_radius_uniform_truncation
        (U s) (fun k R => T k s R) (fun k => A k s)
        (hFixed s hs) (fun k => hinner k s hs)
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun hpos => (hs hpos).elim⟩
  choose L hL using hExists
  refine ⟨L, fun s hs => hL s hs, ?_⟩
  have hEq : ∀ (s : ℝ) (hs : 1 ≤ s), L s = Lc ⟨s, hs⟩ := by
    intro s hs
    exact tendsto_nhds_unique (hL s (zero_lt_one.trans_le hs)) (hLcInner ⟨s, hs⟩)
  let e : ℝ → ↥(Set.Ici (1 : ℝ)) := fun s => ⟨max s 1, le_max_right _ _⟩
  have he : Tendsto e atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop b.1] with s hs
    exact hs.trans (le_max_left s 1)
  have hComp : Tendsto (fun s : ℝ => Lc (e s)) atTop (𝓝 c) := hLcOuter.comp he
  have hCompL : Tendsto (fun s : ℝ => L (max s 1)) atTop (𝓝 c) := by
    apply hComp.congr'
    filter_upwards with s
    exact (hEq (max s 1) (le_max_right _ _)).symm
  apply hCompL.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  rw [max_eq_left hs]

/-- **Conditional source assembly of Lemma I.5.33.**  The untruncated
functional and cutoff law are the source ones.  The remaining proof gaps are
kept as four narrower, named inputs:

* `hWeightedUniform`: weighted mass-and-space truncation uniformly in
  `s,R ≥ 1` (the actual consequence needed from I.5.32 and moment control);
* `hWeightedFixed`: the same approximation uniformly in `R` at each fixed
  positive `s`;
* `hTruncatedI537Inner` and `hTruncatedI537Outer`: all fixed-`k` limits from
  truncated I.5.37, with arbitrary fixed-scale limits `A`;
* `hCanonicalN`: convergence of the truncated canonical-`N` integrals.

The conclusion supplies every internal untruncated `R`-limit and the outer
limit to the literal canonical observable.  It neither constructs `N` nor
turns probability tightness alone into weighted uniform approximation. -/
theorem lemma_I_5_33_conditional
    (M : SourceModelData) (σInv ζ η : ℝ → ℝ)
    (N : Measure (Measure (Ec M.d)))
    (g : ℝ → ℝ) (φ : Ec M.d → ℝ) (ψ : ℕ → Ec M.d → ℝ) (n : ℕ)
    (A : ℕ → ℝ → ℝ)
    (hWeightedUniform : TendstoUniformly
      (fun k (q : ↥(Set.Ici (1 : ℝ)) × ↥(Set.Ici (1 : ℝ))) =>
        truncatedCutoffExpectation M σInv ζ η g φ ψ n k q.1.1 q.2.1)
      (fun q => cutoffExpectation M σInv ζ η g φ n q.1.1 q.2.1) atTop)
    (hWeightedFixed : ∀ s, 0 < s → TendstoUniformly
      (fun k (R : ↥(Set.Ici (1 : ℝ))) =>
        truncatedCutoffExpectation M σInv ζ η g φ ψ n k s R.1)
      (fun R => cutoffExpectation M σInv ζ η g φ n s R.1) atTop)
    (hTruncatedI537Inner : ∀ k s, 0 < s → Tendsto
      (fun R : ↥(Set.Ici (1 : ℝ)) =>
        truncatedCutoffExpectation M σInv ζ η g φ ψ n k s R.1) atTop
      (𝓝 (A k s)))
    (hTruncatedI537Outer : ∀ k, Tendsto (fun s : ↥(Set.Ici (1 : ℝ)) => A k s.1)
      atTop (𝓝 (truncatedCanonicalExpectation N g φ ψ n k)))
    (hCanonicalN : Tendsto (truncatedCanonicalExpectation N g φ ψ n) atTop
      (𝓝 (canonicalExpectation N g φ n))) :
    ∃ L : ℝ → ℝ,
      (∀ s, 0 < s → Tendsto
        (fun R : ↥(Set.Ici (1 : ℝ)) => cutoffExpectation M σInv ζ η g φ n s R.1)
        atTop (𝓝 (L s))) ∧
      Tendsto L atTop (𝓝 (canonicalExpectation N g φ n)) := by
  exact exists_innerLimits_and_iteratedLimit_on_sourceDomain
    (fun s R => cutoffExpectation M σInv ζ η g φ n s R.1)
    (fun k s R => truncatedCutoffExpectation M σInv ζ η g φ ψ n k s R.1)
    A (truncatedCanonicalExpectation N g φ ψ n) (canonicalExpectation N g φ n)
    hWeightedUniform hWeightedFixed hTruncatedI537Inner hTruncatedI537Outer hCanonicalN

end PercLib.CriticalLRP.LevyAnalysis.I533


set_option linter.hashCommand false

#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I533.integral_scaledClusterMeasure
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I533.totalMass_scaledClusterMeasure
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I533.exists_limit_of_radius_uniform_truncation
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I533.exists_innerLimits_and_iteratedLimit_on_sourceDomain
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I533.lemma_I_5_33_conditional

#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I533.exists_innerLimits_and_iteratedLimit_of_uniform_truncation
