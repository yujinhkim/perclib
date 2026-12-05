/-
Conditional Theorem I.1.9: source-faithful high-dimensional assembly.
Source: Hutchcroft, PDF p.11 and §I.5.4, especially (I.5.49).
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I533.Basic
public import PercLib.CriticalLRP.LevyAnalysis.I532.TightnessAssembly
public import PercLib.CriticalLRP.I117.RandomMeasure.Basic
public import PercLib.CriticalLRP.LevyAnalysis.CanonicalMoment.Basic
public import PercLib.CriticalLRP.LevyAnalysis.I535.Source
public import PercLib.CriticalLRP.Tightness.I215
public import PercLib.CriticalLRP.Orchestration.HDRegime.Defs

/-!
# Conditional superprocess limits without cutoff

The uncut expectation is obtained from cutoff inner/outer limits using exact
marginals of one joint family and its functional error. Finite-threshold weak
convergence then follows from normalized tightness and the derived mixed
moments. The canonical candidate carries the actual stable/Gaussian Green
kernel and labelled-tree moment formula; it is not constructed from total mass.
All named model and canonical inputs remain explicit in the exported theorem.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.haveILetI false

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Asymptotics
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators

namespace PercLib.CriticalLRP.LevyAnalysis.I109

/- BEGIN consolidated component: Coupling.lean -/

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.I532.AddedMass
open PercLib.CriticalLRP.LevyAnalysis.I533
open UltraM6

/-- Literal normalized expectation of a functional of the uncut rescaled
cluster measure, at the critical law with no cutoff. -/
noncomputable def uncutExpectation (M : SourceModelData) (ζ η : ℝ → ℝ)
    (F : Measure (Ec M.d) → ℝ) (R : ℝ) : ℝ :=
  (η R)⁻¹ * ∫ ω, F (scaledClusterMeasure M R (ζ R) ω) ∂M.criticalLaw

/-- The same observable integrated against the literal loop-safe cutoff law. -/
noncomputable def cutoffFunctionalExpectation (M : SourceModelData) (σInv ζ η : ℝ → ℝ)
    (F : Measure (Ec M.d) → ℝ) (s R : ℝ) : ℝ :=
  (η R)⁻¹ * ∫ ω, F (scaledClusterMeasure M R (ζ R) ω) ∂(M.cutLaw (σInv (s * R)))

/-- Production's standard coupling at cutoff `r`: the cutoff configuration is
first, and the second independent configuration is shifted from that cutoff to
the full critical kernel. `unionConf` therefore gives the uncut configuration. -/
noncomputable def standardCutoffCoupling (M : SourceModelData) (r : ℝ) :
    Measure (Config M.V × Config M.V) :=
  (M.cutLaw r).prod (edgeMeasure (shiftProb
    (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
    (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)))

/-- The cutoff-coordinate expectation in a supplied joint law. -/
noncomputable def pairedCutExpectation (M : SourceModelData) (ζ η : ℝ → ℝ)
    (Q : ℝ → ℝ → Measure (Config M.V × Config M.V))
    (F : Measure (Ec M.d) → ℝ) (s R : ℝ) : ℝ :=
  (η R)⁻¹ * ∫ p, F (scaledClusterMeasure M R (ζ R) p.1) ∂(Q s R)

/-- The uncut-coordinate expectation in the same supplied joint law. -/
noncomputable def pairedUncutExpectation (M : SourceModelData) (ζ η : ℝ → ℝ)
    (Q : ℝ → ℝ → Measure (Config M.V × Config M.V))
    (F : Measure (Ec M.d) → ℝ) (s R : ℝ) : ℝ :=
  (η R)⁻¹ * ∫ p, F (scaledClusterMeasure M R (ζ R) (unionConf p)) ∂(Q s R)

/-- **Exact marginals and a small joint error transfer an iterated cutoff
limit to the uncut marginal.** The error quantifiers are: for every positive
`ε`, there is a positive fixed cutoff scale `s₀`; for every `s ≥ s₀`, the
joined-coordinate expectations are eventually within `ε`. -/
theorem tendsto_uncut_of_coupled_marginals
    (A B C : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (L : ℝ → ℝ) (c : ℝ)
    (hA : ∀ s R, A s R = U R)
    (hB : ∀ s R, B s R = C s R)
    (hInner : ∀ s, 0 < s → Tendsto (C s) atTop (𝓝 (L s)))
    (hOuter : Tendsto L atTop (𝓝 c))
    (hError : ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s ≥ s₀,
      ∀ᶠ R in atTop, dist (A s R) (B s R) < ε) :
    Tendsto U atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨s₀, hs₀, hError⟩ := hError (ε / 3) hε3
  obtain ⟨s₁, hs₁⟩ := Metric.tendsto_atTop.mp hOuter (ε / 3) hε3
  let s := max (max s₀ s₁) 1
  have hss₀ : s₀ ≤ s := le_trans (le_max_left _ _) (le_max_left _ _)
  have hss₁ : s₁ ≤ s := le_trans (le_max_right _ _) (le_max_left _ _)
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp (hInner s hs) (ε / 3) hε3
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hError s hss₀)
  refine ⟨max R₀ R₁, fun R hR => ?_⟩
  have hAB : dist (A s R) (B s R) < ε / 3 :=
    hR₁ R ((le_max_right R₀ R₁).trans hR)
  have hCL : dist (C s R) (L s) < ε / 3 :=
    hR₀ R ((le_max_left R₀ R₁).trans hR)
  have hLc : dist (L s) c < ε / 3 := hs₁ s hss₁
  calc
    dist (U R) c = dist (A s R) c := by rw [hA]
    _ ≤ dist (A s R) (B s R) + dist (B s R) c := dist_triangle _ _ _
    _ = dist (A s R) (B s R) + dist (C s R) c := by rw [hB]
    _ ≤ dist (A s R) (B s R) +
        (dist (C s R) (L s) + dist (L s) c) := by
      gcongr
      exact dist_triangle _ _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by gcongr
    _ = ε := by ring

/-- Source-functional uncut moment limit. The joined expectations have the
literal uncut and loop-safe cutoff expectations as their exact two marginals. -/
theorem uncutExpectation_tendsto_of_cutoff_double_limit_and_coupling
    (M : SourceModelData) (σInv ζ η : ℝ → ℝ)
    (F : Measure (Ec M.d) → ℝ) (c : ℝ)
    (Q : ℝ → ℝ → Measure (Config M.V × Config M.V))
    (L : ℝ → ℝ)
    (hInner : ∀ s, 0 < s → Tendsto (cutoffFunctionalExpectation M σInv ζ η F s)
      atTop (𝓝 (L s)))
    (hOuter : Tendsto L atTop (𝓝 c))
    (hA : ∀ s R, pairedUncutExpectation M ζ η Q F s R = uncutExpectation M ζ η F R)
    (hCut : ∀ s R, pairedCutExpectation M ζ η Q F s R =
      cutoffFunctionalExpectation M σInv ζ η F s R)
    (hError : ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s ≥ s₀,
      ∀ᶠ R in atTop, dist (pairedUncutExpectation M ζ η Q F s R)
        (pairedCutExpectation M ζ η Q F s R) < ε) :
    Tendsto (uncutExpectation M ζ η F) atTop (𝓝 c) := by
  exact tendsto_uncut_of_coupled_marginals
    (pairedUncutExpectation M ζ η Q F) (pairedCutExpectation M ζ η Q F)
    (cutoffFunctionalExpectation M σInv ζ η F) (uncutExpectation M ζ η F) L c
    hA hCut hInner hOuter hError

/-- For the literal I.5.33 observable, the generalized cutoff functional is
definitionally the accepted production cutoff expectation. -/
theorem cutoffFunctionalExpectation_eq_I533
    (M : SourceModelData) (σInv ζ η : ℝ → ℝ)
    (g : ℝ → ℝ) (φ : Ec M.d → ℝ) (n : ℕ) (s R : ℝ) :
    cutoffFunctionalExpectation M σInv ζ η (untruncatedObservable g φ n) s R =
      cutoffExpectation M σInv ζ η g φ n s R := rfl

/-- Literal single-observable I.5.33-to-I.1.9 transfer. `Q` has a cutoff
configuration and an independent added configuration; `unionConf` gives the
uncut cluster. The inner/outer limit is to the supplied canonical expectation. -/
theorem uncut_singleObservable_tendsto_of_I533_and_coupling
    (M : SourceModelData) (σInv ζ η : ℝ → ℝ)
    (N : Measure (Measure (Ec M.d))) (g : ℝ → ℝ) (φ : Ec M.d → ℝ) (n : ℕ)
    (Q : ℝ → ℝ → Measure (Config M.V × Config M.V)) (L : ℝ → ℝ)
    (hInner : ∀ s, 0 < s → Tendsto
      (cutoffFunctionalExpectation M σInv ζ η (untruncatedObservable g φ n) s)
      atTop (𝓝 (L s)))
    (hOuter : Tendsto L atTop (𝓝 (canonicalExpectation N g φ n)))
    (hA : ∀ s R, pairedUncutExpectation M ζ η Q (untruncatedObservable g φ n) s R =
      uncutExpectation M ζ η (untruncatedObservable g φ n) R)
    (hCut : ∀ s R, pairedCutExpectation M ζ η Q (untruncatedObservable g φ n) s R =
      cutoffFunctionalExpectation M σInv ζ η (untruncatedObservable g φ n) s R)
    (hError : ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s ≥ s₀,
      ∀ᶠ R in atTop, dist
        (pairedUncutExpectation M ζ η Q (untruncatedObservable g φ n) s R)
        (pairedCutExpectation M ζ η Q (untruncatedObservable g φ n) s R) < ε) :
    Tendsto (uncutExpectation M ζ η (untruncatedObservable g φ n)) atTop
      (𝓝 (canonicalExpectation N g φ n)) := by
  exact uncutExpectation_tendsto_of_cutoff_double_limit_and_coupling
    M σInv ζ η (untruncatedObservable g φ n) (canonicalExpectation N g φ n)
    Q L hInner hOuter hA hCut hError



/- BEGIN consolidated component: RandomMeasure.lean -/

open PercLib.CriticalLRP.I117.RandomMeasure

/-- A bounded continuous ramp, zero at zero and one at every `x ≥ lam > 0`. -/
noncomputable def massRamp (lam : ℝ) : ℝ →ᵇ ℝ where
  toFun x := min 1 (max 0 (x / lam))
  continuous_toFun := by fun_prop
  map_bounded' := by
    have hn (x : ℝ) : ‖min 1 (max 0 (x / lam))‖ ≤ 1 := by
      have h0 : 0 ≤ min 1 (max 0 (x / lam)) :=
        le_min zero_le_one (le_max_left _ _)
      have h1 : min 1 (max 0 (x / lam)) ≤ 1 := min_le_left _ _
      simp [Real.norm_of_nonneg h0]
    exact ⟨2, fun x y => by
      simpa using BoundedContinuousFunction.dist_le_two_norm' hn x y⟩

@[simp] theorem massRamp_zero (lam : ℝ) : massRamp lam 0 = 0 := by
  simp [massRamp]

theorem massRamp_of_ge {lam x : ℝ} (hlam : 0 < lam) (hx : lam ≤ x) : massRamp lam x = 1 := by
  have hx' : 1 ≤ x / lam := (le_div_iff₀ hlam).2 (by simpa using hx)
  simp [massRamp, min_eq_left (le_max_of_le_right hx')]

/-- A bounded (not necessarily compactly supported) mass-windowed mixed
moment on finite spatial measures. -/
noncomputable def boundedMoment {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    (g : ℝ →ᵇ ℝ) {n : ℕ} (φ : Fin n → E →ᵇ ℝ≥0) (μ : FiniteMeasure E) : ℝ :=
  g (μ.mass : ℝ) * ∏ i, testEval μ (φ i)

/-- **Threshold moments and normalized tightness imply a finite-measure weak
limit.** The measures live on `FiniteMeasure E`. `hramp` says precisely that
each measure is carried by `{μ | μ.mass ≥ lam}`; it is stated using the explicit
ramp so that no measurability of a threshold indicator is needed in the proof.
The limit has positive mass, hence normalization is genuinely eventually
nonzero on the approximating side as well. -/
theorem tendsto_finiteThreshold_of_moments
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E]
    [BorelSpace (FiniteMeasure E)] [PolishSpace (FiniteMeasure E)]
    {ι : Type*} {l : Filter ι}
    (μ : ι → FiniteMeasure (FiniteMeasure E))
    (ν : FiniteMeasure (FiniteMeasure E)) {lam : ℝ} (_hlam : 0 < lam)
    (hramp : ∀ i, ∀ᵐ m ∂(μ i : Measure (FiniteMeasure E)),
      massRamp lam (m.mass : ℝ) = 1)
    (hrampν : ∀ᵐ m ∂(ν : Measure (FiniteMeasure E)),
      massRamp lam (m.mass : ℝ) = 1)
    (hmassν : 0 < ν.mass)
    (htight : IsTightMeasureSet {ρ : Measure (FiniteMeasure E) |
      ∃ i, ((μ i).normalize : Measure (FiniteMeasure E)) = ρ})
    (hmom : ∀ (g : ℝ →ᵇ ℝ), g 0 = 0 → ∀ (n : ℕ) (φ : Fin n → E →ᵇ ℝ≥0),
      Tendsto (fun i => ∫ m, boundedMoment g φ m ∂(μ i : Measure (FiniteMeasure E))) l
        (𝓝 (∫ m, boundedMoment g φ m ∂(ν : Measure (FiniteMeasure E))))) :
    Tendsto μ l (𝓝 ν) := by
  let emptyφ : Fin 0 → E →ᵇ ℝ≥0 := Fin.elim0
  have hmass_eval (ρ : FiniteMeasure (FiniteMeasure E))
      (h : ∀ᵐ m ∂(ρ : Measure (FiniteMeasure E)), massRamp lam (m.mass : ℝ) = 1) :
      ∫ m, boundedMoment (massRamp lam) emptyφ m ∂(ρ : Measure (FiniteMeasure E)) =
        (ρ.mass : ℝ) := by
    calc
      _ = ∫ _m, (1 : ℝ) ∂(ρ : Measure (FiniteMeasure E)) := by
        apply integral_congr_ae
        filter_upwards [h] with m hm
        simp [boundedMoment, hm]
      _ = (ρ.mass : ℝ) := by
        simp [Measure.real, ← FiniteMeasure.ennreal_mass]
  have hmass : Tendsto (fun i => ((μ i).mass : ℝ)) l (𝓝 (ν.mass : ℝ)) := by
    have h := hmom (massRamp lam) (massRamp_zero lam) 0 emptyφ
    simp_rw [fun i => hmass_eval (μ i) (hramp i)] at h
    rw [hmass_eval ν hrampν] at h
    exact h
  have hmass_nn : Tendsto (fun i => (μ i).mass) l (𝓝 ν.mass) :=
    NNReal.tendsto_coe.mp hmass
  have hν0 : ν ≠ 0 := ν.mass_nonzero_iff.mp (ne_of_gt hmassν)
  have hmass_real_pos : 0 < (ν.mass : ℝ) := by exact_mod_cast hmassν
  have hevent : ∀ᶠ i in l, μ i ≠ 0 := by
    have hp : ∀ᶠ i in l, 0 < ((μ i).mass : ℝ) :=
      hmass.eventually (Ioi_mem_nhds hmass_real_pos)
    filter_upwards [hp] with i hi
    exact (μ i).mass_nonzero_iff.mp (by exact_mod_cast (ne_of_gt hi))
  have hnormalize_eval (ρ : FiniteMeasure (FiniteMeasure E)) (hρ : ρ ≠ 0)
      (F : FiniteMeasure E →ᵇ ℝ) :
      ∫ m, F m ∂(ρ.normalize : Measure (FiniteMeasure E)) =
        (ρ.mass : ℝ)⁻¹ * ∫ m, F m ∂(ρ : Measure (FiniteMeasure E)) := by
    rw [← ρ.average_eq_integral_normalize hρ]
    simp [MeasureTheory.average, ← FiniteMeasure.ennreal_mass, smul_eq_mul]
  have hcompact (i : ι) (g : C_cb(ℝ, ℝ)) {n : ℕ} (φ : Fin n → E →ᵇ ℝ≥0) :
      ∫ m, boundedMoment (massRamp lam * (g : ℝ →ᵇ ℝ)) φ m
          ∂(μ i : Measure (FiniteMeasure E)) =
        ∫ m, windowedMomentBCF g φ m ∂(μ i : Measure (FiniteMeasure E)) := by
    apply integral_congr_ae
    filter_upwards [hramp i] with m hm
    simp [boundedMoment, windowedMomentBCF_apply, windowedMoment, massWindow, hm]
  have hcompactν (g : C_cb(ℝ, ℝ)) {n : ℕ} (φ : Fin n → E →ᵇ ℝ≥0) :
      ∫ m, boundedMoment (massRamp lam * (g : ℝ →ᵇ ℝ)) φ m
          ∂(ν : Measure (FiniteMeasure E)) =
        ∫ m, windowedMomentBCF g φ m ∂(ν : Measure (FiniteMeasure E)) := by
    apply integral_congr_ae
    filter_upwards [hrampν] with m hm
    simp [boundedMoment, windowedMomentBCF_apply, windowedMoment, massWindow, hm]
  have hnormalized : Tendsto (fun i => (μ i).normalize) l (𝓝 ν.normalize) := by
    apply tendsto_probabilityMeasure_of_windowedMoments htight
    intro g hg n φ
    have hzero : (massRamp lam * (g : ℝ →ᵇ ℝ)) 0 = 0 := by simp [hg]
    have h := hmom (massRamp lam * (g : ℝ →ᵇ ℝ)) hzero n φ
    simp_rw [hcompact _ g φ] at h
    rw [hcompactν g φ] at h
    have hprod := (hmass.inv₀ (ne_of_gt hmass_real_pos)).mul h
    rw [hnormalize_eval ν hν0 (windowedMomentBCF g φ)]
    apply hprod.congr'
    filter_upwards [hevent] with i hi
    exact (hnormalize_eval (μ i) hi (windowedMomentBCF g φ)).symm
  exact FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass
    hnormalized hmass_nn



/- BEGIN consolidated component: Carrier.lean -/

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.I111
open PercLib.CriticalLRP.LevyAnalysis.I533
open PercLib.CriticalLRP.LevyAnalysis
open PercLib.CriticalLRP.LevyAnalysis.I535
open PercLib.CriticalLRP.I117.RandomMeasure
open UltraM6

/-- The closed positive-mass threshold used literally in Theorem I.1.9. -/
noncomputable def massBarrier {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    (lam : ℝ) : Set (FiniteMeasure E) := {m | lam ≤ (m.mass : ℝ)}

theorem measurableSet_massBarrier {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E]
    [OpensMeasurableSpace (FiniteMeasure E)] (lam : ℝ) :
    MeasurableSet (massBarrier (E := E) lam) := by
  exact (isClosed_le continuous_const
    (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass)).measurableSet

/-- On a finite cluster, the finite-measure version of the I.5.33 scaled
counting measure; the infinite/default branch is the cemetery zero measure. -/
noncomputable def finiteScaledClusterMeasure (M : SourceModelData) (R ζ : ℝ)
    (ω : Config M.V) : FiniteMeasure (Ec M.d) := by
  by_cases hfin : (cluster ω (0 : M.V)).Finite
  · exact ⟨scaledClusterMeasure M R ζ ω, by
      have hc : IsFiniteMeasure (Measure.count.restrict (cluster ω (0 : M.V))) :=
        ⟨by simp [Measure.count_apply_finite _ hfin]⟩
      letI := hc
      letI : IsFiniteMeasure (Measure.map (fun x : M.V => (R⁻¹ : ℝ) • toVec x)
        (Measure.count.restrict (cluster ω (0 : M.V)))) := Measure.isFiniteMeasure_map _ _
      rw [scaledClusterMeasure]
      refine ⟨?_⟩
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  · exact 0

@[simp] theorem finiteScaledClusterMeasure_coe_of_finite
    (M : SourceModelData) {R ζ : ℝ} (ω : Config M.V)
    (hfin : (cluster ω (0 : M.V)).Finite) :
    (finiteScaledClusterMeasure M R ζ ω : Measure (Ec M.d)) =
      scaledClusterMeasure M R ζ ω := by
  simp [finiteScaledClusterMeasure, hfin]

/-- On every finite cluster the mass is exactly `|K| / ζ`; no total-mass
projection is used to define the spatial measure itself. -/
theorem finiteScaledClusterMeasure_mass (M : SourceModelData) {R ζ : ℝ}
    (hζ : 0 ≤ ζ) (ω : Config M.V) (hfin : (cluster ω (0 : M.V)).Finite) :
    ((finiteScaledClusterMeasure M R ζ ω).mass : ℝ) =
      ζ⁻¹ * (clusterVol ω (0 : M.V)).toReal := by
  change ((finiteScaledClusterMeasure M R ζ ω : FiniteMeasure (Ec M.d)) :
    Measure (Ec M.d)).real univ = _
  rw [finiteScaledClusterMeasure_coe_of_finite M (R := R) (ζ := ζ) ω hfin]
  exact totalMass_scaledClusterMeasure M hζ ω hfin

/-- At positive `ζ`, the normalized finite-measure threshold is exactly the
source volume event `|K| ≥ lam * ζ` for every finite cluster. -/
theorem finiteScaledClusterMeasure_mem_massBarrier
    (M : SourceModelData) {R ζ lam : ℝ} (hζ : 0 < ζ) (ω : Config M.V)
    (hfin : (cluster ω (0 : M.V)).Finite) :
    finiteScaledClusterMeasure M R ζ ω ∈ massBarrier lam ↔
      lam * ζ ≤ (clusterVol ω (0 : M.V)).toReal := by
  rw [massBarrier, Set.mem_ofPred_eq,
    finiteScaledClusterMeasure_mass M hζ.le ω hfin, ← div_eq_inv_mul, le_div_iff₀ hζ]

/-- The `η(R)⁻¹`-weighted law of the actual rescaled finite cluster measure. -/
noncomputable def normalizedClusterLaw (M : SourceModelData) (ζ η : ℝ → ℝ) (R : ℝ) :
    FiniteMeasure (FiniteMeasure (Ec M.d)) where
  val := ENNReal.ofReal (η R)⁻¹ •
    Measure.map (finiteScaledClusterMeasure M R (ζ R)) M.criticalLaw
  property := by
    letI : IsFiniteMeasure (Measure.map (finiteScaledClusterMeasure M R (ζ R))
      M.criticalLaw) := Measure.isFiniteMeasure_map _ _
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)

/-- The literal finite uncut law above normalized mass `lam`. -/
noncomputable def uncutThresholdLaw (M : SourceModelData) (ζ η : ℝ → ℝ) (R lam : ℝ) :
    FiniteMeasure (FiniteMeasure (Ec M.d)) :=
  (normalizedClusterLaw M ζ η R).restrict (massBarrier lam)

/-- Restriction to a positive threshold supplies the ramp identity used in
`RandomMeasure.lean`. No no-atom property is needed for this support fact. -/
theorem ae_massRamp_restrict {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] [OpensMeasurableSpace (FiniteMeasure E)]
    (ρ : Measure (FiniteMeasure E)) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ m ∂(ρ.restrict (massBarrier lam)),
      massRamp lam (m.mass : ℝ) = 1 := by
  filter_upwards [ae_restrict_mem (measurableSet_massBarrier lam)] with m hm
  exact massRamp_of_ge hlam hm

/-- The Green kernel of the actual source displacement regime, including the
stable source norm in one branch and covariance transport and its Jacobian in
the other. -/
noncomputable def sourceGreen (M : SourceModelData) [Nonempty (Fin M.d)]
    (D : SourceDisplacementRegime M) : Ec M.d → Ec M.d → ℝ≥0∞ :=
  fun x y => ENNReal.ofReal (match D with
    | .stable h => SourceSpace.stableGreenEReal M.S M.hα h
      ((EuclideanSpace.equiv (Fin M.d) ℝ).symm (x - y))
    | .gaussian G => transportedGreenReal (matrixCovarianceMap G.covariance)
        (det_sqrt_toEuclideanCLM_ne_zero G.covariance_posDef)
      ((EuclideanSpace.equiv (Fin M.d) ℝ).symm (x - y)))

/-- The left side of (I.1.11) on the finite-measure carrier. -/
noncomputable def finiteRandomProductMoment {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] (N : Measure (FiniteMeasure E)) {n : ℕ}
    (φ : Fin n → SourceTest E) : ℝ≥0∞ :=
  ∫⁻ m, ∏ i, ∫⁻ x, testWeight φ i x ∂(m : Measure E) ∂N

/-- A candidate canonical integrated superprocess measure. Its spatial law is
identified by the exact non-plane-tree moment formula. This structure *carries*
a candidate supplied as a proof-gap input; it does not construct one. -/
structure CanonicalCandidate (M : SourceModelData) [Nonempty (Fin M.d)]
    (D : SourceDisplacementRegime M) where
  N : Measure (FiniteMeasure (Ec M.d))
  zero_null : N {0} = 0
  momentFormula : ∀ (n : ℕ), 1 ≤ n → ∀ φ : Fin n → SourceTest (Ec M.d),
    finiteRandomProductMoment N φ =
      canonicalMomentDiagram volume (sourceGreen M D) (testWeight φ)
  thresholdFinite : ∀ lam : ℝ, 0 < lam → N (massBarrier lam) < ∞
  thresholdNonzero : ∀ lam : ℝ, 0 < lam → 0 < (N.restrict (massBarrier lam)).real univ
  massNoAtom : ∀ lam : ℝ, 0 < lam → N {m | (m.mass : ℝ) = lam} = 0
  massTail : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ lam : ℝ, 0 < lam →
    N (massBarrier lam) = c * (ENNReal.ofReal (Real.sqrt lam))⁻¹

/-- The finite canonical measure above a fixed positive mass threshold. -/
noncomputable def canonicalThresholdLaw (M : SourceModelData) [Nonempty (Fin M.d)]
    {D : SourceDisplacementRegime M} (C : CanonicalCandidate M D)
    {lam : ℝ} (hlam : 0 < lam) : FiniteMeasure (FiniteMeasure (Ec M.d)) where
  val := C.N.restrict (massBarrier lam)
  property := ⟨by simpa using C.thresholdFinite lam hlam⟩

/-- **Actual source-carrier weak threshold limit.** The two remaining
probabilistic inputs are normalized tightness and convergence of the bounded
mass-windowed mixed threshold moments. Neither is a weak-limit premise. The
canonical candidate already carries its actual two-regime spatial moment
formula and positive finite threshold masses. -/
theorem theorem_I_1_9_weakThreshold_conditional
    (M : SourceModelData) [Nonempty (Fin M.d)] {D : SourceDisplacementRegime M}
    (C : CanonicalCandidate M D) (ζ η : ℝ → ℝ) {lam : ℝ} (hlam : 0 < lam)
    [BorelSpace (FiniteMeasure (Ec M.d))] [PolishSpace (FiniteMeasure (Ec M.d))]
    (htight : IsTightMeasureSet {ρ : Measure (FiniteMeasure (Ec M.d)) |
      ∃ R, ((uncutThresholdLaw M ζ η R lam).normalize :
        Measure (FiniteMeasure (Ec M.d))) = ρ})
    (hmom : ∀ (g : ℝ →ᵇ ℝ), g 0 = 0 → ∀ (n : ℕ)
      (φ : Fin n → Ec M.d →ᵇ ℝ≥0),
      Tendsto (fun R => ∫ m, boundedMoment g φ m
        ∂(uncutThresholdLaw M ζ η R lam : Measure (FiniteMeasure (Ec M.d)))) atTop
        (𝓝 (∫ m, boundedMoment g φ m
          ∂(canonicalThresholdLaw M C hlam : Measure (FiniteMeasure (Ec M.d)))))) :
    Tendsto (fun R => uncutThresholdLaw M ζ η R lam) atTop
      (𝓝 (canonicalThresholdLaw M C hlam)) := by
  apply tendsto_finiteThreshold_of_moments _ _ hlam
  · intro R
    exact ae_massRamp_restrict (normalizedClusterLaw M ζ η R :
      Measure (FiniteMeasure (Ec M.d))) hlam
  · exact ae_massRamp_restrict C.N hlam
  · exact C.thresholdNonzero lam hlam
  · exact htight
  · exact hmom



/- BEGIN consolidated component: MomentAssembly.lean -/

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis.I533
open PercLib.CriticalLRP.LevyAnalysis
open PercLib.CriticalLRP.I117.RandomMeasure
open UltraM6

/-- The thresholded mixed moment as a functional on an arbitrary measure. If
the measure is infinite it returns zero; on the actual almost-surely finite
source clusters this is the indicator-weighted finite-measure moment. -/
noncomputable def thresholdMomentFunctional {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] (lam : ℝ) (g : ℝ →ᵇ ℝ) {n : ℕ}
    (φ : Fin n → E →ᵇ ℝ≥0) (μ : Measure E) : ℝ := by
  classical
  by_cases hfin : μ univ < ∞
  · let m : FiniteMeasure E := ⟨μ, ⟨hfin⟩⟩
    exact (massBarrier lam).indicator (boundedMoment g φ) m
  · exact 0

/-- Bounded-window mixed moments are continuous even when they are not globally
bounded; no compact support is needed for this measurability fact. -/
theorem continuous_boundedMoment {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E]
    (g : ℝ →ᵇ ℝ) {n : ℕ} (φ : Fin n → E →ᵇ ℝ≥0) :
    Continuous (boundedMoment g φ) := by
  exact (g.continuous.comp (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass)).mul
    (continuous_finsetProd _ (fun i _ => continuous_testEval (φ i)))

/-- On a finite cluster the measure-valued threshold functional is exactly the
finite-measure threshold indicator. -/
theorem thresholdMomentFunctional_scaled_of_finite
    (M : SourceModelData) {R ζ lam : ℝ} (g : ℝ →ᵇ ℝ) {n : ℕ}
    (φ : Fin n → Ec M.d →ᵇ ℝ≥0) (ω : Config M.V)
    (hfin : (cluster ω (0 : M.V)).Finite) :
    thresholdMomentFunctional lam g φ (scaledClusterMeasure M R ζ ω) =
      (massBarrier lam).indicator (boundedMoment g φ)
        (finiteScaledClusterMeasure M R ζ ω) := by
  classical
  rw [thresholdMomentFunctional]
  have hmeasure : (scaledClusterMeasure M R ζ ω) univ < ∞ := by
    rw [← finiteScaledClusterMeasure_coe_of_finite M (R := R) (ζ := ζ) ω hfin]
    exact (finiteScaledClusterMeasure M R ζ ω).prop.measure_univ_lt_top
  rw [dite_eq_left hmeasure]
  have hm : (⟨scaledClusterMeasure M R ζ ω, ⟨hmeasure⟩⟩ : FiniteMeasure (Ec M.d)) =
      finiteScaledClusterMeasure M R ζ ω := by
    apply FiniteMeasure.toMeasure_injective
    exact (finiteScaledClusterMeasure_coe_of_finite M (R := R) (ζ := ζ) ω hfin).symm
  rw [hm]

/-- **Exact finite-carrier adapter.** Above a positive mass threshold, the
finite-law integral is the literal `η⁻¹`-weighted uncut expectation of the
corresponding measure-valued threshold functional. Almost-sure critical
finiteness and measurability of the finite-cluster map remain explicit. -/
theorem integral_uncutThresholdLaw
    (M : SourceModelData) (ζ η : ℝ → ℝ) {lam : ℝ} (_hlam : 0 < lam)
    (hζη : ∀ R : ℝ, 0 < ζ R ∧ 0 ≤ η R)
    (hEmp : ∀ R : ℝ, Measurable (finiteScaledClusterMeasure M R (ζ R)))
    (hFinite : ∀ᵐ ω ∂M.criticalLaw, (cluster ω (0 : M.V)).Finite)
    [BorelSpace (FiniteMeasure (Ec M.d))]
    (g : ℝ →ᵇ ℝ) {n : ℕ} (φ : Fin n → Ec M.d →ᵇ ℝ≥0) (R : ℝ) :
    ∫ m, boundedMoment g φ m
        ∂(uncutThresholdLaw M ζ η R lam : Measure (FiniteMeasure (Ec M.d))) =
      uncutExpectation M ζ η (thresholdMomentFunctional lam g φ) R := by
  have hmap := setIntegral_map (μ := M.criticalLaw) (measurableSet_massBarrier lam)
    (continuous_boundedMoment g φ).aestronglyMeasurable (hEmp R).aemeasurable
  change _ = (η R)⁻¹ * _
  change (∫ m in massBarrier lam, boundedMoment g φ m ∂
    (ENNReal.ofReal (η R)⁻¹ •
      Measure.map (finiteScaledClusterMeasure M R (ζ R)) M.criticalLaw)) = _
  rw [Measure.restrict_smul, integral_smul_measure, hmap]
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (hζη R).2)]
  congr 1
  rw [← integral_indicator ((hEmp R) (measurableSet_massBarrier lam))]
  apply integral_congr_ae
  filter_upwards [hFinite] with ω hω
  rw [thresholdMomentFunctional_scaled_of_finite M g φ ω hω]
  by_cases hm : finiteScaledClusterMeasure M R (ζ R) ω ∈ massBarrier lam <;>
    simp [hm]

/-- **Coupling-derived uncut threshold moments.** `hDouble` is the fixed-cutoff
inner/outer input for each threshold functional; `hA`, `hCut`, and `hError`
concern one joint family at both marginals. No uncut moment or weak limit is an
input. The output is exactly the mixed-moment interface of the finite-measure
weak-convergence theorem. -/
theorem uncutThresholdMoments_tendsto_of_coupling
    (M : SourceModelData) [Nonempty (Fin M.d)] {D : SourceDisplacementRegime M}
    (N : CanonicalCandidate M D) (σInv ζ η : ℝ → ℝ)
    [BorelSpace (FiniteMeasure (Ec M.d))]
    (Q : ℝ → ℝ → Measure (Config M.V × Config M.V)) {lam : ℝ} (hlam : 0 < lam)
    (hζη : ∀ R : ℝ, 0 < ζ R ∧ 0 ≤ η R)
    (hEmp : ∀ R : ℝ, Measurable (finiteScaledClusterMeasure M R (ζ R)))
    (hFinite : ∀ᵐ ω ∂M.criticalLaw, (cluster ω (0 : M.V)).Finite)
    (hDouble : ∀ (g : ℝ →ᵇ ℝ), g 0 = 0 → ∀ (n : ℕ) (φ : Fin n → Ec M.d →ᵇ ℝ≥0),
      ∃ L : ℝ → ℝ,
        (∀ s, 0 < s → Tendsto
          (cutoffFunctionalExpectation M σInv ζ η (thresholdMomentFunctional lam g φ) s)
          atTop (𝓝 (L s))) ∧
        Tendsto L atTop (𝓝 (∫ m, boundedMoment g φ m
          ∂(canonicalThresholdLaw M N hlam : Measure (FiniteMeasure (Ec M.d))))))
    (hA : ∀ (g : ℝ →ᵇ ℝ), g 0 = 0 → ∀ (n : ℕ) (φ : Fin n → Ec M.d →ᵇ ℝ≥0) s R,
      pairedUncutExpectation M ζ η Q (thresholdMomentFunctional lam g φ) s R =
        uncutExpectation M ζ η (thresholdMomentFunctional lam g φ) R)
    (hCut : ∀ (g : ℝ →ᵇ ℝ), g 0 = 0 → ∀ (n : ℕ) (φ : Fin n → Ec M.d →ᵇ ℝ≥0) s R,
      pairedCutExpectation M ζ η Q (thresholdMomentFunctional lam g φ) s R =
        cutoffFunctionalExpectation M σInv ζ η (thresholdMomentFunctional lam g φ) s R)
    (hError : ∀ (g : ℝ →ᵇ ℝ), g 0 = 0 → ∀ (n : ℕ) (φ : Fin n → Ec M.d →ᵇ ℝ≥0)
      (ε : ℝ), 0 < ε → ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s ≥ s₀,
        ∀ᶠ R in atTop, dist
          (pairedUncutExpectation M ζ η Q (thresholdMomentFunctional lam g φ) s R)
          (pairedCutExpectation M ζ η Q (thresholdMomentFunctional lam g φ) s R) < ε) :
    ∀ (g : ℝ →ᵇ ℝ), g 0 = 0 → ∀ (n : ℕ) (φ : Fin n → Ec M.d →ᵇ ℝ≥0),
      Tendsto (fun R => ∫ m, boundedMoment g φ m
        ∂(uncutThresholdLaw M ζ η R lam : Measure (FiniteMeasure (Ec M.d)))) atTop
        (𝓝 (∫ m, boundedMoment g φ m
          ∂(canonicalThresholdLaw M N hlam : Measure (FiniteMeasure (Ec M.d))))) := by
  intro g hg n φ
  obtain ⟨L, hInner, hOuter⟩ := hDouble g hg n φ
  have hU := uncutExpectation_tendsto_of_cutoff_double_limit_and_coupling
    M σInv ζ η (thresholdMomentFunctional lam g φ) _ Q L hInner hOuter
    (hA g hg n φ) (hCut g hg n φ) (hError g hg n φ)
  apply hU.congr'
  filter_upwards with R
  exact (integral_uncutThresholdLaw M ζ η hlam hζη hEmp hFinite g φ R).symm

/-- **Conditional Theorem I.1.9, literal positive-threshold weak limit.**
All uncut mixed moments needed by the weak-convergence proof are obtained from
the supplied cutoff double limits and joint error above. The only additional
probabilistic input is normalized threshold tightness. -/
theorem theorem_I_1_9_threshold_of_cutoff_coupling
    (M : SourceModelData) [Nonempty (Fin M.d)] {D : SourceDisplacementRegime M}
    (N : CanonicalCandidate M D) (σInv ζ η : ℝ → ℝ)
    (Q : ℝ → ℝ → Measure (Config M.V × Config M.V)) {lam : ℝ} (hlam : 0 < lam)
    [BorelSpace (FiniteMeasure (Ec M.d))] [PolishSpace (FiniteMeasure (Ec M.d))]
    (hζη : ∀ R : ℝ, 0 < ζ R ∧ 0 ≤ η R)
    (hEmp : ∀ R : ℝ, Measurable (finiteScaledClusterMeasure M R (ζ R)))
    (hFinite : ∀ᵐ ω ∂M.criticalLaw, (cluster ω (0 : M.V)).Finite)
    (hTight : IsTightMeasureSet {ρ : Measure (FiniteMeasure (Ec M.d)) |
      ∃ R : ℝ, ((uncutThresholdLaw M ζ η R lam).normalize :
        Measure (FiniteMeasure (Ec M.d))) = ρ})
    (hDouble : ∀ (g : ℝ →ᵇ ℝ), g 0 = 0 → ∀ (n : ℕ) (φ : Fin n → Ec M.d →ᵇ ℝ≥0),
      ∃ L : ℝ → ℝ,
        (∀ s, 0 < s → Tendsto
          (cutoffFunctionalExpectation M σInv ζ η (thresholdMomentFunctional lam g φ) s)
          atTop (𝓝 (L s))) ∧
        Tendsto L atTop (𝓝 (∫ m, boundedMoment g φ m
          ∂(canonicalThresholdLaw M N hlam : Measure (FiniteMeasure (Ec M.d))))))
    (hA : ∀ (g : ℝ →ᵇ ℝ), g 0 = 0 → ∀ (n : ℕ) (φ : Fin n → Ec M.d →ᵇ ℝ≥0) s R,
      pairedUncutExpectation M ζ η Q (thresholdMomentFunctional lam g φ) s R =
        uncutExpectation M ζ η (thresholdMomentFunctional lam g φ) R)
    (hCut : ∀ (g : ℝ →ᵇ ℝ), g 0 = 0 → ∀ (n : ℕ) (φ : Fin n → Ec M.d →ᵇ ℝ≥0) s R,
      pairedCutExpectation M ζ η Q (thresholdMomentFunctional lam g φ) s R =
        cutoffFunctionalExpectation M σInv ζ η (thresholdMomentFunctional lam g φ) s R)
    (hError : ∀ (g : ℝ →ᵇ ℝ), g 0 = 0 → ∀ (n : ℕ) (φ : Fin n → Ec M.d →ᵇ ℝ≥0)
      (ε : ℝ), 0 < ε → ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s ≥ s₀,
        ∀ᶠ R in atTop, dist
          (pairedUncutExpectation M ζ η Q (thresholdMomentFunctional lam g φ) s R)
          (pairedCutExpectation M ζ η Q (thresholdMomentFunctional lam g φ) s R) < ε) :
    Tendsto (fun R => uncutThresholdLaw M ζ η R lam) atTop
      (𝓝 (canonicalThresholdLaw M N hlam)) := by
  exact theorem_I_1_9_weakThreshold_conditional M N ζ η hlam hTight
    (uncutThresholdMoments_tendsto_of_coupling M N σInv ζ η Q hlam hζη hEmp hFinite
      hDouble hA hCut hError)



/- BEGIN consolidated component: FinalAssembly.lean -/

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis
open PercLib.CriticalLRP.I117.RandomMeasure
open UltraM6

/-- The three exact asymptotic alternatives printed in Theorem I.1.9. -/
def FarScaleAsymptotics (M : SourceModelData) (ζ η : ℝ → ℝ) : Prop :=
  ((2 < M.α → 6 < M.d → ∃ cζ cη : ℝ, 0 < cζ ∧ 0 < cη ∧
      ζ ~[atTop] (fun R => cζ * R ^ (4 : ℝ)) ∧
      η ~[atTop] (fun R => cη * R ^ (-2 : ℝ))) ∧
  (M.α = 2 → 6 ≤ M.d → ∃ cζ cη : ℝ, 0 < cζ ∧ 0 < cη ∧
      ζ ~[atTop] (fun R => cζ * R ^ (4 : ℝ) * (Real.log R) ^ (-2 : ℝ)) ∧
      η ~[atTop] (fun R => cη * R ^ (-2 : ℝ) * Real.log R)) ∧
  (M.α < 2 → 3 * M.α < (M.d : ℝ) → ∃ cζ cη : ℝ, 0 < cζ ∧ 0 < cη ∧
      ζ ~[atTop] (fun R => cζ * R ^ (2 * M.α : ℝ)) ∧
      η ~[atTop] (fun R => cη * R ^ (-M.α : ℝ))))

/-- The high-effective-dimensional scale and regime package. This is an input
from the preceding scale theorem, not a consequence claimed here. -/
structure FarScalePackage (M : SourceModelData) (ζ η : ℝ → ℝ) where
  regime : HD M
  zeta_tendsto : Tendsto ζ atTop atTop
  eta_tendsto : Tendsto η atTop (𝓝 0)
  asymptotics : FarScaleAsymptotics M ζ η

/-- All non-scale inputs to the conditional threshold assembly, indexed by a
fixed positive `lam`. The `doubleLimit` field is explicitly on the cutoff side
and its target is a fixed canonical moment integral. The `uncutMarginal` and
`cutoffMarginal` fields identify two coordinates of one `Q`; neither computes
that target functional in terms of the uncut law. -/
structure ThresholdCouplingInputs (M : SourceModelData) [Nonempty (Fin M.d)]
    {D : SourceDisplacementRegime M} (N : CanonicalCandidate M D) (σInv : ℝ → ℝ)
    [BorelSpace (FiniteMeasure (Ec M.d))] [PolishSpace (FiniteMeasure (Ec M.d))]
    (ζ η : ℝ → ℝ) (Q : ℝ → ℝ → Measure (Config M.V × Config M.V))
    {lam : ℝ} (hlam : 0 < lam) where
  nonneg : ∀ R : ℝ, 0 < ζ R ∧ 0 ≤ η R
  empirical_measurable : ∀ R : ℝ, Measurable (finiteScaledClusterMeasure M R (ζ R))
  critical_finite : ∀ᵐ ω ∂M.criticalLaw, (cluster ω (0 : M.V)).Finite
  tight : IsTightMeasureSet {ρ : Measure (FiniteMeasure (Ec M.d)) |
    ∃ R : ℝ, ((uncutThresholdLaw M ζ η R lam).normalize :
      Measure (FiniteMeasure (Ec M.d))) = ρ}
  doubleLimit : ∀ (g : ℝ →ᵇ ℝ), g 0 = 0 → ∀ (n : ℕ) (φ : Fin n → Ec M.d →ᵇ ℝ≥0),
    ∃ L : ℝ → ℝ,
      (∀ s, 0 < s → Tendsto
        (cutoffFunctionalExpectation M σInv ζ η (thresholdMomentFunctional lam g φ) s)
        atTop (𝓝 (L s))) ∧
      Tendsto L atTop (𝓝 (∫ m, boundedMoment g φ m
        ∂(canonicalThresholdLaw M N hlam : Measure (FiniteMeasure (Ec M.d)))))
  uncutMarginal : ∀ (g : ℝ →ᵇ ℝ), g 0 = 0 → ∀ (n : ℕ)
    (φ : Fin n → Ec M.d →ᵇ ℝ≥0) s R,
    pairedUncutExpectation M ζ η Q (thresholdMomentFunctional lam g φ) s R =
      uncutExpectation M ζ η (thresholdMomentFunctional lam g φ) R
  cutoffMarginal : ∀ (g : ℝ →ᵇ ℝ), g 0 = 0 → ∀ (n : ℕ)
    (φ : Fin n → Ec M.d →ᵇ ℝ≥0) s R,
    pairedCutExpectation M ζ η Q (thresholdMomentFunctional lam g φ) s R =
      cutoffFunctionalExpectation M σInv ζ η (thresholdMomentFunctional lam g φ) s R
  error : ∀ (g : ℝ →ᵇ ℝ), g 0 = 0 → ∀ (n : ℕ) (φ : Fin n → Ec M.d →ᵇ ℝ≥0)
    (ε : ℝ), 0 < ε → ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s ≥ s₀,
      ∀ᶠ R in atTop, dist
        (pairedUncutExpectation M ζ η Q (thresholdMomentFunctional lam g φ) s R)
        (pairedCutExpectation M ζ η Q (thresholdMomentFunctional lam g φ) s R) < ε

/-- **Complete conditional I.1.9 assembly at a positive threshold.** The
high-dimensional regime, scale limits and three-branch asymptotics are returned
unchanged from the preceding scale package. The genuinely new mathematical
conclusion is the actual finite-random-measure weak limit of the uncut source
law to the spatially identified canonical candidate. -/
theorem theorem_I_1_9_conditional
    (M : SourceModelData) [Nonempty (Fin M.d)] {D : SourceDisplacementRegime M}
    (N : CanonicalCandidate M D) (ζ η : ℝ → ℝ) (S : FarScalePackage M ζ η)
    (σInv : ℝ → ℝ) [BorelSpace (FiniteMeasure (Ec M.d))]
    [PolishSpace (FiniteMeasure (Ec M.d))]
    (Q : ℝ → ℝ → Measure (Config M.V × Config M.V)) {lam : ℝ} (hlam : 0 < lam)
    (I : ThresholdCouplingInputs M N σInv ζ η Q hlam) :
    Tendsto ζ atTop atTop ∧ Tendsto η atTop (𝓝 0) ∧ FarScaleAsymptotics M ζ η ∧
      Tendsto (fun R => uncutThresholdLaw M ζ η R lam) atTop
        (𝓝 (canonicalThresholdLaw M N hlam)) := by
  refine ⟨S.zeta_tendsto, S.eta_tendsto, S.asymptotics, ?_⟩
  exact theorem_I_1_9_threshold_of_cutoff_coupling M N σInv ζ η Q hlam
    I.nonneg I.empirical_measurable I.critical_finite I.tight I.doubleLimit
    I.uncutMarginal I.cutoffMarginal I.error

/-- The weak-limit component of `theorem_I_1_9_conditional`. -/
theorem theorem_I_1_9_weak_only
    (M : SourceModelData) [Nonempty (Fin M.d)] {D : SourceDisplacementRegime M}
    (N : CanonicalCandidate M D) (ζ η : ℝ → ℝ) (S : FarScalePackage M ζ η)
    (σInv : ℝ → ℝ) [BorelSpace (FiniteMeasure (Ec M.d))]
    [PolishSpace (FiniteMeasure (Ec M.d))]
    (Q : ℝ → ℝ → Measure (Config M.V × Config M.V)) {lam : ℝ} (hlam : 0 < lam)
    (I : ThresholdCouplingInputs M N σInv ζ η Q hlam) :
    Tendsto (fun R => uncutThresholdLaw M ζ η R lam) atTop
      (𝓝 (canonicalThresholdLaw M N hlam)) :=
  (theorem_I_1_9_conditional M N ζ η S σInv Q hlam I).2.2.2

/-- The I.1.9 capstone at production's literal standard shift coupling. The
cutoff index of its first marginal is exactly `σInv (s * R)`. -/
theorem theorem_I_1_9_standardCoupling
    (M : SourceModelData) [Nonempty (Fin M.d)] {D : SourceDisplacementRegime M}
    (N : CanonicalCandidate M D) (ζ η : ℝ → ℝ) (S : FarScalePackage M ζ η)
    (σInv : ℝ → ℝ) [BorelSpace (FiniteMeasure (Ec M.d))]
    [PolishSpace (FiniteMeasure (Ec M.d))] {lam : ℝ} (hlam : 0 < lam)
    (I : ThresholdCouplingInputs M N σInv ζ η
      (fun s R => standardCutoffCoupling M (σInv (s * R))) hlam) :
    Tendsto ζ atTop atTop ∧ Tendsto η atTop (𝓝 0) ∧ FarScaleAsymptotics M ζ η ∧
      Tendsto (fun R => uncutThresholdLaw M ζ η R lam) atTop
        (𝓝 (canonicalThresholdLaw M N hlam)) := by
  exact theorem_I_1_9_conditional M N ζ η S σInv
    (fun s R => standardCutoffCoupling M (σInv (s * R))) hlam I

end PercLib.CriticalLRP.LevyAnalysis.I109

end

#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I109.tendsto_uncut_of_coupled_marginals
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I109.uncutExpectation_tendsto_of_cutoff_double_limit_and_coupling
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I109.uncut_singleObservable_tendsto_of_I533_and_coupling
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I109.tendsto_finiteThreshold_of_moments
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I109.finiteScaledClusterMeasure_mass
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I109.finiteScaledClusterMeasure_mem_massBarrier
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I109.ae_massRamp_restrict
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I109.theorem_I_1_9_weakThreshold_conditional
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I109.integral_uncutThresholdLaw
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I109.uncutThresholdMoments_tendsto_of_coupling
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I109.theorem_I_1_9_threshold_of_cutoff_coupling
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I109.theorem_I_1_9_conditional
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I109.theorem_I_1_9_weak_only
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I109.theorem_I_1_9_standardCoupling
