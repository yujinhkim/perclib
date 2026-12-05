module

public import PercLib.CriticalLRP.Analysis.Cutoff.I48Source
public import PercLib.CriticalLRP.Analysis.Cutoff.SecondMoment.Binomial
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.SourceCutoffAllMoments
public import PercLib.CriticalLRP.MomentMonotonicity.SourceModelCutoffLimit
public import PercLib.CriticalLRP.Models.BinaryTree.CriticalPoint.Defs
public import PercLib.CriticalLRP.MomentMonotonicity.ReducedMomentTransfer

/-!
# Arbitrary-intensity cutoff model data and binomial mass transport

This file integrates the accepted arbitrary-intensity cutoff-law, all-moment and
mass-transport packet from `.ultramath/smx5txl2f/m3`.  The laws are the actual
`longRangeMeasure (M.cutKernel r) ... β` laws, not a finite-window replacement.
-/

/-!
# Arbitrary-intensity cutoff data and first-moment Russo analysis.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false


/-! ## Accepted m3/Defs.lean -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration

open PercLib.CriticalLRP

namespace SourceModelData

variable (M : SourceModelData)

/-- The arbitrary-intensity cutoff edge profile. -/
def cutProbI41 (β : ℝ≥0) (r : ℝ) : Sym2 M.V → unitInterval :=
  bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) β

/-- The source cutoff law at an arbitrary intensity. -/
def cutLawAt (β : ℝ≥0) (r : ℝ) : Measure (Config M.V) :=
  longRangeMeasure (M.cutKernel r) (M.cutKernel_nonneg r) β

instance instIsProbabilityMeasureCutLawAt (β : ℝ≥0) (r : ℝ) :
    IsProbabilityMeasure (M.cutLawAt β r) := by
  rw [cutLawAt, longRangeMeasure]
  infer_instance

/- The ordinary cluster-volume moment reuses the existing `cutMomentAt` export from
`Models.BinaryTree.CriticalPoint.Defs`; unfolding `cutLawAt` identifies it exactly. -/

/-- The inherited arbitrary-intensity moment is also the cluster-volume integral
relative to this module's named cutoff law. -/
theorem cutMomentAt_eq_lintegral_cutLawAt (β : ℝ≥0) (p : ℕ) (r : ℝ) :
    M.cutMomentAt β p r = ∫⁻ ω, clusterVol ω (0 : M.V) ^ p ∂(M.cutLawAt β r) := by
  rw [SourceModelData.cutMomentAt, SourceModelData.cutLawAt]

/-- The real-valued cutoff moment, finite whenever `cutMomentAt` is finite. -/
abbrev cutMomentRealAt (β : ℝ≥0) (p : ℕ) (r : ℝ) : ℝ :=
  (M.cutMomentAt β p r).toReal

end SourceModelData

end PercLib.CriticalLRP.Orchestration

namespace PercLib.CriticalLRP.PivotFlux

open Orchestration

variable {M : SourceModelData}

/-- The excluded window sum of the `k`-th cluster powers.  The predicate is part of the
configuration-independent spatial window; exclusion is from the root cluster. -/
def i41Window (q : M.V → Prop) (k : ℕ) (ω : Config M.V) : ℝ≥0∞ := by
  classical
  exact ∑' y : M.V, (if q y then 1 else 0) *
    configIndicator {ω' : Config M.V | ¬ Connects ω' (0 : M.V) y} ω *
      clusterVol ω y ^ k

/-- One unnormalised source summand, before its binomial coefficient is applied. -/
def i41Term (μ : Measure (Config M.V)) (q : M.V → Prop) (m k : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, clusterVol ω (0 : M.V) ^ m * i41Window q k ω ∂μ

/-- The exact all-order binomial right-hand side from Lemma I.4.1, divided by
`β |J'(r)|`. -/
def i41RHS (μ : Measure (Config M.V)) (q : M.V → Prop) (p : ℕ) : ℝ≥0∞ :=
  ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) * i41Term μ q (ℓ + 1) (p - ℓ)

/-- The closed source ball predicate. -/
def i41Closed (M : SourceModelData) (r : ℝ) : M.V → Prop :=
  fun y => M.S.ρ (toVec y) ≤ r

/-- The strict source ball predicate used on the left of an activation corner. -/
def i41Strict (M : SourceModelData) (r : ℝ) : M.V → Prop :=
  fun y => M.S.ρ (toVec y) < r

/-- The distance shell activated exactly at radius `r`. -/
def i41Shell (M : SourceModelData) (r : ℝ) : M.V → Prop :=
  fun y => M.S.ρ (toVec y) = r

/-- The real coefficient multiplying the closed source RHS in a Russo derivative. -/
def i41Rate (M : SourceModelData) (β : ℝ≥0) (p : ℕ) (r : ℝ) : ℝ :=
  (β : ℝ) * |deriv M.K r| * (i41RHS (M.cutLawAt β r) (i41Closed M r) p).toReal

end PercLib.CriticalLRP.PivotFlux

end


/-! ## Accepted m3/Basic.lean -/

@[expose] public section

noncomputable section

open MeasureTheory unitInterval
open scoped ENNReal NNReal BigOperators Topology

namespace PercLib.CriticalLRP.Orchestration

open PercLib.CriticalLRP

namespace SourceModelData

variable (M : SourceModelData)

/-- At the critical intensity the new intensity-indexed law is exactly production's law. -/
theorem cutLawAt_betaCrit (r : ℝ) : M.cutLawAt M.betaCrit r = M.cutLaw r := rfl

/- `cutMomentAt_betaCrit` is supplied by the shared arbitrary-intensity definition import. -/

/-- Arbitrary-intensity cutoff probabilities are translation invariant. -/
theorem cutEdgeProbAt_shift (β : ℝ≥0) (r : ℝ) (a : M.V) (e : Sym2 M.V) :
    M.cutProbI41 β r (Sym2.map (fun x => x + a) e) = M.cutProbI41 β r e := by
  exact bernoulliEdgeProb_shift (fun a e => M.cutKernel_shift r a e)
    (M.cutKernel_nonneg r) β a e

/-- The arbitrary-intensity cutoff law is translation invariant. -/
theorem cutLawAt_map_shiftConfig (β : ℝ≥0) (r : ℝ) (a : M.V) :
    (M.cutLawAt β r).map (shiftConfig a) = M.cutLawAt β r := by
  rw [cutLawAt, longRangeMeasure]
  exact edgeMeasure_shift_invariant _ (fun a e => M.cutEdgeProbAt_shift β r a e) a

/-- Cutoff moments are nondecreasing in radius at every intensity and order. -/
theorem cutMomentAt_monotone (β : ℝ≥0) (p : ℕ) :
    Monotone fun r : ℝ => M.cutMomentAt β p r := by
  exact monotone_lintegral_clusterVol_pow_cutRadialSym M.S M.K_antitone β 0 p

/-- Finiteness at the larger endpoint makes the real cutoff moments nondecreasing. -/
theorem cutMomentRealAt_monotone (β : ℝ≥0) (p : ℕ)
    (hfin : ∀ r : ℝ, M.cutMomentAt β p r ≠ ⊤) :
    Monotone fun r : ℝ => M.cutMomentRealAt β p r := by
  intro r r' hrr'
  exact ENNReal.toReal_mono (hfin r') (M.cutMomentAt_monotone β p hrr')

/-- Every real cutoff moment has a two-sided real derivative almost everywhere, once it is
finite at every radius.  The derivative value is deliberately not identified with a flux here. -/
theorem ae_exists_hasDerivAt_cutMomentRealAt (β : ℝ≥0) (p : ℕ)
    (hfin : ∀ r : ℝ, M.cutMomentAt β p r ≠ ⊤) :
    ∀ᵐ r : ℝ, ∃ L : ℝ, HasDerivAt (fun s => M.cutMomentRealAt β p s) L r := by
  have hmono := M.cutMomentRealAt_monotone β p hfin
  filter_upwards [hmono.ae_hasDerivAt] with r hr
  exact ⟨_, hr⟩

/-- On the positive radius ray, local finiteness is enough for the almost-everywhere derivative;
no assertion about nonpositive radii is needed. -/
theorem ae_exists_hasDerivAt_cutMomentRealAt_Ioi (β : ℝ≥0) (p : ℕ)
    (hfin : ∀ r ∈ Set.Ioi (0 : ℝ), M.cutMomentAt β p r ≠ ⊤) :
    ∀ᵐ r ∂(volume.restrict (Set.Ioi 0)),
      ∃ L : ℝ, HasDerivAt (fun s => M.cutMomentRealAt β p s) L r := by
  have hmono : MonotoneOn (fun r : ℝ => M.cutMomentRealAt β p r) (Set.Ioi 0) := by
    intro a ha b hb hab
    exact ENNReal.toReal_mono (hfin b hb) (M.cutMomentAt_monotone β p hab)
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hmono.ae_differentiableWithinAt_of_mem] with r hr hpos
  have hd := (hr hpos).differentiableAt (isOpen_Ioi.mem_nhds hpos)
  exact ⟨_, hd.hasDerivAt⟩

/-- The derivative-free differentiation form of the preceding result. -/
theorem ae_differentiableAt_cutMomentRealAt (β : ℝ≥0) (p : ℕ)
    (hfin : ∀ r : ℝ, M.cutMomentAt β p r ≠ ⊤) :
    ∀ᵐ r : ℝ, DifferentiableAt ℝ (fun s => M.cutMomentRealAt β p s) r := by
  filter_upwards [M.ae_exists_hasDerivAt_cutMomentRealAt β p hfin] with r hr
  obtain ⟨L, hL⟩ := hr
  exact hL.differentiableAt

/-- The all-order ordinary atlas bound at arbitrary intensity and arbitrary normalized norm. -/
theorem cutMomentAt_le_dfactorial (β : ℝ≥0) (r : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    M.cutMomentAt β q r ≤ (VolumeMoments.M (q - 1) : ℝ≥0∞) *
      (M.cutMomentAt β 1 r) ^ (2 * q - 1) := by
  let π := M.cutProbI41 β r
  have hmean : I417.meanVol π (0 : M.V) = M.cutMomentAt β 1 r := by
    rw [I417.meanVol, I417.tsum_connSet_eq_lintegral]
    simp only [π, cutMomentAt, cutProbI41, longRangeMeasure, pow_one]
  have h := CanonAtlas.Measure.lintegral_cardFun_pow_le_dfactorial_of_transitive π
    (fun e => bernoulliEdgeProb_lt_one (M.cutKernel_nonneg r) β e) hq (0 : M.V) ?_
  · rw [hmean] at h
    change (∫⁻ ω, clusterVol ω (0 : M.V) ^ q ∂(edgeMeasure π)) ≤ _
    simpa only [π, Percolation.cardFun_eq_encard, ← clusterVol_eq_encard] using h
  · intro v
    let g : M.V ≃ M.V := Equiv.addRight v
    refine ⟨g, ?_, ?_⟩
    · intro e
      induction e using Sym2.ind with
      | _ a b =>
          simpa only [Sym2.map_mk, Equiv.coe_addRight, g, π] using
            M.cutEdgeProbAt_shift β r v s(a,b)
    · simp [g]

/-- A finite first cutoff moment at arbitrary intensity gives every higher moment there. -/
theorem cutMomentAt_ne_top_of_one (β : ℝ≥0) (r : ℝ)
    (h1 : M.cutMomentAt β 1 r ≠ ⊤) (q : ℕ) : M.cutMomentAt β q r ≠ ⊤ := by
  by_cases hq : 1 ≤ q
  · refine ne_top_of_le_ne_top ?_ (M.cutMomentAt_le_dfactorial β r hq)
    exact ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top h1)
  · have hq0 : q = 0 := by omega
    subst q
    simp [SourceModelData.cutMomentAt]

/-- Translation invariance of every ordinary moment at an arbitrary vertex. -/
theorem lintegral_clusterVol_pow_vertex_at (β : ℝ≥0) (r : ℝ) (x : M.V) (p : ℕ) :
    ∫⁻ ω, clusterVol ω x ^ p ∂(M.cutLawAt β r) = M.cutMomentAt β p r := by
  have hlin : ∫⁻ ω, clusterVol ω x ^ p ∂((M.cutLawAt β r).map (shiftConfig x)) =
      ∫⁻ ω, clusterVol (shiftConfig x ω) x ^ p ∂(M.cutLawAt β r) :=
    lintegral_map ((measurable_clusterVol x).pow_const p) (measurable_shiftConfig x)
  have key : ∫⁻ ω, clusterVol (shiftConfig x ω) x ^ p ∂(M.cutLawAt β r) =
      ∫⁻ ω, clusterVol ω x ^ p ∂(M.cutLawAt β r) := by
    rw [← hlin, M.cutLawAt_map_shiftConfig β r x]
  rw [cutMomentAt, ← key]
  refine lintegral_congr fun ω => ?_
  have hcv : clusterVol (shiftConfig x ω) x = clusterVol ω (0 : M.V) := by
    have h := M.clusterVol_shiftConfig x ω (0 : M.V)
    simpa using h
  rw [hcv]

/-- A finite first cutoff moment makes every cluster almost surely finite simultaneously. -/
theorem ae_clusterVol_ne_top_at (β : ℝ≥0) (r : ℝ)
    (h1 : M.cutMomentAt β 1 r ≠ ⊤) :
    ∀ᵐ ω ∂(M.cutLawAt β r), ∀ v : M.V, clusterVol ω v ≠ ⊤ := by
  rw [ae_all_iff]
  intro v
  refine (ae_lt_top (measurable_clusterVol v) ?_).mono fun ω hω => hω.ne
  have hv := M.lintegral_clusterVol_pow_vertex_at β r v 1
  simp only [pow_one] at hv
  rw [hv]
  exact h1

/-- The source sharpness input gives all critical cutoff moment orders, not only orders up to
four.  This upgrades the previously separate first-moment and tree-atlas dependencies. -/
theorem cutMoment_ne_top_of_subcritical_first_all (M : SourceModelData)
    (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤)
    (p : ℕ) {r : ℝ} (hr : 0 < r) : M.cutMoment p r ≠ ⊤ := by
  refine cutMoment_ne_top_of_one M r ?_ p
  rw [M.cutMoment_one_eq_cutMassAt r]
  exact M.cutMassAt_ne_top_of_subcritical hβ hsub hr

end SourceModelData

end PercLib.CriticalLRP.Orchestration

namespace PercLib.CriticalLRP.PivotFlux

open Orchestration

variable {M : SourceModelData}

/-- Excluded window sums are measurable for every spatial predicate and every power. -/
theorem measurable_i41Window (q : M.V → Prop) (k : ℕ) :
    Measurable fun ω : Config M.V => i41Window q k ω := by
  apply Measurable.tsum
  intro y
  exact (measurable_const.mul
    (measurable_configIndicator (measurableSet_connects (0 : M.V) y).compl)).mul
      ((measurable_clusterVol y).pow_const k)

/-- Every unnormalised source summand is measurable. -/
theorem measurable_i41TermIntegrand (q : M.V → Prop) (m k : ℕ) :
    Measurable fun ω : Config M.V =>
      clusterVol ω (0 : M.V) ^ m * i41Window q k ω :=
  ((measurable_clusterVol (0 : M.V)).pow_const m).mul (measurable_i41Window q k)

/-- The closed source window is definitionally the indicator used by the raw mass-transport
weight. -/
theorem i41Window_closed (M : SourceModelData) (r : ℝ) (k : ℕ) (ω : Config M.V) :
    i41Window (i41Closed M r) k ω =
      ∑' y : M.V, (if M.S.ρ (toVec y) ≤ r then 1 else 0) *
        configIndicator {ω' : Config M.V | ¬ Connects ω' (0 : M.V) y} ω *
          clusterVol ω y ^ k := by
  classical
  rfl

/-- Closed windows split into the strict interior and the exact activation shell. -/
theorem i41Window_closed_eq_strict_add_shell (M : SourceModelData) (r : ℝ) (k : ℕ)
    (ω : Config M.V) :
    i41Window (i41Closed M r) k ω =
      i41Window (i41Strict M r) k ω + i41Window (i41Shell M r) k ω := by
  classical
  unfold i41Window
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro y
  by_cases hlt : M.S.ρ (toVec y) < r
  · have hle : M.S.ρ (toVec y) ≤ r := hlt.le
    have hne : M.S.ρ (toVec y) ≠ r := ne_of_lt hlt
    simp [i41Closed, i41Strict, i41Shell, hlt, hle, hne]
  · by_cases heq : M.S.ρ (toVec y) = r
    · simp [i41Closed, i41Strict, i41Shell, heq]
    · have hnle : ¬ M.S.ρ (toVec y) ≤ r := fun h => hlt (lt_of_le_of_ne h heq)
      simp [i41Closed, i41Strict, i41Shell, hlt, heq, hnle]

/-- Each source summand splits into its strict and shell parts. -/
theorem i41Term_closed_eq_strict_add_shell (M : SourceModelData)
    (μ : Measure (Config M.V)) (r : ℝ) (m k : ℕ) :
    i41Term μ (i41Closed M r) m k =
      i41Term μ (i41Strict M r) m k + i41Term μ (i41Shell M r) m k := by
  unfold i41Term
  rw [← lintegral_add_left (measurable_i41TermIntegrand (i41Strict M r) m k)]
  apply lintegral_congr
  intro ω
  rw [← mul_add, i41Window_closed_eq_strict_add_shell]

/-- The complete all-order RHS splits exactly into strict and shell contributions. -/
theorem i41RHS_closed_eq_strict_add_shell (M : SourceModelData)
    (μ : Measure (Config M.V)) (r : ℝ) (p : ℕ) :
    i41RHS μ (i41Closed M r) p =
      i41RHS μ (i41Strict M r) p + i41RHS μ (i41Shell M r) p := by
  unfold i41RHS
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  rw [← mul_add, i41Term_closed_eq_strict_add_shell]

/-- At a positive off-attained radius, the shell predicate is empty. -/
theorem i41Window_shell_eq_zero_of_notMem_attained (M : SourceModelData) {r : ℝ}
    (hr : 0 < r) (hoff : r ∉ M.attainedRadii) (k : ℕ) (ω : Config M.V) :
    i41Window (i41Shell M r) k ω = 0 := by
  classical
  unfold i41Window
  refine ENNReal.tsum_eq_zero.mpr ?_
  intro y
  have hne : M.S.ρ (toVec y) ≠ r := by
    intro heq
    have hy : y ≠ 0 := by
      intro hy
      subst y
      have hz : toVec (0 : M.V) = 0 := by
        funext i
        simp [toVec]
      have hzero : M.S.ρ (toVec (0 : M.V)) = 0 := by rw [hz, M.S.ρ_zero]
      rw [hzero] at heq
      linarith
    apply hoff
    apply M.mem_attainedRadii.mpr
    refine ⟨y, hy, ?_⟩
    rw [M.S.dist_zero_right]
    exact heq
  simp [i41Shell, hne]

/-- Off attained radii the strict and closed RHS functionals coincide. -/
theorem i41RHS_strict_eq_closed_of_notMem_attained (M : SourceModelData)
    (μ : Measure (Config M.V)) {r : ℝ} (hr : 0 < r) (hoff : r ∉ M.attainedRadii) (p : ℕ) :
    i41RHS μ (i41Strict M r) p = i41RHS μ (i41Closed M r) p := by
  rw [i41RHS_closed_eq_strict_add_shell]
  have hs : i41RHS μ (i41Shell M r) p = 0 := by
    unfold i41RHS i41Term
    simp [i41Window_shell_eq_zero_of_notMem_attained M hr hoff]
  rw [hs, add_zero]

end PercLib.CriticalLRP.PivotFlux

end


/-! ## Accepted m3/Binomial.lean -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace PercLib.CriticalLRP.PivotFlux

open Orchestration

variable (M : SourceModelData)

/-- Translation invariance of the general-order weight in expectation, for an arbitrary
translation-invariant law on the source configurations. -/
theorem integral_binomWeight_shift_of_translationInvariant
    (μ : Measure (Config M.V)) (hμ : ∀ t : M.V, μ.map (shiftConfig t) = μ)
    (p : ℕ) (r : ℝ) (a b c t : M.V) :
    ∫⁻ ω, binomWeight M p r ω (a + t) (b + t) (c + t) ∂μ =
      ∫⁻ ω, binomWeight M p r ω a b c ∂μ := by
  calc
    ∫⁻ ω, binomWeight M p r ω (a + t) (b + t) (c + t) ∂μ =
        ∫⁻ ω, binomWeight M p r (shiftConfig (-t) ω) a b c ∂μ := by
      refine lintegral_congr fun ω => ?_
      simpa using (binomWeight_shift M p r (-t) ω (a + t) (b + t) (c + t)).symm
    _ = ∫⁻ ω, binomWeight M p r ω a b c ∂(μ.map (shiftConfig (-t))) := by
      rw [lintegral_map (measurable_binomWeight M p r a b c) (measurable_shiftConfig (-t))]
    _ = _ := by rw [hμ (-t)]

/-- The general-order mass-transport identity at an arbitrary translation-invariant law. -/
theorem massTransport_binom_of_translationInvariant
    (μ : Measure (Config M.V)) (hμ : ∀ t : M.V, μ.map (shiftConfig t) = μ)
    (p : ℕ) (r : ℝ) :
    (∑' b : M.V, ∑' c : M.V, ∫⁻ ω, binomWeight M p r ω 0 b c ∂μ) =
      ∑' a : M.V, ∑' c : M.V, ∫⁻ ω, binomWeight M p r ω a 0 c ∂μ :=
  tsum_mass_transport₃ (fun a b c => ∫⁻ ω, binomWeight M p r ω a b c ∂μ)
    (fun a b c t => integral_binomWeight_shift_of_translationInvariant M μ hμ p r a b c t)

/-- The raw paper double sum and its rooted form have the same expectation at every
translation-invariant law. -/
theorem lintegral_paperSumP_eq_rooted_of_translationInvariant
    (μ : Measure (Config M.V)) (hμ : ∀ t : M.V, μ.map (shiftConfig t) = μ)
    (p : ℕ) (r : ℝ) :
    ∫⁻ ω, paperSumP M p r ω ∂μ = ∫⁻ ω, rootedSumP M p r ω ∂μ := by
  unfold paperSumP
  calc
    ∫⁻ ω, (∑' b : M.V, ∑' c : M.V, binomWeight M p r ω 0 b c) ∂μ =
        ∑' b : M.V, ∑' c : M.V, ∫⁻ ω, binomWeight M p r ω 0 b c ∂μ :=
      lintegral_paperSumP M μ p r
    _ = ∑' a : M.V, ∑' c : M.V, ∫⁻ ω, binomWeight M p r ω a 0 c ∂μ :=
      massTransport_binom_of_translationInvariant M μ hμ p r
    _ = ∫⁻ ω, (∑' a : M.V, ∑' c : M.V, binomWeight M p r ω a 0 c) ∂μ :=
      (lintegral_rootedP M μ p r).symm
    _ = ∫⁻ ω, rootedSumP M p r ω ∂μ :=
      lintegral_congr fun ω => tsum_tsum_binomWeight_eq M p r ω

/-- Pointwise all-order binomial expansion in the exact closed source window. -/
theorem rootedSumP_eq_i41Sum_of_finite (p : ℕ) (r : ℝ) (ω : Config M.V)
    (hfin : ∀ v : M.V, clusterVol ω v ≠ ⊤) :
    rootedSumP M p r ω =
      ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) * clusterVol ω (0 : M.V) ^ (ℓ + 1) *
        i41Window (i41Closed M r) (p - ℓ) ω := by
  classical
  set V0 : ℝ := clusterVolR ω (0 : M.V)
  let A : M.V → ℝ≥0∞ := fun y =>
    (if M.S.ρ (toVec y) ≤ r then 1 else 0) *
      configIndicator {ω' : Config M.V | ¬ Connects ω' (0 : M.V) y} ω
  have h0 : clusterVol ω (0 : M.V) = ENNReal.ofReal V0 :=
    BinomialI41.clusterVol_eq_ofReal_clusterVolR (hfin 0)
  have hy : ∀ y : M.V, clusterVol ω y = ENNReal.ofReal (clusterVolR ω y) := fun y =>
    BinomialI41.clusterVol_eq_ofReal_clusterVolR (hfin y)
  have step1 : rootedSumP M p r ω =
      ENNReal.ofReal V0 * ∑' y : M.V, A y *
        ENNReal.ofReal ((V0 + clusterVolR ω y) ^ p - V0 ^ p) := by
    unfold rootedSumP
    rw [h0]
  have step2 : ENNReal.ofReal V0 * ∑' y : M.V, A y *
        ENNReal.ofReal ((V0 + clusterVolR ω y) ^ p - V0 ^ p) =
      ∑' y : M.V, A y * (ENNReal.ofReal V0 *
        ENNReal.ofReal ((V0 + clusterVolR ω y) ^ p - V0 ^ p)) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    ac_rfl
  have step3 : ∀ y : M.V, A y * (ENNReal.ofReal V0 *
        ENNReal.ofReal ((V0 + clusterVolR ω y) ^ p - V0 ^ p)) =
      A y * ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) * ENNReal.ofReal V0 ^ (ℓ + 1) *
        ENNReal.ofReal (clusterVolR ω y) ^ (p - ℓ) := by
    intro y
    rw [BinomialI41.ofReal_mul_pow_sub_pow V0 (clusterVolR ω y)
      (clusterVolR_nonneg ω (0 : M.V)) (clusterVolR_nonneg ω y) p]
  have step4 : (∑' y : M.V, A y * ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) *
        ENNReal.ofReal V0 ^ (ℓ + 1) * ENNReal.ofReal (clusterVolR ω y) ^ (p - ℓ)) =
      ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) * ENNReal.ofReal V0 ^ (ℓ + 1) *
        ∑' y : M.V, A y * ENNReal.ofReal (clusterVolR ω y) ^ (p - ℓ) := by
    have hdist : ∀ y : M.V, A y * ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) *
          ENNReal.ofReal V0 ^ (ℓ + 1) * ENNReal.ofReal (clusterVolR ω y) ^ (p - ℓ) =
        ∑ ℓ ∈ Finset.range p, A y * ((p.choose ℓ : ℝ≥0∞) *
          ENNReal.ofReal V0 ^ (ℓ + 1) * ENNReal.ofReal (clusterVolR ω y) ^ (p - ℓ)) :=
      fun y => Finset.mul_sum ..
    rw [tsum_congr hdist, Summable.tsum_finsetSum (s := Finset.range p)]
    · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun y => ?_
      ac_rfl
    · intro ℓ hℓ
      exact ENNReal.summable
  calc
    rootedSumP M p r ω = ENNReal.ofReal V0 * ∑' y : M.V, A y *
        ENNReal.ofReal ((V0 + clusterVolR ω y) ^ p - V0 ^ p) := step1
    _ = ∑' y : M.V, A y * (ENNReal.ofReal V0 *
          ENNReal.ofReal ((V0 + clusterVolR ω y) ^ p - V0 ^ p)) := step2
    _ = ∑' y : M.V, A y * ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) *
          ENNReal.ofReal V0 ^ (ℓ + 1) * ENNReal.ofReal (clusterVolR ω y) ^ (p - ℓ) :=
      tsum_congr step3
    _ = ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) * ENNReal.ofReal V0 ^ (ℓ + 1) *
          ∑' y : M.V, A y * ENNReal.ofReal (clusterVolR ω y) ^ (p - ℓ) := step4
    _ = ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) * clusterVol ω (0 : M.V) ^ (ℓ + 1) *
          i41Window (i41Closed M r) (p - ℓ) ω := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [← h0]
      congr 1
      rw [i41Window_closed]
      refine tsum_congr fun y => ?_
      dsimp [A]
      rw [hy y]

/-- Expectation of the rooted flux is the exact source binomial RHS. -/
theorem lintegral_rootedSumP_eq_i41RHS
    (μ : Measure (Config M.V)) (p : ℕ) (r : ℝ)
    (hfin : ∀ᵐ ω ∂μ, ∀ v : M.V, clusterVol ω v ≠ ⊤) :
    ∫⁻ ω, rootedSumP M p r ω ∂μ = i41RHS μ (i41Closed M r) p := by
  calc
    ∫⁻ ω, rootedSumP M p r ω ∂μ =
        ∫⁻ ω, ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) *
          clusterVol ω (0 : M.V) ^ (ℓ + 1) * i41Window (i41Closed M r) (p - ℓ) ω ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hfin] with ω hω
      exact rootedSumP_eq_i41Sum_of_finite M p r ω hω
    _ = ∑ ℓ ∈ Finset.range p, ∫⁻ ω, (p.choose ℓ : ℝ≥0∞) *
          clusterVol ω (0 : M.V) ^ (ℓ + 1) * i41Window (i41Closed M r) (p - ℓ) ω ∂μ :=
      lintegral_finsetSum _ (fun ℓ hℓ =>
        (measurable_const.mul ((measurable_clusterVol (0 : M.V)).pow_const (ℓ + 1))).mul
          (measurable_i41Window (i41Closed M r) (p - ℓ)))
    _ = i41RHS μ (i41Closed M r) p := by
      unfold i41RHS i41Term
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      conv_lhs =>
        enter [2, ω]
        rw [mul_assoc]
      rw [lintegral_const_mul]
      exact measurable_i41TermIntegrand (i41Closed M r) (ℓ + 1) (p - ℓ)

/-- The raw paper double sum has the exact binomial expectation at any translation-invariant law
with almost-surely finite clusters. -/
theorem lintegral_paperSumP_eq_i41RHS_of_translationInvariant
    (μ : Measure (Config M.V)) (hμ : ∀ t : M.V, μ.map (shiftConfig t) = μ)
    (p : ℕ) (r : ℝ) (hfin : ∀ᵐ ω ∂μ, ∀ v : M.V, clusterVol ω v ≠ ⊤) :
    ∫⁻ ω, paperSumP M p r ω ∂μ = i41RHS μ (i41Closed M r) p := by
  rw [lintegral_paperSumP_eq_rooted_of_translationInvariant M μ hμ,
    lintegral_rootedSumP_eq_i41RHS M μ p r hfin]

/-- Arbitrary-intensity source instantiation, with finiteness derived from the cutoff first
moment. -/
theorem cutLawAt_lintegral_paperSumP_eq_i41RHS (β : ℝ≥0) (p : ℕ) (r : ℝ)
    (h1 : M.cutMomentAt β 1 r ≠ ⊤) :
    ∫⁻ ω, paperSumP M p r ω ∂(M.cutLawAt β r) =
      i41RHS (M.cutLawAt β r) (i41Closed M r) p := by
  exact lintegral_paperSumP_eq_i41RHS_of_translationInvariant M (M.cutLawAt β r)
    (M.cutLawAt_map_shiftConfig β r) p r (M.ae_clusterVol_ne_top_at β r h1)

/-- Critical source instantiation using only positivity of `betaCrit` and the source subcritical
first-moment input. -/
theorem critical_lintegral_paperSumP_eq_i41RHS_of_subcritical
    (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤)
    (p : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ ω, paperSumP M p r ω ∂(M.cutLaw r) = i41RHS (M.cutLaw r) (i41Closed M r) p := by
  have h1 : M.cutMomentAt M.betaCrit 1 r ≠ ⊤ := by
    rw [M.cutMomentAt_betaCrit, M.cutMoment_one_eq_cutMassAt]
    exact M.cutMassAt_ne_top_of_subcritical hβ hsub hr
  exact cutLawAt_lintegral_paperSumP_eq_i41RHS M M.betaCrit p r h1

/-- Compatibility at `p = 2` with production's established two-term source RHS. -/
theorem i41RHS_two_eq_p2RHS (r : ℝ) (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) :
    i41RHS (M.cutLaw r) (i41Closed M r) 2 = M.p2RHS r := by
  have hfin := ae_clusterVol_ne_top M r h1
  calc
    i41RHS (M.cutLaw r) (i41Closed M r) 2 = ∫⁻ ω, rootedSumP M 2 r ω ∂(M.cutLaw r) :=
      (lintegral_rootedSumP_eq_i41RHS M (M.cutLaw r) 2 r hfin).symm
    _ = M.p2RHS r := lintegral_rootedSumP_two_eq M r hfin

end PercLib.CriticalLRP.PivotFlux

end


/-! ## Accepted m3/Finiteness.lean -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace PercLib.CriticalLRP.PivotFlux

open Orchestration

/-- An elementary mixed-power majorant with total degree `m + k`. -/
theorem pow_mul_pow_le_add_pow (a b : ℝ≥0∞) (m k : ℕ) :
    a ^ m * b ^ k ≤ a ^ (m + k) + b ^ (m + k) := by
  rcases le_total a b with hab | hba
  · calc
      a ^ m * b ^ k ≤ b ^ m * b ^ k := by gcongr
      _ = b ^ (m + k) := (pow_add b m k).symm
      _ ≤ a ^ (m + k) + b ^ (m + k) := le_add_of_nonneg_left zero_le
  · calc
      a ^ m * b ^ k ≤ a ^ m * a ^ k := by gcongr
      _ = a ^ (m + k) := (pow_add a m k).symm
      _ ≤ a ^ (m + k) + b ^ (m + k) := le_add_of_nonneg_right zero_le

/-- The closed source window as a finite sum over the actual cutoff ball. -/
theorem i41Window_closed_eq_finset (M : SourceModelData) (r : ℝ) (k : ℕ)
    (ω : Config M.V) :
    i41Window (i41Closed M r) k ω =
      ∑ y ∈ E1Sign.ballF M r,
        ((cluster ω (0 : M.V))ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) y * clusterVol ω y ^ k := by
  rw [i41Window_closed]
  exact tsum_ball_indicator_eq_finset M r ω (fun y => clusterVol ω y ^ k)

/-- One source summand is bounded by the ball cardinality and the ordinary moment of its total
degree. -/
theorem i41Term_closed_le (M : SourceModelData) (β : ℝ≥0) (r : ℝ) (m k : ℕ) :
    i41Term (M.cutLawAt β r) (i41Closed M r) m k ≤
      ((M.ball r).ncard : ℝ≥0∞) *
        (M.cutMomentAt β (m + k) r + M.cutMomentAt β (m + k) r) := by
  have hpt : ∀ ω : Config M.V,
      clusterVol ω (0 : M.V) ^ m * i41Window (i41Closed M r) k ω ≤
        ∑ y ∈ E1Sign.ballF M r,
          (clusterVol ω (0 : M.V) ^ (m + k) + clusterVol ω y ^ (m + k)) := by
    intro ω
    rw [i41Window_closed_eq_finset, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    calc
      clusterVol ω (0 : M.V) ^ m *
          (((cluster ω (0 : M.V))ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) y *
            clusterVol ω y ^ k) ≤
        clusterVol ω (0 : M.V) ^ m * (1 * clusterVol ω y ^ k) := by
          gcongr
          by_cases h : y ∈ cluster ω (0 : M.V)
          · rw [Set.indicator_of_notMem (by simpa using h)]
            exact zero_le
          · rw [Set.indicator_of_mem (by simpa using h)]
      _ = clusterVol ω (0 : M.V) ^ m * clusterVol ω y ^ k := by rw [one_mul]
      _ ≤ _ := pow_mul_pow_le_add_pow _ _ m k
  calc
    i41Term (M.cutLawAt β r) (i41Closed M r) m k =
        ∫⁻ ω, clusterVol ω (0 : M.V) ^ m * i41Window (i41Closed M r) k ω
          ∂(M.cutLawAt β r) := rfl
    _ ≤ ∫⁻ ω, ∑ y ∈ E1Sign.ballF M r,
          (clusterVol ω (0 : M.V) ^ (m + k) + clusterVol ω y ^ (m + k))
          ∂(M.cutLawAt β r) := lintegral_mono hpt
    _ = ((M.ball r).ncard : ℝ≥0∞) *
          (M.cutMomentAt β (m + k) r + M.cutMomentAt β (m + k) r) := by
      have hsum : ∫⁻ ω, ∑ y ∈ E1Sign.ballF M r,
            (clusterVol ω (0 : M.V) ^ (m + k) + clusterVol ω y ^ (m + k))
            ∂(M.cutLawAt β r) =
          ∑ y ∈ E1Sign.ballF M r,
            ∫⁻ ω, (clusterVol ω (0 : M.V) ^ (m + k) + clusterVol ω y ^ (m + k))
              ∂(M.cutLawAt β r) :=
        lintegral_finsetSum _ (fun y _ =>
          ((measurable_clusterVol (0 : M.V)).pow_const (m + k)).add
            ((measurable_clusterVol y).pow_const (m + k)))
      rw [hsum]
      have hterm : ∀ y ∈ E1Sign.ballF M r,
          (∫⁻ ω, (clusterVol ω (0 : M.V) ^ (m + k) + clusterVol ω y ^ (m + k))
            ∂(M.cutLawAt β r)) =
            M.cutMomentAt β (m + k) r + M.cutMomentAt β (m + k) r := by
        intro y hy
        rw [lintegral_add_left ((measurable_clusterVol (0 : M.V)).pow_const (m + k)),
          M.lintegral_clusterVol_pow_vertex_at β r y (m + k)]
        rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, E1Sign.card_ballF, nsmul_eq_mul]

/-- Finiteness of one source summand from the ordinary moment of its total degree. -/
theorem i41Term_closed_ne_top (M : SourceModelData) (β : ℝ≥0) (r : ℝ) (m k : ℕ)
    (hfin : M.cutMomentAt β (m + k) r ≠ ⊤) :
    i41Term (M.cutLawAt β r) (i41Closed M r) m k ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (i41Term_closed_le M β r m k)
  exact ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩)

/-- The exact all-order RHS is finite from the ordinary `(p + 1)`-moment. -/
theorem i41RHS_closed_ne_top (M : SourceModelData) (β : ℝ≥0) (p : ℕ) (r : ℝ)
    (hfin : M.cutMomentAt β (p + 1) r ≠ ⊤) :
    i41RHS (M.cutLawAt β r) (i41Closed M r) p ≠ ⊤ := by
  unfold i41RHS
  refine ENNReal.sum_ne_top.mpr fun ℓ hℓ => ?_
  refine ENNReal.mul_ne_top (by simp) ?_
  have hdegree : ℓ + 1 + (p - ℓ) = p + 1 := by
    have hlt := Finset.mem_range.mp hℓ
    omega
  exact i41Term_closed_ne_top M β r (ℓ + 1) (p - ℓ) (by rwa [hdegree])

/-- The raw all-order paper flux is finite whenever the cutoff first moment is finite. -/
theorem paperSumP_lintegral_ne_top_of_one (M : SourceModelData) (β : ℝ≥0) (p : ℕ) (r : ℝ)
    (h1 : M.cutMomentAt β 1 r ≠ ⊤) :
    (∫⁻ ω, paperSumP M p r ω ∂(M.cutLawAt β r)) ≠ ⊤ := by
  rw [cutLawAt_lintegral_paperSumP_eq_i41RHS M β p r h1]
  exact i41RHS_closed_ne_top M β p r (M.cutMomentAt_ne_top_of_one β r h1 (p + 1))

/-- A finite first cutoff moment at every radius gives a.e. differentiability of every moment. -/
theorem ae_exists_hasDerivAt_cutMomentRealAt_of_one (M : SourceModelData) (β : ℝ≥0)
    (h1 : ∀ r : ℝ, M.cutMomentAt β 1 r ≠ ⊤) (p : ℕ) :
    ∀ᵐ r : ℝ, ∃ L : ℝ, HasDerivAt (fun s => M.cutMomentRealAt β p s) L r := by
  exact M.ae_exists_hasDerivAt_cutMomentRealAt β p
    (fun r => M.cutMomentAt_ne_top_of_one β r (h1 r) p)

end PercLib.CriticalLRP.PivotFlux

end


/-! ## Accepted m3/Model.lean -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal BigOperators Topology

namespace PercLib.CriticalLRP.Orchestration

open PercLib.CriticalLRP

namespace SourceModelData

variable (M : SourceModelData)

/-- The cutoff moment is dominated by the uncut moment at the same intensity and
positive radius. The explicit name distinguishes this finite-edge analytic helper from
the existing all-radius monotone-limit theorem. -/
theorem cutMomentAt_le_uncut_of_pos (β : ℝ≥0) (p : ℕ) {r : ℝ} (hr : 0 < r) :
    M.cutMomentAt β p r ≤ ∫⁻ ω, clusterVol ω (0 : M.V) ^ p ∂(M.law β) := by
  exact lintegral_clusterVol_pow_mono_of_le
    (fun e => PercLib.CriticalLRP.bernoulliEdgeProb_mono_kernel
      (M.cutKernel_le_kernel_of_nonneg hr.le) (M.cutKernel_nonneg r) M.kernel_nonneg β e)
    (0 : M.V) p

/-- Finite uncut first moment at the same intensity gives finite cutoff first moment. -/
theorem cutMomentAt_one_ne_top_of_uncut (β : ℝ≥0) {r : ℝ} (hr : 0 < r)
    (hfin : (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤) :
    M.cutMomentAt β 1 r ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (M.cutMomentAt_le_uncut_of_pos β 1 hr)
  simpa only [pow_one] using hfin

/-- Sharpness and the ordinary atlas bound give every cutoff moment at every intensity up to
`betaCrit`, uniformly in the moment order (but not with a uniform numerical bound). -/
theorem cutMomentAt_ne_top_of_le_betaCrit_of_subcritical
    (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤)
    {β : ℝ≥0} (hle : β ≤ M.betaCrit) (p : ℕ) {r : ℝ} (hr : 0 < r) :
    M.cutMomentAt β p r ≠ ⊤ := by
  by_cases heq : β = M.betaCrit
  · subst β
    rw [M.cutMomentAt_betaCrit]
    exact M.cutMoment_ne_top_of_subcritical_first_all hβ hsub p hr
  · have hlt : β < M.betaCrit := lt_of_le_of_ne hle heq
    have h1 := M.cutMomentAt_one_ne_top_of_uncut β hr (hsub β hlt)
    exact M.cutMomentAt_ne_top_of_one β r h1 p

/-- At every `β ≤ β_c`, every real cutoff moment has a two-sided real derivative at almost every
positive radius.  This is the corrected differentiability portion of the all-order statement. -/
theorem ae_exists_hasDerivAt_cutMomentRealAt_of_le_betaCrit
    (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤)
    {β : ℝ≥0} (hle : β ≤ M.betaCrit) (p : ℕ) :
    ∀ᵐ r ∂(volume.restrict (Set.Ioi 0)),
      ∃ L : ℝ, HasDerivAt (fun s => M.cutMomentRealAt β p s) L r := by
  exact M.ae_exists_hasDerivAt_cutMomentRealAt_Ioi β p fun r hr =>
    M.cutMomentAt_ne_top_of_le_betaCrit_of_subcritical hβ hsub hle p hr

end SourceModelData

end PercLib.CriticalLRP.Orchestration

namespace PercLib.CriticalLRP.PivotFlux

open Orchestration

variable (M : SourceModelData)

/-- At every source intensity up to criticality, the raw all-order flux is exactly the finite
closed-window binomial expectation. -/
theorem lintegral_paperSumP_eq_i41RHS_of_le_betaCrit
    (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤)
    {β : ℝ≥0} (hle : β ≤ M.betaCrit) (p : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫⁻ ω, paperSumP M p r ω ∂(M.cutLawAt β r)) =
      i41RHS (M.cutLawAt β r) (i41Closed M r) p ∧ i41RHS (M.cutLawAt β r) (i41Closed M r) p ≠ ⊤ := by
  have h1 := M.cutMomentAt_ne_top_of_le_betaCrit_of_subcritical hβ hsub hle 1 hr
  refine ⟨cutLawAt_lintegral_paperSumP_eq_i41RHS M β p r h1, ?_⟩
  exact i41RHS_closed_ne_top M β p r
    (M.cutMomentAt_ne_top_of_le_betaCrit_of_subcritical hβ hsub hle (p + 1) hr)

end PercLib.CriticalLRP.PivotFlux

end

