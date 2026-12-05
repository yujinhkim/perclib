module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Canonical.Basic
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Untruncated.Specialization
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58MomentInputs.Basic
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Transport.I58FluxTransport
public import PercLib.CriticalLRP.Analysis.Cutoff.RussoExcluded.Main
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.NormalizedAggregate.Finiteness

/-!
# Canonical untruncated flux to the anchored excluded-source sum

The only real-series hypothesis in this file is the finite first cutoff moment already present in
`I58Untruncated`. All ordered-pair and unordered-edge interchanges after that point are in
`ℝ≥0∞`, hence are Tonelli identities rather than signed summability assertions.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Measure Filter Finset
open scoped ENNReal NNReal Topology

@[expose] public section

namespace PercLib.CriticalLRP.I58Canonical

open PercLib.CriticalLRP Orchestration I58FluxTransport

attribute [local instance] Classical.propDecidable

/-- Tonelli for a finite inner sum, by induction on the finite set. -/
theorem tsum_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑' a, ∑ i ∈ s, f i a) = ∑ i ∈ s, ∑' a, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [ENNReal.tsum_add, ih]

variable {V : Type*} [Countable V]

/-- The weighted excluded increment has the same ordered-pair expansion as the unit increment. -/
theorem tsum_weightedEdgeIncr (Q : V → ℝ≥0∞) (A : Finset V)
    (d : V → V → Prop) [DecidableRel d] (hd : ∀ a b, (d a b ↔ d b a))
    (ω : Config V) (o : V) :
    (∑' e, weightedEdgeIncr Q A d hd ω o e) =
      ∑ z ∈ A, Q z * ∑' p : V × V, pairIncr d ω o {z} p.1 p.2 := by
  unfold weightedEdgeIncr
  rw [tsum_finset_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [ENNReal.tsum_mul_left]
  exact congrArg (fun t => Q z * t) (tsum_pairIncr_eq_tsum_edgeIncr d hd ω o {z}).symm

namespace Orchestration.SourceModelData

variable (M : SourceModelData)

/-- Linearity of the pivotal flux over a weighted finite target sum. -/
theorem pivotalFlux_sMomentTrunc_eq_sum_weighted_singleton (q : M.V → ℝ)
    (A : Finset M.V) (r : ℝ) (e : Sym2 M.V) :
    pivotalFlux (M.cutLaw r) (sMomentTrunc q 0 A) e =
      ∑ z ∈ A, q z * pivotalFlux (M.cutLaw r)
        (sMomentTrunc (fun _ => (1 : ℝ)) 0 {z}) e := by
  have hsplit : sMomentTrunc q (0 : M.V) A = fun ω =>
      ∑ z ∈ A, q z * sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) {z} ω := by
    funext ω
    unfold sMomentTrunc
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ cluster ω (0 : M.V)
    · simp [hz, Set.indicator_of_mem]
    · simp [hz, Set.indicator_of_notMem]
  have hflip : (fun ω => flipDiff (fun ω => ∑ z ∈ A,
        q z * sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) {z} ω) e ω) =
      (fun ω => ∑ z ∈ A, q z * flipDiff
        (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) {z}) e ω) := by
    funext ω
    simp only [flipDiff, mul_sub]
    rw [← Finset.sum_sub_distrib]
  rw [pivotalFlux, hsplit, hflip]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun z _ => integral_const_mul _ _
  · intro z _
    exact (M.integrable_flipDiff_sMomentTrunc_singleton r z e).const_mul (q z)

/-- The honest `ℝ≥0∞` form of the landed unit-weight per-edge identity. -/
theorem ofReal_cutEdgeDeriv_mul_pivotalFlux_unit {r : ℝ} (hr : 0 < r)
    (A : Finset M.V) (e : Sym2 M.V) :
    ENNReal.ofReal (M.cutEdgeDeriv r e *
        pivotalFlux (M.cutLaw r) (sMomentTrunc (fun _ => (1 : ℝ)) 0 A) e) =
      ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
        ∫⁻ ω, edgeIncr (cutDist M r) (cutDist_symm M r) ω 0 A e ∂(M.cutLaw r) := by
  rw [M.cutEdgeDeriv_mul_pivotalFlux_eq_edgeIncr A r e,
    ENNReal.ofReal_mul (mul_nonneg M.betaCrit.coe_nonneg (M.neg_deriv_K_nonneg hr)),
    ENNReal.ofReal_toReal (M.lintegral_edgeIncr_ne_top A r e)]

/-- Per-edge standardized excluded-flux identity for every nonnegative finite target weight.
No moment finiteness or summability is needed. -/
theorem ofReal_cutEdgeDeriv_mul_pivotalFlux_weighted {r : ℝ} (hr : 0 < r)
    {q : M.V → ℝ} (hq : ∀ z, 0 ≤ q z) (A : Finset M.V) (e : Sym2 M.V) :
    ENNReal.ofReal (M.cutEdgeDeriv r e * pivotalFlux (M.cutLaw r) (sMomentTrunc q 0 A) e) =
      ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
        ∫⁻ ω, weightedEdgeIncr (fun z => ENNReal.ofReal (q z)) A
          (cutDist M r) (cutDist_symm M r) ω 0 e ∂(M.cutLaw r) := by
  rw [pivotalFlux_sMomentTrunc_eq_sum_weighted_singleton M q A r e]
  have hreal : M.cutEdgeDeriv r e *
      (∑ z ∈ A, q z * pivotalFlux (M.cutLaw r)
        (sMomentTrunc (fun _ => (1 : ℝ)) 0 {z}) e) =
      ∑ z ∈ A, q z * (M.cutEdgeDeriv r e * pivotalFlux (M.cutLaw r)
        (sMomentTrunc (fun _ => (1 : ℝ)) 0 {z}) e) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [hreal, ENNReal.ofReal_sum_of_nonneg]
  · calc
      (∑ z ∈ A, ENNReal.ofReal (q z * (M.cutEdgeDeriv r e *
          pivotalFlux (M.cutLaw r) (sMomentTrunc (fun _ => (1 : ℝ)) 0 {z}) e))) =
          ∑ z ∈ A, ENNReal.ofReal (q z) *
            (ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
              ∫⁻ ω, edgeIncr (cutDist M r) (cutDist_symm M r) ω 0 {z} e ∂(M.cutLaw r)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [ENNReal.ofReal_mul (hq z), ofReal_cutEdgeDeriv_mul_pivotalFlux_unit M hr]
      _ = ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
          ∑ z ∈ A, ENNReal.ofReal (q z) *
            ∫⁻ ω, edgeIncr (cutDist M r) (cutDist_symm M r) ω 0 {z} e ∂(M.cutLaw r) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ac_rfl
      _ = ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
          ∫⁻ ω, weightedEdgeIncr (fun z => ENNReal.ofReal (q z)) A
            (cutDist M r) (cutDist_symm M r) ω 0 e ∂(M.cutLaw r) := by
        congr 1
        unfold weightedEdgeIncr
        rw [lintegral_finsetSum]
        · exact Finset.sum_congr rfl fun z _ =>
            (lintegral_const_mul _ (measurable_edgeIncr
              (cutDist M r) (cutDist_symm M r) (0 : M.V) {z} e)).symm
        · intro z _
          exact measurable_const.mul (measurable_edgeIncr
            (cutDist M r) (cutDist_symm M r) (0 : M.V) {z} e)
  · intro z _
    exact mul_nonneg (hq z) (mul_nonneg
      (M.cutEdgeDeriv_nonneg (M.neg_deriv_K_nonneg hr) e)
      (pivotalFlux_sMomentTrunc_nonneg (fun _ => zero_le_one) 0 {z} (M.cutLaw r) e))

end Orchestration.SourceModelData

/-- Measurability of the finite target-weighted excluded increment. -/
theorem measurable_weightedEdgeIncr (Q : V → ℝ≥0∞) (A : Finset V)
    (d : V → V → Prop) [DecidableRel d] (hd : ∀ a b, (d a b ↔ d b a))
    (o : V) (e : Sym2 V) :
    Measurable fun ω => weightedEdgeIncr Q A d hd ω o e := by
  unfold weightedEdgeIncr
  exact Finset.measurable_sum _ fun z _ =>
    measurable_const.mul (measurable_edgeIncr d hd o {z} e)

/-- Measurability of a finite target sum of the ordered-pair excluded flux. -/
theorem measurable_sum_pairIncr_weighted (Q : V → ℝ≥0∞) (A : Finset V)
    (d : V → V → Prop) [DecidableRel d] (o : V) :
    Measurable fun ω => ∑ z ∈ A, Q z * ∑' p : V × V, pairIncr d ω o {z} p.1 p.2 := by
  exact Finset.measurable_sum _ fun z _ => measurable_const.mul
    (Measurable.tsum fun p => measurable_pairIncr d o {z} p.1 p.2)

namespace Orchestration.SourceModelData

variable (M : SourceModelData)

/-- The finite first cutoff moment gives absolute summability of the real edge series. -/
theorem summable_cutEdgeDeriv_mul_pivotalFlux {r : ℝ} (hr : 0 < r)
    (hvol : M.cutMoment 1 r ≠ ⊤) (q : M.V → ℝ) (A : Finset M.V) :
    Summable fun e : Sym2 M.V => M.cutEdgeDeriv r e *
      pivotalFlux (M.cutLaw r) (sMomentTrunc q 0 A) e := by
  classical
  have hvol' : (∫⁻ ω, clusterVol ω (0 : M.V) ∂(edgeMeasure (M.cutProb r))) ≠ ⊤ := by
    rw [← M.cutLaw_eq_edgeMeasure r]
    simpa only [PercLib.CriticalLRP.Orchestration.SourceModelData.cutMoment, pow_one] using hvol
  let D : ℝ := ((M.betaCrit : ℝ) * (-(deriv M.K r))) * ((M.ball r).ncard : ℝ)
  have hD : 0 ≤ D := mul_nonneg
    (mul_nonneg M.betaCrit.coe_nonneg (M.neg_deriv_K_nonneg hr)) (by positivity)
  have hdeg : ∀ x : M.V, ∀ u : Finset (Sym2 M.V),
      ∑ e ∈ u, |M.cutEdgeDeriv r e| *
        (@ite ℝ (x ∈ e)
          (@Sym2.Mem.decidable M.V (fun a b => Classical.propDecidable (a = b)) x e)
          (1 : ℝ) 0) ≤ D := by
    intro x u
    rw [show (∑ e ∈ u, |M.cutEdgeDeriv r e| *
          (@ite ℝ (x ∈ e)
            (@Sym2.Mem.decidable M.V (fun a b => Classical.propDecidable (a = b)) x e)
            (1 : ℝ) 0)) =
        ∑ e ∈ u, |M.cutEdgeDeriv r e| *
          (@ite ℝ (x ∈ e)
            (@Sym2.Mem.decidable M.V (fun a b => Fintype.decidablePiFintype a b) x e)
            (1 : ℝ) 0) from by
      refine Finset.sum_congr rfl fun e _ => ?_
      exact congrArg (fun t => |M.cutEdgeDeriv r e| * t)
        (CutoffFlux.ite_inst_irrel _ _ (1 : ℝ) 0)]
    exact M.weight_incident_le hr x u
  have hbase := summable_abs_weight_touch (o := (0 : M.V))
    (edgeMeasure (M.cutProb r)) (M.cutEdgeDeriv r) hD hdeg hvol'
  have hdom : Summable fun e : Sym2 M.V => |M.cutEdgeDeriv r e| *
      (2 * max (∑ x ∈ A, |q x|) 0 *
        (edgeMeasure (M.cutProb r)).real {ω : Config M.V | e ∈ touchSet ω 0}) := by
    refine (hbase.mul_left (2 * max (∑ x ∈ A, |q x|) 0)).congr fun e => ?_
    ring
  have hterm : ∀ e : Sym2 M.V, |M.cutEdgeDeriv r e *
      pivotalFlux (M.cutLaw r) (sMomentTrunc q 0 A) e| ≤
      |M.cutEdgeDeriv r e| * (2 * max (∑ x ∈ A, |q x|) 0 *
        (edgeMeasure (M.cutProb r)).real {ω : Config M.V | e ∈ touchSet ω 0}) := by
    intro e
    have hm : (0 : ℝ) ≤ ∑ x ∈ A, |q x| := Finset.sum_nonneg fun x _ => abs_nonneg (q x)
    rw [M.cutLaw_eq_edgeMeasure, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa only [max_eq_left hm] using
      (I58Source.abs_pivotalFlux_le (μ := edgeMeasure (M.cutProb r)) hm
        (abs_sMomentTrunc_le q 0 A) (measurable_sMomentTrunc q 0 A)
        (sMomentTrunc_dep q 0 A) e)
  exact (Summable.of_nonneg_of_le (fun e => abs_nonneg (M.cutEdgeDeriv r e *
    pivotalFlux (M.cutLaw r) (sMomentTrunc q 0 A) e)) hterm hdom).of_abs

/-- The finite-target canonical Russo flux is the scalar times the standardized ordered-pair
excluded flux. The real-to-extended conversion is guarded by the first-moment summability above. -/
theorem ofReal_infFlux_sMomentTrunc_eq_weighted_pair {r : ℝ} (hr : 0 < r)
    (hvol : M.cutMoment 1 r ≠ ⊤) {q : M.V → ℝ} (hq : ∀ z, 0 ≤ q z)
    (A : Finset M.V) :
    ENNReal.ofReal (infFluxOf (sMomentTrunc q 0 A) M.cutProb M.cutEdgeDeriv r) =
      ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
        ∫⁻ ω, (∑ z ∈ A, ENNReal.ofReal (q z) *
          ∑' p : M.V × M.V, pairIncr (cutDist M r) ω 0 {z} p.1 p.2) ∂(M.cutLaw r) := by
  have hsum := summable_cutEdgeDeriv_mul_pivotalFlux M hr hvol q A
  have hnn : ∀ e : Sym2 M.V, 0 ≤ M.cutEdgeDeriv r e *
      pivotalFlux (M.cutLaw r) (sMomentTrunc q 0 A) e := fun e =>
    mul_nonneg (M.cutEdgeDeriv_nonneg (M.neg_deriv_K_nonneg hr) e)
      (pivotalFlux_sMomentTrunc_nonneg hq 0 A (M.cutLaw r) e)
  have hlaw : edgeMeasure (M.cutProb r) = M.cutLaw r := (M.cutLaw_eq_edgeMeasure r).symm
  rw [infFluxOf, hlaw, ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  calc
    (∑' e : Sym2 M.V, ENNReal.ofReal (M.cutEdgeDeriv r e *
        pivotalFlux (M.cutLaw r) (sMomentTrunc q 0 A) e)) =
        ∑' e : Sym2 M.V, ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
          ∫⁻ ω, weightedEdgeIncr (fun z => ENNReal.ofReal (q z)) A
            (cutDist M r) (cutDist_symm M r) ω 0 e ∂(M.cutLaw r) :=
      tsum_congr fun e => ofReal_cutEdgeDeriv_mul_pivotalFlux_weighted M hr hq A e
    _ = ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
        ∑' e : Sym2 M.V, ∫⁻ ω, weightedEdgeIncr (fun z => ENNReal.ofReal (q z)) A
          (cutDist M r) (cutDist_symm M r) ω 0 e ∂(M.cutLaw r) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
        ∫⁻ ω, (∑' e : Sym2 M.V, weightedEdgeIncr (fun z => ENNReal.ofReal (q z)) A
          (cutDist M r) (cutDist_symm M r) ω 0 e) ∂(M.cutLaw r) := by
      rw [lintegral_tsum]
      exact fun e => (measurable_weightedEdgeIncr (fun z => ENNReal.ofReal (q z)) A
        (cutDist M r) (cutDist_symm M r) 0 e).aemeasurable
    _ = ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
        ∫⁻ ω, (∑ z ∈ A, ENNReal.ofReal (q z) *
          ∑' p : M.V × M.V, pairIncr (cutDist M r) ω 0 {z} p.1 p.2) ∂(M.cutLaw r) := by
      congr 1
      exact lintegral_congr fun ω => tsum_weightedEdgeIncr (fun z => ENNReal.ofReal (q z)) A
        (cutDist M r) (cutDist_symm M r) ω 0

/-- The actual canonical limiting flux is the scalar standardized full ordered-pair flux.
The vertex exhaustion is used at the level of nonnegative finite target sums. -/
theorem spatialFluxLimitENN_eq_weighted_pair (M : SourceModelData)
    (A : ℕ → Finset M.V) (hAmono : Monotone A) (hA : ∀ z, ∃ n, z ∈ A n)
    {r : ℝ} (hr : 0 < r) (hvol : M.cutMoment 1 r ≠ ⊤)
    {q : M.V → ℝ} (hq : ∀ z, 0 ≤ q z) :
    spatialFluxLimitENN A q 0 M.cutProb M.cutEdgeDeriv r =
      ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
        ∫⁻ ω, (∑' z, ENNReal.ofReal (q z) *
          ∑' p : M.V × M.V, pairIncr (cutDist M r) ω 0 {z} p.1 p.2) ∂(M.cutLaw r) := by
  have hcof : ∀ T : Finset M.V, ∃ n, T ⊆ A n := by
    intro T
    induction T using Finset.induction with
    | empty => exact ⟨0, Finset.empty_subset _⟩
    | @insert z T hz ih =>
        obtain ⟨n, hn⟩ := hA z
        obtain ⟨m, hm⟩ := ih
        refine ⟨max n m, Finset.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
        · exact hAmono (le_max_left n m) hn
        · exact fun x hx => hAmono (le_max_right n m) (hm hx)
  have hdirected : Directed (fun f g : Config M.V → ℝ≥0∞ => f ≤ g)
      (fun n ω => ∑ z ∈ A n, ENNReal.ofReal (q z) *
        ∑' p : M.V × M.V, pairIncr (cutDist M r) ω 0 {z} p.1 p.2) := by
    intro n m
    refine ⟨max n m, ?_, ?_⟩
    · intro ω
      exact Finset.sum_le_sum_of_subset_of_nonneg (hAmono (le_max_left n m))
        (fun _ _ _ => zero_le)
    · intro ω
      exact Finset.sum_le_sum_of_subset_of_nonneg (hAmono (le_max_right n m))
        (fun _ _ _ => zero_le)
  unfold spatialFluxLimitENN
  calc
    (⨆ n, ENNReal.ofReal (infFluxOf (sMomentTrunc q 0 (A n))
        M.cutProb M.cutEdgeDeriv r)) =
        ⨆ n, ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
          ∫⁻ ω, (∑ z ∈ A n, ENNReal.ofReal (q z) *
            ∑' p : M.V × M.V, pairIncr (cutDist M r) ω 0 {z} p.1 p.2) ∂(M.cutLaw r) :=
      iSup_congr fun n => ofReal_infFlux_sMomentTrunc_eq_weighted_pair M hr hvol hq (A n)
    _ = ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
        ⨆ n, ∫⁻ ω, (∑ z ∈ A n, ENNReal.ofReal (q z) *
          ∑' p : M.V × M.V, pairIncr (cutDist M r) ω 0 {z} p.1 p.2) ∂(M.cutLaw r) :=
      (ENNReal.mul_iSup _ _).symm
    _ = ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
        ∫⁻ ω, (⨆ n, ∑ z ∈ A n, ENNReal.ofReal (q z) *
          ∑' p : M.V × M.V, pairIncr (cutDist M r) ω 0 {z} p.1 p.2) ∂(M.cutLaw r) := by
      congr 1
      exact (lintegral_iSup_directed
        (fun n => (measurable_sum_pairIncr_weighted (fun z => ENNReal.ofReal (q z)) (A n)
          (cutDist M r) 0).aemeasurable) hdirected).symm
    _ = ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
        ∫⁻ ω, (∑' z, ENNReal.ofReal (q z) *
          ∑' p : M.V × M.V, pairIncr (cutDist M r) ω 0 {z} p.1 p.2) ∂(M.cutLaw r) := by
      congr 1
      exact lintegral_congr fun ω => (ENNReal.tsum_eq_iSup_sum' A hcof).symm

/-- On a singleton target, the truncated unit moment is the connection indicator. -/
theorem sMomentTruncENN_one_singleton {V : Type*} [Countable V]
    (ω : Config V) (c z : V) :
    sMomentTruncENN (fun _ => (1 : ℝ)) c {z} ω =
      (if Connects ω c z then (1 : ℝ≥0∞) else 0) := by
  by_cases h : Connects ω c z
  · have hz : z ∈ cluster ω c := mem_cluster_iff.mpr h
    simp [sMomentTruncENN, h, hz]
  · have hz : z ∉ cluster ω c := fun hh => h (mem_cluster_iff.mp hh)
    simp [sMomentTruncENN, h, hz]

/-- The model distance of a sheared pair is exactly the `fluxA` ball weight. -/
theorem cutDist_shear_ballWeight (r : ℝ) (x w : M.V) :
    (if cutDist M r (x + w) x then (1 : ℝ≥0∞) else 0) =
      ballWeight M.S.ρ r w := by
  have hvec : x + w - x = w := by abel
  simp only [cutDist, SourceNormData.dist, hvec, ballWeight]
  rfl

/-- One weighted ordered-pair summand after the shear is one `fluxA` summand.
The connection collapse uses only `0 ↔ x`, just as in the accepted transport packet. -/
theorem weighted_pairIncr_shear (r : ℝ) (Q : M.V → ℝ≥0∞)
    (ω : Config M.V) (x w z : M.V) :
    Q z * pairIncr (cutDist M r) ω 0 {z} x (x + w) =
      ballWeight M.S.ρ r w * termA Q x w z ω := by
  by_cases h0 : Connects ω (0 : M.V) x
  · have hdis : (¬ Connects ω x (x + w)) ↔ (¬ Connects ω (x + w) 0) :=
      (not_connects_iff_of_connects_left h0).trans
        (not_congr ⟨connects_symm, connects_symm⟩)
    simp only [pairIncr, termA, h0, ite_true, one_mul, hdis]
    rw [sMomentTruncENN_one_singleton, cutDist_shear_ballWeight]
    simp only [I58FluxTransport.indC, I58FluxTransport.indN, configIndicator,
      Set.mem_ofPred_eq, Set.indicator_apply, h0, ite_true]
    ring
  · simp [pairIncr, termA, I58FluxTransport.indC, configIndicator, h0]

/-- The full weighted ordered-pair flux is literally the anchored `fluxA` of `I58Transport`. -/
theorem weighted_pairFlux_eq_fluxA (M : SourceModelData) (r : ℝ) (Q : M.V → ℝ≥0∞)
    (ω : Config M.V) :
    (∑' z, Q z * ∑' p : M.V × M.V, pairIncr (cutDist M r) ω 0 {z} p.1 p.2) =
      fluxA (ballWeight M.S.ρ r) Q ω := by
  calc
    (∑' z, Q z * ∑' p : M.V × M.V, pairIncr (cutDist M r) ω 0 {z} p.1 p.2) =
        ∑' z, ∑' p : M.V × M.V, Q z * pairIncr (cutDist M r) ω 0 {z} p.1 p.2 :=
      tsum_congr fun z => ENNReal.tsum_mul_left.symm
    _ = ∑' p : M.V × M.V, ∑' z, Q z * pairIncr (cutDist M r) ω 0 {z} p.1 p.2 :=
      ENNReal.tsum_comm
    _ = ∑' p : M.V × M.V, ∑' z, Q z *
        pairIncr (cutDist M r) ω 0 {z} ((pairShear M.V).symm p).1
          ((pairShear M.V).symm p).2 :=
      (Equiv.tsum_eq (pairShear M.V).symm (fun p : M.V × M.V =>
        ∑' z, Q z * pairIncr (cutDist M r) ω 0 {z} p.1 p.2)).symm
    _ = ∑' x, ∑' w, ∑' z, Q z * pairIncr (cutDist M r) ω 0 {z} x (x + w) := by
      simp only [pairShear_symm_apply, add_comm]
      exact ENNReal.tsum_prod'
    _ = fluxA (ballWeight M.S.ρ r) Q ω := by
      unfold fluxA
      exact tsum_congr fun x => tsum_congr fun w => tsum_congr fun z =>
        weighted_pairIncr_shear M r Q ω x w z

/-- Canonical limiting flux in the source's first anchored-ball display. -/
theorem spatialFluxLimitENN_eq_fluxA (M : SourceModelData)
    (A : ℕ → Finset M.V) (hAmono : Monotone A) (hA : ∀ z, ∃ n, z ∈ A n)
    {r : ℝ} (hr : 0 < r) (hvol : M.cutMoment 1 r ≠ ⊤)
    {q : M.V → ℝ} (hq : ∀ z, 0 ≤ q z) :
    spatialFluxLimitENN A q 0 M.cutProb M.cutEdgeDeriv r =
      ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
        ∫⁻ ω, fluxA (ballWeight M.S.ρ r) (fun z => ENNReal.ofReal (q z)) ω ∂(M.cutLaw r) := by
  rw [spatialFluxLimitENN_eq_weighted_pair M A hAmono hA hr hvol hq]
  congr 1
  exact lintegral_congr fun ω => weighted_pairFlux_eq_fluxA M r (fun z => ENNReal.ofReal (q z)) ω

/-- Canonical limiting flux after the accepted source mass-transport step. -/
theorem spatialFluxLimitENN_eq_fluxB (M : SourceModelData)
    (A : ℕ → Finset M.V) (hAmono : Monotone A) (hA : ∀ z, ∃ n, z ∈ A n)
    {r : ℝ} (hr : 0 < r) (hvol : M.cutMoment 1 r ≠ ⊤)
    {q : M.V → ℝ} (hq : ∀ z, 0 ≤ q z) :
    spatialFluxLimitENN A q 0 M.cutProb M.cutEdgeDeriv r =
      ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
        ∫⁻ ω, fluxB (ballWeight M.S.ρ r) (fun z => ENNReal.ofReal (q z)) ω ∂(M.cutLaw r) := by
  have hμ : ∀ t : M.V, (M.cutLaw r).map (shiftConfig t) = M.cutLaw r :=
    fun t => M.cutLaw_map_shiftConfig r t
  rw [spatialFluxLimitENN_eq_fluxA M A hAmono hA hr hvol hq,
    lintegral_fluxA_eq_fluxB (M.cutLaw r) hμ]

/-- The actual second directional displacement weight is the `qWeight` used in transport. -/
theorem qWeight_eq_displacement (M : SourceModelData) (u : Fin M.d → ℝ) (z : M.V) :
    qWeight u z = ENNReal.ofReal (M2.dot (toVec z) u ^ 2) := by
  unfold qWeight
  apply congrArg ENNReal.ofReal
  congr 1
  simp only [dotR, M2.dot, toVec]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Second-displacement specialization of the canonical anchored-flux identity. -/
theorem spatialFluxLimitENN_second_eq_fluxA (M : SourceModelData)
    (A : ℕ → Finset M.V) (hAmono : Monotone A) (hA : ∀ z, ∃ n, z ∈ A n)
    {r : ℝ} (hr : 0 < r) (hvol : M.cutMoment 1 r ≠ ⊤) (u : Fin M.d → ℝ) :
    spatialFluxLimitENN A (fun z : M.V => M2.dot (toVec z) u ^ (2 * 1))
        0 M.cutProb M.cutEdgeDeriv r =
      ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
        ∫⁻ ω, fluxA (ballWeight M.S.ρ r) (qWeight u) ω ∂(M.cutLaw r) := by
  have h := spatialFluxLimitENN_eq_fluxA M A hAmono hA hr hvol
    (q := fun z : M.V => M2.dot (toVec z) u ^ (2 * 1)) (fun z => M2.pow_two_mul_nonneg 1)
  have hQ : (qWeight u : M.V → ℝ≥0∞) =
      fun z => ENNReal.ofReal (M2.dot (toVec z) u ^ 2) := by
    funext z
    exact qWeight_eq_displacement M u z
  rw [hQ]
  simpa only [Nat.mul_one] using h

/-- Second-displacement specialization after source mass transport. -/
theorem spatialFluxLimitENN_second_eq_fluxB (M : SourceModelData)
    (A : ℕ → Finset M.V) (hAmono : Monotone A) (hA : ∀ z, ∃ n, z ∈ A n)
    {r : ℝ} (hr : 0 < r) (hvol : M.cutMoment 1 r ≠ ⊤) (u : Fin M.d → ℝ) :
    spatialFluxLimitENN A (fun z : M.V => M2.dot (toVec z) u ^ (2 * 1))
        0 M.cutProb M.cutEdgeDeriv r =
      ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
        ∫⁻ ω, fluxB (ballWeight M.S.ρ r) (qWeight u) ω ∂(M.cutLaw r) := by
  rw [spatialFluxLimitENN_second_eq_fluxA M A hAmono hA hr hvol u,
    cutLaw_lintegral_fluxA_eq_fluxB M r u]

/-- The anchored identification with its finite first-moment input discharged by strict
subcritical first-moment sharpness. -/
theorem spatialFluxLimitENN_second_eq_fluxA_of_subcritical_first (M : SourceModelData)
    (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤)
    (A : ℕ → Finset M.V) (hAmono : Monotone A) (hA : ∀ z, ∃ n, z ∈ A n)
    {r : ℝ} (hr : 0 < r) (u : Fin M.d → ℝ) :
    spatialFluxLimitENN A (fun z : M.V => M2.dot (toVec z) u ^ 2)
        0 M.cutProb M.cutEdgeDeriv r =
      ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
        ∫⁻ ω, fluxA (ballWeight M.S.ρ r) (qWeight u) ω ∂(M.cutLaw r) := by
  simpa only [Nat.mul_one] using spatialFluxLimitENN_second_eq_fluxA M A hAmono hA hr
    (cutMoment_ne_top_of_subcritical_first M hβ hsub hr 1) u

/-- The transported identification with its finite first-moment input discharged by strict
subcritical first-moment sharpness. -/
theorem spatialFluxLimitENN_second_eq_fluxB_of_subcritical_first (M : SourceModelData)
    (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤)
    (A : ℕ → Finset M.V) (hAmono : Monotone A) (hA : ∀ z, ∃ n, z ∈ A n)
    {r : ℝ} (hr : 0 < r) (u : Fin M.d → ℝ) :
    spatialFluxLimitENN A (fun z : M.V => M2.dot (toVec z) u ^ 2)
        0 M.cutProb M.cutEdgeDeriv r =
      ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
        ∫⁻ ω, fluxB (ballWeight M.S.ρ r) (qWeight u) ω ∂(M.cutLaw r) := by
  simpa only [Nat.mul_one] using spatialFluxLimitENN_second_eq_fluxB M A hAmono hA hr
    (cutMoment_ne_top_of_subcritical_first M hβ hsub hr 1) u

/-- A source-faithful almost-everywhere derivative in the transported source display.
The corner-free compact-window hypotheses and the distinction between an a.e. derivative and
an attained-radius assertion are inherited unchanged from `I58MomentInputs`. -/
theorem exists_ae_hasDerivAt_secondDisplacementMoment_fluxB_of_subcritical_first
    (M : SourceModelData) (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {I : Set ℝ} {a b : ℝ}, (∀ r ∈ I, R ≤ r) → (∀ r ∈ I, r ≤ R + 1) →
      Set.uIcc a b ⊆ I → ∀ (A : ℕ → Finset M.V), Monotone A →
      (∀ x : M.V, ∃ n, x ∈ A n) →
      ∀ (S : ℕ → Finset (Sym2 M.V)), Monotone S → (∀ e : Sym2 M.V, ∃ n, e ∈ S n) →
      (∀ r ∈ I, r ∉ M.cornerRadii) →
      ∀ (u : Fin M.d → ℝ), a ≤ b →
      IntervalIntegrable (fun r => (spatialFluxLimitENN A
        (fun z : M.V => M2.dot (toVec z) u ^ 2) 0 M.cutProb M.cutEdgeDeriv r).toReal)
        volume a b ∧
      ((∫ r in a..b, (spatialFluxLimitENN A (fun z : M.V => M2.dot (toVec z) u ^ 2)
          0 M.cutProb M.cutEdgeDeriv r).toReal)
        = (M2.displacementMoment M 1 b u).toReal
          - (M2.displacementMoment M 1 a u).toReal) ∧
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          (ENNReal.ofReal ((M.betaCrit : ℝ) * (-(deriv M.K x))) *
            ∫⁻ ω, fluxB (ballWeight M.S.ρ x) (qWeight u) ω ∂(M.cutLaw x)).toReal x := by
  obtain ⟨R, hR1, hR⟩ := M.exists_secondDisplacementMoment_flux_package_of_subcritical_first hβ hsub
  refine ⟨R, hR1, ?_⟩
  intro I a b hRI hIR hsubI A hAmono hA S hSmono hS hcorner u hab
  rcases hR hRI hIR hsubI A hAmono hA S hSmono hS hcorner u hab with
    ⟨hInt, hIntegrated, hDer⟩
  refine ⟨hInt, hIntegrated, ?_⟩
  filter_upwards [hDer] with x hx
  intro hxab
  have hxI : x ∈ I := hsubI (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hxab))
  have hxpos : 0 < x := by linarith [hRI x hxI]
  have heq := spatialFluxLimitENN_second_eq_fluxB_of_subcritical_first M hβ hsub A hAmono hA
    hxpos u
  have hderiv := hx hxab
  rw [← heq]
  simpa only [Nat.mul_one] using hderiv

end Orchestration.SourceModelData

end PercLib.CriticalLRP.I58Canonical

end
