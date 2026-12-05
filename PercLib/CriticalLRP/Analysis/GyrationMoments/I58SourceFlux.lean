/-
# Lemma I.5.8 at the actual source cut-off law: the total-pivotal-flux bound

Source: T. Hutchcroft, *Critical long-range percolation I: High effective dimension*,
arXiv:2508.18807v1, Lemma I.5.8 (PDF p. 58) and the displayed errors of (I.5.2).

Direction C (`d4`) of swarm `smx6stqzi`: the off-corner infinite-lattice spatial Russo derivative
and its current remainder.  The obstruction isolated here is the *uniform total pivotal mass bound*
— the scalar inequality `hmass` of `RussoInf/SpatialDominated.lean`, whose own docstring records
that it is **not derived from the model** — together with the finiteness of the expected cluster
volume `hvol` at every parameter of the differentiated window.

Everything below is stated at the **actual source model**: for an arbitrary normalized
`M : SourceModelData` (dimension `M.d`, exponent `M.α`, norm `M.S`, kernel `M.K`), the law is
`M.cutLaw r = edgeMeasure (M.cutProb r)` (`Analysis/Cutoff/Deriv.cutLaw_eq_edgeMeasure`, `rfl`) with
the loop-safe cut-off kernel `M.cutKernel r` (`Orchestration/Defs.radialSym`, diagonal value `0`)
and the source derivative weight `M.cutEdgeDeriv r` (`Analysis/Cutoff/Deriv.hasDerivAt_cutProb_off`).
No `hprof`-style positivity hypothesis on all of `Sym2` is used anywhere: monotonicity in the radius
and the incident degree bound are proved from `M.K_antitone` and `M.weight_incident_le`, both of
which are loop-safe.

Contents:

* `SourceModelData.cutKernel_mono`, `cutProb_mono` — the cut-off law increases in the radius.
* `SourceModelData.cutVolume_ne_top_of_rightBound` — `hvol` on a whole radius window from the
  **single** finite-moment input `M.cutMoment 1 c ≠ ⊤` at a right bound `c`.
* `SourceModelData.totalPivotalFlux_le` — the paper's uniform total-pivotal-mass bound
  `2 (∑_{x∈A}|q x|) · D_r · E_r|K_o| ≤ 2 (∑_{x∈A}|q x|) · Dc · E_c|K_o|`.
* `SourceModelData.hasDerivAt_integral_sMomentTrunc_of_topMoment` — the pointwise spatial Russo
  formula for `∑_{x ∈ K_0 ∩ A}⟨x,u⟩²` at `M.cutLaw`, with `hvol`, the flux domination `hdom` and
  `hmass` all discharged.
* `SourceModelData.intervalIntegral_infFlux_sMomentTrunc_of_topMoment` — the radius-uniform
  integrated identity: no continuity of the flux, no `hunif`.
* `SourceModelData.ae_hasDerivAt_infFlux_sMomentTrunc_of_topMoment` — the a.e. radius derivative.

No `sorry`, no `admit`, no `native_decide`, no custom axiom.
-/
module

public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.EdgeMajorant
public import PercLib.CriticalLRP.RussoInf.SpatialDominated
public import PercLib.CriticalLRP.CountableProduct.MonotoneMoments
public import PercLib.CriticalLRP.Analysis.Cutoff.Deriv
public import PercLib.CriticalLRP.Analysis.Cutoff.Continuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open MeasureTheory Measure Filter Finset
open scoped ENNReal NNReal Topology

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace PercLib.CriticalLRP
namespace I58Source

variable {V : Type*} [Countable V]

/-! ## 1. Generic model-independent lemmas -/

/-- **Finiteness of the expected cluster volume passes to dominated edge laws.** -/
theorem lintegral_clusterVol_ne_top_of_le {π κ : Sym2 V → unitInterval} (h : ∀ e, π e ≤ κ e)
    (o : V) (hfin : (∫⁻ ω, clusterVol ω o ∂(edgeMeasure κ)) ≠ ⊤) :
    (∫⁻ ω, clusterVol ω o ∂(edgeMeasure π)) ≠ ⊤ :=
  ne_top_of_le_ne_top hfin (lintegral_clusterVol_mono_of_le h o)

/-- The a.e. radius derivative from an integral representation (Lebesgue differentiation). -/
theorem ae_hasDerivAt_of_eq_add_integral {f g : ℝ → ℝ} {a b : ℝ}
    (hint : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ Set.uIcc a b, f x = f a + ∫ t in a..x, g t) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b → HasDerivAt f (g x) x := by
  filter_upwards [hint.ae_hasDerivAt_integral] with x hx hxIoo
  have hxU : x ∈ Set.uIcc a b := Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hxIoo)
  have h1 : HasDerivAt (fun y => f a + ∫ t in a..y, g t) (g x) x :=
    (hx hxU a Set.left_mem_uIcc).const_add (f a)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hxIoo.1 hxIoo.2] with y hy
  exact h y (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hy))

/-- **Per-edge pivotal bound** for an arbitrary bounded cluster-determined functional. -/
theorem abs_pivotalFlux_le {o : V} (μ : Measure (Config V))
    [IsProbabilityMeasure μ] {g : Config V → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hbound : ∀ ω, |g ω| ≤ m) (hmeas : Measurable g)
    (hdep : ∀ ω η : Config V, cluster ω o = cluster η o → g ω = g η) (e : Sym2 V) :
    |pivotalFlux μ g e| ≤ 2 * m * μ.real {ω : Config V | e ∈ touchSet ω o} := by
  classical
  set s : Set (Config V) := {ω : Config V | e ∈ touchSet ω o} with hs
  have hsmeas : MeasurableSet s := measurableSet_touchSet_mem e
  have hcomp : Integrable (fun ω => (2 * m) * s.indicator (fun _ => (1 : ℝ)) ω) μ := by
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound ?_ 1 ?_
    · exact (Measurable.indicator measurable_const hsmeas).aestronglyMeasurable
    · filter_upwards with ω
      rw [Real.norm_eq_abs]
      by_cases h : ω ∈ s <;> simp [h]
  have hpt : ∀ ω, ‖flipDiff g e ω‖ ≤ (2 * m) * s.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases h : e ∈ touchSet ω o
    · rw [Set.indicator_of_mem (show ω ∈ s from h), mul_one]
      exact abs_flipDiff_le_sup hbound e ω
    · rw [Set.indicator_of_notMem (show ω ∉ s from h), mul_zero]
      have h0 : flipDiff g e ω = 0 := by
        unfold flipDiff
        rw [hdep _ _ (cluster_forceOn_singleton_eq_of_notMem_touchSet h {e}),
          hdep _ _ (cluster_forceOn_singleton_eq_of_notMem_touchSet h ∅), sub_self]
      rw [h0, norm_zero]
  calc |pivotalFlux μ g e| = ‖∫ ω, flipDiff g e ω ∂μ‖ := by
        rw [pivotalFlux, Real.norm_eq_abs]
    _ ≤ ∫ ω, ‖flipDiff g e ω‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (2 * m) * s.indicator (fun _ => (1 : ℝ)) ω ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hcomp ?_
        filter_upwards with ω
        exact hpt ω
    _ = 2 * m * μ.real s := by
        rw [integral_const_mul]
        have h1 : ∫ a : Config V, s.indicator (fun _ => (1 : ℝ)) a ∂μ = μ.real s :=
          integral_indicator_one (μ := μ) hsmeas
        rw [h1]

/-- **The infinite pivotal flux is dominated by the total pivotal weight.** -/
theorem abs_infFluxOf_le_pivotalWeight {o : V}
    (π : ℝ → Sym2 V → unitInterval) (c : ℝ → Sym2 V → ℝ) (r : ℝ)
    {g : Config V → ℝ} {m : ℝ} (hm : 0 ≤ m) (hbound : ∀ ω, |g ω| ≤ m) (hmeas : Measurable g)
    (hdep : ∀ ω η : Config V, cluster ω o = cluster η o → g ω = g η)
    (hdom : Summable fun e : Sym2 V =>
      |c r e| * (2 * max m 0 * (edgeMeasure (π r)).real {ω : Config V | e ∈ touchSet ω o})) :
    |infFluxOf g π c r| ≤ pivotalWeightOf o m π c r := by
  classical
  have hterm : ∀ e : Sym2 V, |c r e * pivotalFlux (edgeMeasure (π r)) g e|
      ≤ |c r e| * (2 * max m 0 *
          (edgeMeasure (π r)).real {ω : Config V | e ∈ touchSet ω o}) := by
    intro e
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact abs_pivotalFlux_le (μ := edgeMeasure (π r)) (le_max_right m 0)
      (fun ω => (hbound ω).trans (le_max_left m 0)) hmeas hdep e
  have habs : Summable fun e : Sym2 V => |c r e * pivotalFlux (edgeMeasure (π r)) g e| :=
    Summable.of_nonneg_of_le (fun e => abs_nonneg _) hterm hdom
  have hnorm : Summable fun e : Sym2 V => ‖c r e * pivotalFlux (edgeMeasure (π r)) g e‖ :=
    habs.congr fun e => (Real.norm_eq_abs _).symm
  calc |infFluxOf g π c r|
      = ‖∑' e : Sym2 V, c r e * pivotalFlux (edgeMeasure (π r)) g e‖ := by
        rw [infFluxOf, Real.norm_eq_abs]
    _ ≤ ∑' e : Sym2 V, ‖c r e * pivotalFlux (edgeMeasure (π r)) g e‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ = ∑' e : Sym2 V, |c r e * pivotalFlux (edgeMeasure (π r)) g e| := by
        simp only [Real.norm_eq_abs]
    _ ≤ ∑' e : Sym2 V, |c r e| * (2 * max m 0 *
          (edgeMeasure (π r)).real {ω : Config V | e ∈ touchSet ω o}) :=
        habs.tsum_le_tsum hterm hdom
    _ = pivotalWeightOf o m π c r := rfl

/-- **Interval integrability of the limit flux.** -/
theorem intervalIntegrable_infFluxOf {o : V}
    (π : ℝ → Sym2 V → unitInterval) (c : ℝ → Sym2 V → ℝ)
    (S : ℕ → Finset (Sym2 V)) {g : Config V → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hbound : ∀ ω, |g ω| ≤ m) (hmeas : Measurable g)
    (hdep : ∀ ω η : Config V, cluster ω o = cluster η o → g ω = g η)
    {I : Set ℝ} {a b : ℝ} (hsub : Set.uIcc a b ⊆ I)
    (hconv : ∀ r ∈ I, Tendsto (fun k => windowFluxOf o g S π c k r) atTop
      (𝓝 (infFluxOf g π c r)))
    (hmeasK : ∀ k, AEStronglyMeasurable (windowFluxOf o g S π c k) volume)
    (hdom : ∀ r ∈ I, Summable fun e : Sym2 V =>
      |c r e| * (2 * max m 0 * (edgeMeasure (π r)).real {ω : Config V | e ∈ touchSet ω o}))
    (hboundint : IntervalIntegrable (pivotalWeightOf o m π c) volume a b) :
    IntervalIntegrable (infFluxOf g π c) volume a b := by
  classical
  rw [intervalIntegrable_iff] at hboundint ⊢
  have hmeasFlux : AEStronglyMeasurable (infFluxOf g π c)
      (volume.restrict (Set.uIoc a b)) := by
    refine aestronglyMeasurable_of_tendsto_ae (μ := volume.restrict (Set.uIoc a b)) atTop
      (fun k => (hmeasK k).mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    exact hconv r (hsub (Set.uIoc_subset_uIcc hr))
  have hIntW : Integrable (pivotalWeightOf o m π c) (volume.restrict (Set.uIoc a b)) :=
    hboundint
  refine hIntW.mono' hmeasFlux ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  have hle := abs_infFluxOf_le_pivotalWeight π c r hm hbound hmeas hdep
    (hdom r (hsub (Set.uIoc_subset_uIcc hr)))
  simpa only [Real.norm_eq_abs] using hle

end I58Source

/-! ## 2. The model's pivotal rate is bounded on a ray-window -/

namespace Orchestration
namespace SourceModelData

variable (M : SourceModelData)

/-- **The model's own per-vertex pivotal rate is bounded on a ray-window.**

The model's error asymptotics give `|K'(r)| = (1 + δ r) r^{-(d+α+1)}` with `δ → 0`; hence on the
window `[R, R+1]` with `R ≥ 1` chosen so that `|δ| ≤ 1` beyond `R`,

  `β_c · (−K'(r)) · |B_r|  ≤  β_c · 2 · |B_{R+1}|`,

using `r^{-(d+α+1)} ≤ 1` for `r ≥ 1` and `B_r ⊆ B_{R+1}`.  This is exactly the input `hDwin` of
`totalPivotalFlux_le`, derived from the model rather than assumed. -/
theorem exists_pivotalRate_bound :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r : ℝ, R ≤ r → r ≤ R + 1 →
      ((M.betaCrit : ℝ) * (-(deriv M.K r))) * ((M.ball r).ncard : ℝ)
        ≤ (M.betaCrit : ℝ) * 2 * ((M.ball (R + 1)).ncard : ℝ) := by
  obtain ⟨δ, hδeq, hδlog⟩ := M.exists_error
  have hδ0 : Tendsto δ atTop (𝓝 0) := hδlog.2
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.1 hδ0 1 one_pos
  refine ⟨max R₀ 1, le_max_right _ _, ?_⟩
  intro r hr hr1
  have hrR₀ : R₀ ≤ r := le_trans (le_max_left _ _) hr
  have h1r : 1 ≤ r := le_trans (le_max_right _ _) hr
  have hrpos : 0 < r := lt_of_lt_of_le one_pos h1r
  have hδr : |δ r| < 1 := by
    have h := hR₀ r hrR₀
    rwa [Real.dist_eq, sub_zero] at h
  have hderiv_nonpos : deriv M.K r ≤ 0 := by
    linarith [M.neg_deriv_K_nonneg hrpos]
  have habs : |deriv M.K r| = -(deriv M.K r) := abs_of_nonpos hderiv_nonpos
  have hval : -(deriv M.K r) = (1 + δ r) * r ^ (-(M.d : ℝ) - M.α - 1) := by
    rw [← habs, hδeq r hrpos]
  have h1δ : 1 + δ r ≤ 2 := by linarith [le_abs_self (δ r), hδr.le]
  have h1δ0 : 0 ≤ 1 + δ r := by linarith [neg_abs_le (δ r), hδr.le]
  have hpow_nonpos : (-(M.d : ℝ) - M.α - 1) ≤ 0 := by
    have hd : (1 : ℝ) ≤ (M.d : ℝ) := by exact_mod_cast M.hd
    linarith [M.hα]
  have hrpow : r ^ (-(M.d : ℝ) - M.α - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1r hpow_nonpos
  have hB : ((M.ball r).ncard : ℝ) ≤ ((M.ball (max R₀ 1 + 1)).ncard : ℝ) := by
    have hsub : M.ball r ⊆ M.ball (max R₀ 1 + 1) := BallAverage.ball_mono M hr1
    exact_mod_cast Set.ncard_le_ncard hsub (BallAverage.ball_finite M (max R₀ 1 + 1))
  have hβ : (0 : ℝ) ≤ (M.betaCrit : ℝ) := M.betaCrit.coe_nonneg
  calc ((M.betaCrit : ℝ) * (-(deriv M.K r))) * ((M.ball r).ncard : ℝ)
      = (M.betaCrit : ℝ) * ((1 + δ r) * r ^ (-(M.d : ℝ) - M.α - 1)) *
          ((M.ball r).ncard : ℝ) := by rw [hval]
    _ ≤ (M.betaCrit : ℝ) * (2 * 1) * ((M.ball (max R₀ 1 + 1)).ncard : ℝ) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hβ) hB (by positivity) ?_
        · exact mul_le_mul h1δ hrpow (by positivity) (by linarith)
        · exact mul_nonneg hβ (by linarith)
    _ = (M.betaCrit : ℝ) * 2 * ((M.ball (max R₀ 1 + 1)).ncard : ℝ) := by ring

end SourceModelData
end Orchestration

/-! ## 3. `hvol` and the total-pivotal-mass bound at the source model -/

namespace Orchestration
namespace SourceModelData

variable (M : SourceModelData)

/-- **`hvol` on a radius window from the single finite-moment input at the right bound.**

`M.cutMoment 1 c ≠ ⊤` is finiteness of the expected cluster volume at the one radius `c`; every
other radius of the window inherits it by monotonicity of the cut-off law (`M.cutProb_mono`,
proved from `M.K_antitone` and the loop-safe `M.cutKernel`). -/
theorem cutVolume_ne_top_of_rightBound {I : Set ℝ} {c : ℝ}
    (hIc : ∀ r ∈ I, r ≤ c) (hIpos : ∀ r ∈ I, 0 < r) (hcpos : 0 < c)
    (htop : M.cutMoment 1 c ≠ ⊤) :
    ∀ r ∈ I, (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw r)) ≠ ⊤ := by
  intro r hr
  refine I58Source.lintegral_clusterVol_ne_top_of_le (π := M.cutProb r) (κ := M.cutProb c)
    (fun e => M.cutProb_mono (hIpos r hr) hcpos (hIc r hr) e) 0 ?_
  simpa only [cutMoment, pow_one, M.cutLaw_eq_edgeMeasure] using htop

/-- **The paper's uniform total-pivotal-mass bound at the source model.**

The per-vertex pivotal rate is `M.weight_incident_le`'s bound
`(β_c · (−K'(r)) · |B_r|)`; `hDwin` bounds it by the single constant `Dc` on the window (for the
model profile this is the boundedness of `r ↦ r^{-d-α-1}|B_r|` on a compact window inside `(0,∞)`).
Then the total pivotal mass `2 (∑_{x∈A}|q x|) · D_r · E_r|K_0|` is dominated by its value at the
right bound `c`, from `M.cutMoment 1 c ≠ ⊤`. -/
theorem totalPivotalFlux_le {I : Set ℝ} {c Dc : ℝ} (hIc : ∀ r ∈ I, r ≤ c)
    (hIpos : ∀ r ∈ I, 0 < r) (hcpos : 0 < c) (hDc : 0 ≤ Dc)
    (A : Finset M.V) (q : M.V → ℝ) (htop : M.cutMoment 1 c ≠ ⊤) :
    ∀ r ∈ I, 2 * (∑ x ∈ A, |q x|) * Dc *
        (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw r)).toReal
      ≤ 2 * (∑ x ∈ A, |q x|) * Dc *
        (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw c)).toReal := by
  intro r hr
  have hmono : (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw r))
      ≤ (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw c)) :=
    lintegral_clusterVol_mono_of_le (fun e => M.cutProb_mono (hIpos r hr) hcpos (hIc r hr) e) 0
  have htop' : (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw c)) ≠ ⊤ := by
    simpa only [cutMoment, pow_one] using htop
  have hEr := ENNReal.toReal_mono htop' hmono
  have hq : (0 : ℝ) ≤ ∑ x ∈ A, |q x| := Finset.sum_nonneg fun x _ => abs_nonneg (q x)
  have h2q : (0 : ℝ) ≤ 2 * (∑ x ∈ A, |q x|) := by linarith
  exact mul_le_mul_of_nonneg_left hEr (mul_nonneg h2q hDc)

/-! ## 3. The spatial Russo formula at `M.cutLaw` -/

/-- **Pointwise spatial Russo formula for the truncated second spatial moment of the source law**,
with `hvol`, the flux domination and the total-pivotal-mass bound discharged.

Remaining hypotheses: measurability in the radius of the window fluxes, strong measurability at the
filter, and continuity at `r₀` of the limit flux — the three parameter-regularity inputs of the
generic exchange.  No `hunif` and no convergence statement about the window index is assumed. -/
theorem hasDerivAt_integral_sMomentTrunc_of_topMoment
    (A : Finset M.V) (q : M.V → ℝ)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hS : ∀ e : Sym2 M.V, ∃ n, e ∈ S n)
    {I : Set ℝ} (hI : IsOpen I) {r0 : ℝ} (hr0 : r0 ∈ I)
    (hIpos : ∀ r ∈ I, 0 < r) (hIcorner : ∀ r ∈ I, r ∉ M.cornerRadii)
    {c Dc : ℝ} (hIc : ∀ r ∈ I, r ≤ c) (hcpos : 0 < c) (hDc : 0 ≤ Dc)
    (hDwin : ∀ r ∈ I, ((M.betaCrit : ℝ) * (-(deriv M.K r))) * ((M.ball r).ncard : ℝ) ≤ Dc)
    (htop : M.cutMoment 1 c ≠ ⊤)
    (hmeasK : ∀ k, AEStronglyMeasurable (windowFluxOf (0 : M.V) (sMomentTrunc q 0 A) S
      M.cutProb M.cutEdgeDeriv k) volume)
    (hmeasinf : StronglyMeasurableAtFilter
      (sMomentInfFlux (V := M.V) (0 : M.V) A q M.cutProb M.cutEdgeDeriv) (𝓝 r0) volume)
    (hcontinf : ContinuousAt
      (sMomentInfFlux (V := M.V) (0 : M.V) A q M.cutProb M.cutEdgeDeriv) r0) :
    HasDerivAt (fun r => ∫ ω : Config M.V, sMomentTrunc (V := M.V) q 0 A ω ∂(M.cutLaw r))
      (sMomentInfFlux (V := M.V) (0 : M.V) A q M.cutProb M.cutEdgeDeriv r0) r0 := by
  classical
  have hvol : ∀ r ∈ I, (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw r)) ≠ ⊤ :=
    M.cutVolume_ne_top_of_rightBound hIc hIpos hcpos htop
  have htop' : (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw c)) ≠ ⊤ := by
    simpa only [cutMoment, pow_one] using htop
  -- the degree bound in the `Decidable`-instance form expected by the generic exchange
  have hdeg : ∀ r ∈ I, ∀ x : M.V, ∀ u : Finset (Sym2 M.V),
      ∑ e ∈ u, |M.cutEdgeDeriv r e| *
        (@ite ℝ (x ∈ e)
          (@Sym2.Mem.decidable M.V (fun a b => Classical.propDecidable (a = b)) x e)
          (1 : ℝ) 0) ≤ Dc := by
    intro r hr x u
    rw [show (∑ e ∈ u, |M.cutEdgeDeriv r e| *
          (@ite ℝ (x ∈ e)
            (@Sym2.Mem.decidable M.V (fun a b => Classical.propDecidable (a = b)) x e)
            (1 : ℝ) 0))
        = ∑ e ∈ u, |M.cutEdgeDeriv r e| *
          (@ite ℝ (x ∈ e)
            (@Sym2.Mem.decidable M.V (fun a b => Fintype.decidablePiFintype a b) x e)
            (1 : ℝ) 0) from by
      refine Finset.sum_congr rfl fun e _ => ?_
      exact congrArg (fun t => |M.cutEdgeDeriv r e| * t)
        (CutoffFlux.ite_inst_irrel _ _ (1 : ℝ) 0)]
    exact (M.weight_incident_le (hIpos r hr) x u).trans (hDwin r hr)
  set B : ℝ := 2 * (∑ x ∈ A, |q x|) * Dc *
    (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw c)).toReal with hB
  have hmass : ∀ r ∈ I, 2 * (∑ x ∈ A, |q x|) * Dc *
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw r)).toReal ≤ B := by
    intro r hr
    simpa only [hB] using M.totalPivotalFlux_le hIc hIpos hcpos hDc A q htop r hr
  have hderivEq : ∀ (e : Sym2 M.V) (r : ℝ), r ∈ I →
      HasDerivAt (fun r' => ((M.cutProb r' e : unitInterval) : ℝ)) (M.cutEdgeDeriv r e) r :=
    fun e r hr => M.hasDerivAt_cutProb_off_of_pos (hIpos r hr) (hIcorner r hr) e
  have hlaw : ∀ r, M.cutLaw r = edgeMeasure (M.cutProb r) := fun r => M.cutLaw_eq_edgeMeasure r
  have key := hasDerivAt_integral_sMomentTrunc_of_uniformMass (V := M.V) (0 : M.V) A q S hSmono
    hS M.cutProb M.cutEdgeDeriv (fun _ => Dc) hI hr0 hderivEq (fun r _ => hDc) hdeg hvol B
    hmass hmeasK hmeasinf hcontinf
  -- transfer along `M.cutLaw r = edgeMeasure (M.cutProb r)`
  have hfun : (fun r => ∫ ω : Config M.V, sMomentTrunc (V := M.V) q 0 A ω
      ∂(edgeMeasure (M.cutProb r)))
      = fun r => ∫ ω : Config M.V, sMomentTrunc (V := M.V) q 0 A ω ∂(M.cutLaw r) := by
    funext r
    rw [hlaw r]
  rw [hfun] at key
  exact key

/-- **The radius-uniform (integrated) spatial Russo identity at the source law.**

No continuity of the limit flux at any radius and no local uniform convergence of the window fluxes
is assumed.  `M.cutMoment 1 c ≠ ⊤` is the single finite-moment input; `hDwin` bounds the per-vertex
pivotal rate `β_c(−K'(r))|B_r|` by the constant `Dc` on the window. -/
theorem intervalIntegral_infFlux_sMomentTrunc_of_topMoment
    (A : Finset M.V) (q : M.V → ℝ)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hS : ∀ e : Sym2 M.V, ∃ n, e ∈ S n)
    {I : Set ℝ} {a b c Dc : ℝ} (hsub : Set.uIcc a b ⊆ I)
    (hIpos : ∀ r ∈ I, 0 < r) (hIcorner : ∀ r ∈ I, r ∉ M.cornerRadii)
    (hIc : ∀ r ∈ I, r ≤ c) (hcpos : 0 < c) (hDc : 0 ≤ Dc)
    (hDwin : ∀ r ∈ I, ((M.betaCrit : ℝ) * (-(deriv M.K r))) * ((M.ball r).ncard : ℝ) ≤ Dc)
    (htop : M.cutMoment 1 c ≠ ⊤)
    (hboundint : IntervalIntegrable (pivotalWeightOf (V := M.V) 0 (∑ x ∈ A, |q x|)
        M.cutProb M.cutEdgeDeriv) volume a b)
    (hmeasK : ∀ k, AEStronglyMeasurable (windowFluxOf (0 : M.V) (sMomentTrunc q 0 A) S
      M.cutProb M.cutEdgeDeriv k) volume) :
    ∫ r in a..b, infFluxOf (sMomentTrunc (V := M.V) q 0 A) M.cutProb M.cutEdgeDeriv r
      = (∫ ω : Config M.V, sMomentTrunc (V := M.V) q 0 A ω ∂(M.cutLaw b))
        - (∫ ω : Config M.V, sMomentTrunc (V := M.V) q 0 A ω ∂(M.cutLaw a)) := by
  classical
  have hm : (0 : ℝ) ≤ ∑ x ∈ A, |q x| := Finset.sum_nonneg fun x _ => abs_nonneg (q x)
  have hvol : ∀ r ∈ I, (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw r)) ≠ ⊤ :=
    M.cutVolume_ne_top_of_rightBound hIc hIpos hcpos htop
  have hvol' : ∀ r ∈ I, (∫⁻ ω, clusterVol ω (0 : M.V) ∂(edgeMeasure (M.cutProb r))) ≠ ⊤ := by
    intro r hr
    rw [← M.cutLaw_eq_edgeMeasure r]
    exact hvol r hr
  have hderiv : ∀ (e : Sym2 M.V) (r : ℝ), r ∈ I →
      HasDerivAt (fun r' => ((M.cutProb r' e : unitInterval) : ℝ)) (M.cutEdgeDeriv r e) r :=
    fun e r hr => M.hasDerivAt_cutProb_off_of_pos (hIpos r hr) (hIcorner r hr) e
  have hdeg : ∀ r ∈ I, ∀ x : M.V, ∀ u : Finset (Sym2 M.V),
      ∑ e ∈ u, |M.cutEdgeDeriv r e| *
        (@ite ℝ (x ∈ e)
          (@Sym2.Mem.decidable M.V (fun a b => Classical.propDecidable (a = b)) x e)
          (1 : ℝ) 0) ≤ Dc := by
    intro r hr x u
    rw [show (∑ e ∈ u, |M.cutEdgeDeriv r e| *
          (@ite ℝ (x ∈ e)
            (@Sym2.Mem.decidable M.V (fun a b => Classical.propDecidable (a = b)) x e)
            (1 : ℝ) 0))
        = ∑ e ∈ u, |M.cutEdgeDeriv r e| *
          (@ite ℝ (x ∈ e)
            (@Sym2.Mem.decidable M.V (fun a b => Fintype.decidablePiFintype a b) x e)
            (1 : ℝ) 0) from by
      refine Finset.sum_congr rfl fun e _ => ?_
      exact congrArg (fun t => |M.cutEdgeDeriv r e| * t)
        (CutoffFlux.ite_inst_irrel _ _ (1 : ℝ) 0)]
    exact (M.weight_incident_le (hIpos r hr) x u).trans (hDwin r hr)
  have hdom : ∀ r ∈ I, Summable fun e : Sym2 M.V =>
      |M.cutEdgeDeriv r e| * (2 * max (∑ x ∈ A, |q x|) 0 *
        (edgeMeasure (M.cutProb r)).real {ω : Config M.V | e ∈ touchSet ω 0}) := by
    intro r hr
    have hbase := summable_abs_weight_touch (o := (0 : M.V))
      (edgeMeasure (M.cutProb r)) (M.cutEdgeDeriv r) (D := Dc) hDc (hdeg r hr) (hvol' r hr)
    refine (hbase.mul_left (2 * max (∑ x ∈ A, |q x|) 0)).congr fun e => ?_
    ring
  have key := intervalIntegral_infFluxOf_eq_sub (V := M.V) (0 : M.V) S hSmono hS
    M.cutProb M.cutEdgeDeriv hm (abs_sMomentTrunc_le q 0 A) (measurable_sMomentTrunc q 0 A)
    (sMomentTrunc_dep q 0 A) (fun ω => tendsto_sMomentTrunc_cutConfig S hSmono hS q 0 A ω)
    hsub hderiv hdom hboundint hmeasK
  simpa only [M.cutLaw_eq_edgeMeasure] using key

/-- **Almost-everywhere spatial Russo derivative at the source law.** -/
theorem ae_hasDerivAt_infFlux_sMomentTrunc_of_topMoment
    (A : Finset M.V) (q : M.V → ℝ)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hS : ∀ e : Sym2 M.V, ∃ n, e ∈ S n)
    {I : Set ℝ} {a b c Dc : ℝ} (hsub : Set.uIcc a b ⊆ I)
    (hIpos : ∀ r ∈ I, 0 < r) (hIcorner : ∀ r ∈ I, r ∉ M.cornerRadii)
    (hIc : ∀ r ∈ I, r ≤ c) (hcpos : 0 < c) (hDc : 0 ≤ Dc)
    (hDwin : ∀ r ∈ I, ((M.betaCrit : ℝ) * (-(deriv M.K r))) * ((M.ball r).ncard : ℝ) ≤ Dc)
    (htop : M.cutMoment 1 c ≠ ⊤)
    (hboundint : IntervalIntegrable (pivotalWeightOf (V := M.V) 0 (∑ x ∈ A, |q x|)
        M.cutProb M.cutEdgeDeriv) volume a b)
    (hmeasK : ∀ k, AEStronglyMeasurable (windowFluxOf (0 : M.V) (sMomentTrunc q 0 A) S
      M.cutProb M.cutEdgeDeriv k) volume)
    (hfluxint : IntervalIntegrable (fun r =>
      infFluxOf (sMomentTrunc (V := M.V) q 0 A) M.cutProb M.cutEdgeDeriv r) volume a b) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
      HasDerivAt (fun r => ∫ ω : Config M.V,
          sMomentTrunc (V := M.V) q 0 A ω ∂(M.cutLaw r))
        (infFluxOf (sMomentTrunc (V := M.V) q 0 A) M.cutProb M.cutEdgeDeriv x) x := by
  refine I58Source.ae_hasDerivAt_of_eq_add_integral hfluxint ?_
  intro x hx
  have hsub' : Set.uIcc a x ⊆ I := (Set.uIcc_subset_uIcc_left hx).trans hsub
  have hid := M.intervalIntegral_infFlux_sMomentTrunc_of_topMoment A q S hSmono hS
    hsub' hIpos hIcorner hIc hcpos hDc hDwin htop
    (hboundint.mono_set (Set.uIcc_subset_uIcc_left hx)) hmeasK
  rw [hid]
  ring

/-- **The total-pivotal-mass bound with the model's own constant.**

`exists_pivotalRate_bound` supplies `R ≥ 1` such that the pivotal rate is bounded by
`Dc = β_c · 2 · |B_{R+1}|` on `[R, R+1]`; hence on every window inside that ray-window the paper's
uniform bound holds with that explicit constant, from the single finite-moment input
`M.cutMoment 1 (R+1) ≠ ⊤`. -/
theorem exists_totalPivotalFlux_le :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {I : Set ℝ}, (∀ r ∈ I, R ≤ r) → (∀ r ∈ I, r ≤ R + 1) →
      ∀ (A : Finset M.V) (q : M.V → ℝ), M.cutMoment 1 (R + 1) ≠ ⊤ →
        ∀ r ∈ I,
          2 * (∑ x ∈ A, |q x|) *
              ((M.betaCrit : ℝ) * 2 * ((M.ball (R + 1)).ncard : ℝ)) *
            (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw r)).toReal
          ≤ 2 * (∑ x ∈ A, |q x|) *
              ((M.betaCrit : ℝ) * 2 * ((M.ball (R + 1)).ncard : ℝ)) *
            (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw (R + 1))).toReal := by
  obtain ⟨R, hR1, hR⟩ := M.exists_pivotalRate_bound
  refine ⟨R, hR1, ?_⟩
  intro I hRI hIR A q htop
  refine M.totalPivotalFlux_le (I := I) (c := R + 1)
    (Dc := (M.betaCrit : ℝ) * 2 * ((M.ball (R + 1)).ncard : ℝ))
    (fun r hr => hIR r hr) (fun r hr => by linarith [hRI r hr]) (by linarith)
    (by positivity) A q htop

/-- **The a.e. spatial Russo derivative with the model's own constant.**

For the ray-window `[R, R+1]` produced by `exists_pivotalRate_bound`, on every corner-free parameter
interval `[a,b]` inside it the truncated second spatial moment of the source law has, at almost
every radius, derivative equal to the infinite pivotal flux; the total-pivotal-mass bound is the
model's own `β_c·2·|B_{R+1}|`, the only model input is `M.cutMoment 1 (R+1) ≠ ⊤`, and neither
continuity of the flux nor `hunif` is assumed. -/
theorem exists_ae_hasDerivAt_infFlux_sMomentTrunc :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {I : Set ℝ} {a b : ℝ}, (∀ r ∈ I, R ≤ r) → (∀ r ∈ I, r ≤ R + 1) →
      Set.uIcc a b ⊆ I → ∀ (A : Finset M.V) (q : M.V → ℝ)
      (S : ℕ → Finset (Sym2 M.V)), Monotone S → (∀ e : Sym2 M.V, ∃ n, e ∈ S n) →
      (∀ r ∈ I, r ∉ M.cornerRadii) → M.cutMoment 1 (R + 1) ≠ ⊤ →
      IntervalIntegrable (pivotalWeightOf (V := M.V) 0 (∑ x ∈ A, |q x|)
        M.cutProb M.cutEdgeDeriv) volume a b →
      (∀ k, AEStronglyMeasurable (windowFluxOf (0 : M.V) (sMomentTrunc q 0 A) S
        M.cutProb M.cutEdgeDeriv k) volume) →
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => ∫ ω : Config M.V,
            sMomentTrunc (V := M.V) q 0 A ω ∂(M.cutLaw r))
          (infFluxOf (sMomentTrunc (V := M.V) q 0 A) M.cutProb M.cutEdgeDeriv x) x := by
  obtain ⟨R, hR1, hR⟩ := M.exists_pivotalRate_bound
  refine ⟨R, hR1, ?_⟩
  intro I a b hRI hIR hsub A q S hSmono hS hcorner htop hboundint hmeasK
  have hDc : (0 : ℝ) ≤ (M.betaCrit : ℝ) * 2 * ((M.ball (R + 1)).ncard : ℝ) := by positivity
  have hDwin : ∀ r ∈ I, ((M.betaCrit : ℝ) * (-(deriv M.K r))) * ((M.ball r).ncard : ℝ)
      ≤ (M.betaCrit : ℝ) * 2 * ((M.ball (R + 1)).ncard : ℝ) :=
    fun r hr => hR r (hRI r hr) (hIR r hr)
  have hposI : ∀ r ∈ I, 0 < r := fun r hr => by linarith [hRI r hr]
  have hvol : ∀ r ∈ I, (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw r)) ≠ ⊤ :=
    M.cutVolume_ne_top_of_rightBound (I := I) (c := R + 1) hIR hposI (by linarith) htop
  have hvol' : ∀ r ∈ I, (∫⁻ ω, clusterVol ω (0 : M.V) ∂(edgeMeasure (M.cutProb r))) ≠ ⊤ := by
    intro r hr
    rw [← M.cutLaw_eq_edgeMeasure r]
    exact hvol r hr
  -- the incident degree bound in the `Decidable`-instance form of the generic exchange
  have hdeg : ∀ r ∈ I, ∀ x : M.V, ∀ u : Finset (Sym2 M.V),
      ∑ e ∈ u, |M.cutEdgeDeriv r e| *
        (@ite ℝ (x ∈ e)
          (@Sym2.Mem.decidable M.V (fun a b => Classical.propDecidable (a = b)) x e)
          (1 : ℝ) 0) ≤ (M.betaCrit : ℝ) * 2 * ((M.ball (R + 1)).ncard : ℝ) := by
    intro r hr x u
    rw [show (∑ e ∈ u, |M.cutEdgeDeriv r e| *
          (@ite ℝ (x ∈ e)
            (@Sym2.Mem.decidable M.V (fun a b => Classical.propDecidable (a = b)) x e)
            (1 : ℝ) 0))
        = ∑ e ∈ u, |M.cutEdgeDeriv r e| *
          (@ite ℝ (x ∈ e)
            (@Sym2.Mem.decidable M.V (fun a b => Fintype.decidablePiFintype a b) x e)
            (1 : ℝ) 0) from by
      refine Finset.sum_congr rfl fun e _ => ?_
      exact congrArg (fun t => |M.cutEdgeDeriv r e| * t)
        (CutoffFlux.ite_inst_irrel _ _ (1 : ℝ) 0)]
    exact (M.weight_incident_le (hposI r hr) x u).trans (hDwin r hr)
  have hdom : ∀ r ∈ I, Summable fun e : Sym2 M.V =>
      |M.cutEdgeDeriv r e| * (2 * max (∑ x ∈ A, |q x|) 0 *
        (edgeMeasure (M.cutProb r)).real {ω : Config M.V | e ∈ touchSet ω 0}) := by
    intro r hr
    have hbase := summable_abs_weight_touch (o := (0 : M.V))
      (edgeMeasure (M.cutProb r)) (M.cutEdgeDeriv r)
      (D := (M.betaCrit : ℝ) * 2 * ((M.ball (R + 1)).ncard : ℝ)) hDc (hdeg r hr) (hvol' r hr)
    refine (hbase.mul_left (2 * max (∑ x ∈ A, |q x|) 0)).congr fun e => ?_
    ring
  have hconv : ∀ r ∈ I, Tendsto (fun k => windowFluxOf (0 : M.V) (sMomentTrunc q 0 A) S
      M.cutProb M.cutEdgeDeriv k r) atTop
      (𝓝 (infFluxOf (sMomentTrunc (V := M.V) q 0 A) M.cutProb M.cutEdgeDeriv r)) := by
    intro r hr
    have hbound' : ∀ ω, |sMomentTrunc (V := M.V) q 0 A ω|
        ≤ max (∑ x ∈ A, |q x|) 0 :=
      fun ω => (abs_sMomentTrunc_le q 0 A ω).trans (le_max_left _ _)
    simpa only [windowFluxOf, infFluxOf] using
      tendsto_windowFlux (edgeMeasure (M.cutProb r)) S (le_max_right _ 0) hbound'
        (measurable_sMomentTrunc q 0 A) (sMomentTrunc_dep q 0 A)
        (fun ω => tendsto_sMomentTrunc_cutConfig S hSmono hS q 0 A ω)
        (M.cutEdgeDeriv r) (hdom r hr)
  have hfluxint : IntervalIntegrable (fun r =>
      infFluxOf (sMomentTrunc (V := M.V) q 0 A) M.cutProb M.cutEdgeDeriv r) volume a b :=
    I58Source.intervalIntegrable_infFluxOf M.cutProb M.cutEdgeDeriv S
      (Finset.sum_nonneg fun x _ => abs_nonneg (q x)) (abs_sMomentTrunc_le q 0 A)
      (measurable_sMomentTrunc q 0 A) (sMomentTrunc_dep q 0 A) hsub hconv hmeasK hdom hboundint
  exact M.ae_hasDerivAt_infFlux_sMomentTrunc_of_topMoment A q S hSmono hS hsub hposI hcorner
    hIR (by linarith) hDc hDwin htop hboundint hmeasK hfluxint

end SourceModelData
end Orchestration

end PercLib.CriticalLRP

/-! ## Axiom audit -/

#print axioms PercLib.CriticalLRP.I58Source.lintegral_clusterVol_ne_top_of_le
#print axioms PercLib.CriticalLRP.I58Source.ae_hasDerivAt_of_eq_add_integral
#print axioms PercLib.CriticalLRP.I58Source.abs_pivotalFlux_le
#print axioms PercLib.CriticalLRP.I58Source.abs_infFluxOf_le_pivotalWeight
#print axioms PercLib.CriticalLRP.I58Source.intervalIntegrable_infFluxOf
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.cutVolume_ne_top_of_rightBound
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.totalPivotalFlux_le
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.hasDerivAt_integral_sMomentTrunc_of_topMoment
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.intervalIntegral_infFlux_sMomentTrunc_of_topMoment
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.ae_hasDerivAt_infFlux_sMomentTrunc_of_topMoment
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.exists_pivotalRate_bound
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.exists_totalPivotalFlux_le
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.exists_ae_hasDerivAt_infFlux_sMomentTrunc
