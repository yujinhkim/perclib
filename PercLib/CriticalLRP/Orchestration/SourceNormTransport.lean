module

public import PercLib.CriticalLRP.CountableProduct.Marks
public import PercLib.CriticalLRP.Orchestration.SourceModelRowSum

/-!
Ultramath swarm `smx3cyraz`, member `m3`, direction `d3`.

# Unit normalisation is a change of units: the measure transport for the source's law

Source: Hutchcroft, arXiv:2106.06400v3, Theorem 3.1 and the proof of Theorem 1.3 (pp. 16-19),
where the normalisation `∑_{e ∈ E^→_o} J_e = 1` is used, together with the long-range percolation
law `P_β` of arXiv:2508.18807v1 §I.1.2 as formalised in
`PercLib/CriticalLRP/CountableProduct/Marks.lean` (`longRangeMeasure J hJ β`).

The paper's law depends on the pair `(β, J)` only through the products `β J_e`
(each edge is open with probability `1 - exp(-β J_e)`, independently).  Consequently

  `(β, J) ↦ (c β, J / c)`     (`c > 0`)

leaves the *law* — not merely its finite-dimensional marginals — unchanged:

* `bernoulliEdgeProb_div` : the per-edge open probability is literally the same number;
* `longRangeMeasure_div`  : the measures on `Config V` are literally equal;
* `longRangeMeasure_div_apply`, `..._lintegral`, `..._toReal` : hence so is the probability of
  *every* event, measurable or not, and the integral of every functional (in particular of
  `clusterVol`, `clusterMaxVol`, membership in a cluster, ...);
* `atParameter_div` : the stronger coupling statement — the *same* uniform marks produce the
  *same* configuration in the two parameterisations.

Careful with the intensity bookkeeping: the statements are indexed by the *rescaled intensity*
`β' : ℝ≥0` together with the relation `(β' : ℝ) = c * β`, rather than by an anonymous
`⟨c * β, _⟩ : ℝ≥0`.  This keeps every statement free of a proof term and lets `rw` see through
the coercions.

Consequence (`source_law_unit_normalized`): at every `SourceModelData` whose common one-arm total
`A` is positive, the kernel `M.kernel / A` — whose incident sum is `1`, the paper's
`∑_{e ∈ E^→_o} J_e = 1` — driven at intensity `A β` has exactly the law `M.law β` of the raw kernel
at intensity `β`.  The normalisation therefore never changes an event probability; it changes the
constant, which is why the honest constant of Theorem 1.3 is `4 A / β₁`.

Two things this direction must *not* do, and does not:

* It does not claim that the normalised kernel is again a `SourceModelData` with the same `d, α`.
  `profile_div_not_exists_error` proves the opposite: dividing the profile by `A ≠ 1` destroys the
  derivative asymptotic `|K' r| = (1 + δ r) r^{-d-α-1}` with `δ → 0`, while
  `profile_div_exists_error_const` records the honest replacement, constant `1/A`.
* It does not use the rescaling at `c = 0`.  `longRangeMeasure_div_zero_ne` is the guard: at
  `c = 0` Lean's `x / 0 = 0` silently collapses the law to the empty configuration, so `0 < c` is a
  genuine hypothesis and not decoration.
-/

set_option autoImplicit false
set_option linter.hashCommand false

open MeasureTheory Measure ProbabilityTheory unitInterval Filter
open scoped ENNReal NNReal Topology
open PercLib.CriticalLRP

@[expose] public section

namespace SourceNormTransport

/-! ## 1. The law transport `(β, J) ↦ (c β, J / c)` for `c > 0` -/

section General

variable {V : Type*} [Countable V]

/-- **The per-edge open probability is invariant under `(β, J) ↦ (c β, J / c)`.**  This is the
single algebraic fact behind the whole transport: `1 - exp(-(c β)(J_e / c)) = 1 - exp(-β J_e)`
because `c ≠ 0`. -/
theorem bernoulliEdgeProb_div (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) {c : ℝ} (hc : 0 < c)
    {β β' : ℝ≥0} (hβ : (β' : ℝ) = c * (β : ℝ)) (hJ' : ∀ e, 0 ≤ J e / c) :
    bernoulliEdgeProb (fun e => J e / c) hJ' β' = bernoulliEdgeProb J hJ β := by
  funext e
  apply Subtype.ext
  rw [bernoulliEdgeProb_coe, bernoulliEdgeProb_coe, hβ]
  have hc' : c ≠ 0 := ne_of_gt hc
  have key : (c * (β : ℝ)) * (J e / c) = (β : ℝ) * J e := by
    field_simp
  rw [key]

/-- **The long-range percolation law is invariant under `(β, J) ↦ (c β, J / c)`** for `c > 0`.
The two measures on `Config V` are equal, not merely equal on cylinders. -/
theorem longRangeMeasure_div (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) {c : ℝ} (hc : 0 < c)
    {β β' : ℝ≥0} (hβ : (β' : ℝ) = c * (β : ℝ)) (hJ' : ∀ e, 0 ≤ J e / c) :
    longRangeMeasure (fun e => J e / c) hJ' β' = longRangeMeasure J hJ β := by
  rw [longRangeMeasure, longRangeMeasure, bernoulliEdgeProb_div J hJ hc hβ hJ']

/-- **Coupling form.**  The same uniform marks open the same edges in the two parameterisations;
this is stronger than equality of laws and shows the transport is realised on one probability
space, so any event measurable with respect to *any* function of the configuration transports. -/
theorem atParameter_div (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) {c : ℝ} (hc : 0 < c)
    {β β' : ℝ≥0} (hβ : (β' : ℝ) = c * (β : ℝ)) (hJ' : ∀ e, 0 ≤ J e / c) (u : Sym2 V → ℝ) :
    atParameter (bernoulliEdgeProb (fun e => J e / c) hJ' β') u =
      atParameter (bernoulliEdgeProb J hJ β) u := by
  rw [bernoulliEdgeProb_div J hJ hc hβ hJ']

/-- Every event has the same probability under the rescaled parameters.  No measurability
hypothesis is needed: the two measures are equal. -/
theorem longRangeMeasure_div_apply (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) {c : ℝ} (hc : 0 < c)
    {β β' : ℝ≥0} (hβ : (β' : ℝ) = c * (β : ℝ)) (hJ' : ∀ e, 0 ≤ J e / c)
    (A : Set (Config V)) :
    longRangeMeasure (fun e => J e / c) hJ' β' A = longRangeMeasure J hJ β A := by
  rw [longRangeMeasure_div J hJ hc hβ hJ']

/-- The real-valued probability form, which is what a two-intensity comparison consumes. -/
theorem longRangeMeasure_div_apply_toReal (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) {c : ℝ}
    (hc : 0 < c) {β β' : ℝ≥0} (hβ : (β' : ℝ) = c * (β : ℝ)) (hJ' : ∀ e, 0 ≤ J e / c)
    (A : Set (Config V)) :
    (longRangeMeasure (fun e => J e / c) hJ' β' A).toReal =
      (longRangeMeasure J hJ β A).toReal := by
  rw [longRangeMeasure_div J hJ hc hβ hJ']

/-- Every `ℝ≥0∞`-functional has the same integral: cluster volumes, cluster maxima, indicator
functions of events, ... all transport. -/
theorem longRangeMeasure_div_lintegral (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) {c : ℝ}
    (hc : 0 < c) {β β' : ℝ≥0} (hβ : (β' : ℝ) = c * (β : ℝ)) (hJ' : ∀ e, 0 ≤ J e / c)
    (F : Config V → ℝ≥0∞) :
    ∫⁻ ω, F ω ∂(longRangeMeasure (fun e => J e / c) hJ' β') =
      ∫⁻ ω, F ω ∂(longRangeMeasure J hJ β) := by
  rw [longRangeMeasure_div J hJ hc hβ hJ']

/-- **Simultaneous rescaling of two intensities.**  A two-intensity comparison such as (3.1) is
invariant under `(β₁, β₂, J) ↦ (c β₁, c β₂, J / c)`: the probability difference on the left is
*literally* the same number, so the rescaling can only move constants on the right-hand side. -/
theorem rescale_two_intensities (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) {c : ℝ} (hc : 0 < c)
    {β₁ β₁' β₂ β₂' : ℝ≥0} (h₁ : (β₁' : ℝ) = c * (β₁ : ℝ)) (h₂ : (β₂' : ℝ) = c * (β₂ : ℝ))
    (hJ' : ∀ e, 0 ≤ J e / c) (A : Set (Config V)) :
    ((longRangeMeasure (fun e => J e / c) hJ' β₁' A).toReal -
        (longRangeMeasure (fun e => J e / c) hJ' β₂' A).toReal) ^ 2 =
      ((longRangeMeasure J hJ β₁ A).toReal - (longRangeMeasure J hJ β₂ A).toReal) ^ 2 := by
  rw [longRangeMeasure_div J hJ hc h₁ hJ', longRangeMeasure_div J hJ hc h₂ hJ']

end General

/-! ## 2. The source model: normalising the kernel to incident total `1` does not move the law

`M.kernel : Sym2 M.V → ℝ` is the paper's raw kernel `J`, and `M.law β` is `P_β(J)`.  The common
one-arm total `A` (`exists_incidentTotal`) is only known to be nonnegative in production; the value
`0 < A` used below is *not* assumed away: it is exactly the conclusion of the accepted
`.ultramath/smx3b3o7d/m3/SourcePositivity.lean` (`exists_incidentTotal_pos`), so a consumer can
discharge `hA` there.  Nothing else is taken from that file. -/

section SourceModel

open PercLib.CriticalLRP.Orchestration

variable (M : SourceModelData)

/-- **The unit-normalised kernel driven at intensity `A β` has exactly the raw law at intensity
`β`.**  `A` is the common one-arm total of `M.kernel`, so `M.kernel / A` is the paper's normalised
kernel with `∑_{e ∈ E^→_o} J_e = 1`. -/
theorem source_law_div_incidentTotal {A : ℝ} (hA : 0 < A) {β β' : ℝ≥0}
    (hβ : (β' : ℝ) = A * (β : ℝ)) :
    longRangeMeasure (fun e => M.kernel e / A) (fun e => div_nonneg (M.kernel_nonneg e) hA.le) β' =
      M.law β := by
  rw [SourceModelData.law]
  exact longRangeMeasure_div M.kernel M.kernel_nonneg hA hβ _

/-- Event probabilities at the source: the normalised kernel at intensity `A β` and the raw kernel
at intensity `β` agree on *every* event — in particular on the cap-`n` cluster-tail events of the
Theorem 1.3 application.  No measurability hypothesis. -/
theorem source_event_div_incidentTotal {A : ℝ} (hA : 0 < A) {β β' : ℝ≥0}
    (hβ : (β' : ℝ) = A * (β : ℝ)) (E : Set (Config M.V)) :
    longRangeMeasure (fun e => M.kernel e / A)
        (fun e => div_nonneg (M.kernel_nonneg e) hA.le) β' E =
      M.law β E := by
  rw [source_law_div_incidentTotal M hA hβ]

/-- Cluster-volume functionals at the source transport as well. -/
theorem source_lintegral_div_incidentTotal {A : ℝ} (hA : 0 < A) {β β' : ℝ≥0}
    (hβ : (β' : ℝ) = A * (β : ℝ)) (F : Config M.V → ℝ≥0∞) :
    ∫⁻ ω, F ω ∂(longRangeMeasure (fun e => M.kernel e / A)
        (fun e => div_nonneg (M.kernel_nonneg e) hA.le) β') =
      ∫⁻ ω, F ω ∂(M.law β) := by
  rw [source_law_div_incidentTotal M hA hβ]

/-- **The normalised kernel's incident sum is `1`** — the paper's `∑_{e ∈ E^→_o} J_e = 1` — at every
vertex, from the row summability that production proves for every `SourceModelData`. -/
theorem source_row_total_div_incidentTotal {A : ℝ} (hA : 0 < A)
    (hrow : ∀ v : M.V, ∑' x : M.V, M.kernel s(v, x) = A) (v : M.V) :
    ∑' x : M.V, M.kernel s(v, x) / A = 1 := by
  simp only [div_eq_mul_inv]
  rw [tsum_mul_right (f := fun x : M.V => M.kernel s(v, x)) (a := A⁻¹)]
  rw [hrow v]
  exact mul_inv_cancel₀ (ne_of_gt hA)

end SourceModel

/-! ## 3. What survives rescaling: the profile `K / A` is a model in every field but `exists_error`

The transport above is a statement about the *kernel values*, not about the model structure.  It is
therefore worth recording that the model's fields do not survive dividing the profile: the
definitional asymptotic `|K' r| = (1 + δ r) r^{-d-α-1}`, `δ → 0`, is *not* scale invariant, because
a constant rescaling of `K` rescales `K'` and hence moves the leading constant `1`.  The honest
replacement has constant `1/A` (`profile_div_exists_error_const`), and for `A ≠ 1` there is no
`SourceModelData`-shaped error function at all (`profile_div_not_exists_error`).  This is why the
normalised comparison must be stated either with the constant `4 A / β₁` or with the intensity
rescaled — and never by silently re-using the unnormalised model's `d, α`. -/

section Profile

open PercLib.CriticalLRP.Orchestration

variable (M : SourceModelData)

theorem profile_div_nonneg {A : ℝ} (hA : 0 < A) {r : ℝ} (hr : 0 < r) :
    0 ≤ M.K r / A :=
  div_nonneg (M.K_nonneg r hr) hA.le

theorem profile_div_antitoneOn {A : ℝ} (hA : 0 < A) :
    AntitoneOn (fun r : ℝ => M.K r / A) (Set.Ioi 0) := by
  intro x hx y hy hxy
  exact div_le_div_of_nonneg_right (M.K_antitone hx hy hxy) hA.le

theorem profile_div_differentiableOn {A : ℝ} (_hA : 0 < A) :
    DifferentiableOn ℝ (fun r : ℝ => M.K r / A) (Set.Ioi 0) :=
  M.K_diff.div_const A

/-- The defining integral identity survives the rescaling. -/
theorem profile_div_eq_integral {A : ℝ} (hA : 0 < A) {r : ℝ} (hr : 0 < r) :
    M.K r / A = ∫ s in Set.Ioi r, |deriv (fun t : ℝ => M.K t / A) s| := by
  rw [M.K_eq_integral r hr]
  have h : ∀ s : ℝ, |deriv (fun t : ℝ => M.K t / A) s| = |deriv M.K s| / A := by
    intro s
    rw [deriv_div_const, abs_div, abs_of_pos hA]
  simp_rw [h]
  rw [integral_div]

/-- **The derivative asymptotic after rescaling, with the honest constant `1/A`.**  This is the
exact sense in which the rescaled profile is "the same kind of kernel up to units". -/
theorem profile_div_exists_error_const {A : ℝ} (hA : 0 < A) :
    ∃ δ : ℝ → ℝ,
      (∀ r : ℝ, 0 < r → |deriv (fun t : ℝ => M.K t / A) r| =
        (1 / A + δ r) * r ^ (-(M.d : ℝ) - M.α - 1)) ∧
      Tendsto δ atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hlog⟩ := M.exists_error
  refine ⟨fun r => δ r / A, ?_, ?_⟩
  · intro r hr
    rw [deriv_div_const, abs_div, abs_of_pos hA, hδ r hr]
    ring
  · have := hlog.2.div_const A
    simpa using this

/-- **The rescaling is not an operation inside `SourceModelData`.**  For `A ≠ 1` the profile `K / A`
admits no error function of the source's shape: `1 + δ r = (1 + δ₀ r) / A` would have to hold and
would force `1/A = 1` in the limit. -/
theorem profile_div_not_exists_error {A : ℝ} (hA : 0 < A) (hA1 : A ≠ 1) :
    ¬ ∃ δ : ℝ → ℝ,
      (∀ r : ℝ, 0 < r → |deriv (fun t : ℝ => M.K t / A) r| =
        (1 + δ r) * r ^ (-(M.d : ℝ) - M.α - 1)) ∧
      PercLib.CriticalLRP.Analysis.IsLogErrorFunction δ := by
  rintro ⟨δ, hδ, hlog⟩
  obtain ⟨δ₀, hδ₀, hlog₀⟩ := M.exists_error
  have hderiv : ∀ r : ℝ, deriv (fun t : ℝ => M.K t / A) r = deriv M.K r / A :=
    fun r => deriv_div_const A
  have key : ∀ r : ℝ, 0 < r → 1 + δ r = (1 + δ₀ r) / A := by
    intro r hr
    have hrpow : 0 < r ^ (-(M.d : ℝ) - M.α - 1) := Real.rpow_pos_of_pos hr _
    have h1 := hδ r hr
    rw [hderiv r, abs_div, abs_of_pos hA, hδ₀ r hr] at h1
    have h2 : ((1 + δ₀ r) / A) * r ^ (-(M.d : ℝ) - M.α - 1)
        = (1 + δ r) * r ^ (-(M.d : ℝ) - M.α - 1) := by
      rw [div_mul_eq_mul_div]
      exact h1
    exact (mul_right_cancel₀ (ne_of_gt hrpow) h2).symm
  have hlim₁ : Tendsto (fun r : ℝ => 1 + δ r) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hlog.2
  have hlim₂ : Tendsto (fun r : ℝ => (1 + δ₀ r) / A) atTop (𝓝 (1 / A)) := by
    have h₁ : Tendsto (fun r : ℝ => (1 : ℝ) + δ₀ r) atTop (𝓝 (1 + 0)) :=
      Tendsto.add tendsto_const_nhds hlog₀.2
    simpa using h₁.div_const A
  have hcongr : (fun r : ℝ => 1 + δ r) =ᶠ[atTop] (fun r : ℝ => (1 + δ₀ r) / A) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact key r hr
  have hlim₂' : Tendsto (fun r : ℝ => 1 + δ r) atTop (𝓝 (1 / A)) :=
    Tendsto.congr' hcongr.symm hlim₂
  have hone : (1 : ℝ) = 1 / A := tendsto_nhds_unique hlim₁ hlim₂'
  have hAeq : A = 1 := by
    field_simp at hone
    linarith
  exact hA1 hAeq

end Profile

/-! ## 4. The guard at `c = 0`

Lean's `x / 0 = 0` means the rescaling `(β, J) ↦ (c β, J / c)` at `c = 0` maps every kernel to `0`
and the law to the empty configuration.  So `0 < c` in the transport above cannot be dropped. -/

section Guard

variable {V : Type*} [Countable V]

/-- At `c = 0` the rescaled law is the point mass at the empty configuration. -/
theorem longRangeMeasure_div_zero_eq_dirac (J : Sym2 V → ℝ) (hJ' : ∀ e, 0 ≤ J e / (0 : ℝ)) :
    longRangeMeasure (fun e => J e / (0 : ℝ)) hJ' 0 = dirac (∅ : Config V) :=
  longRangeMeasure_zero _ _

/-- **The guard is sharp**: if some edge has positive weight then the `c = 0` rescaling really does
change the law, so the hypothesis `0 < c` is not removable. -/
theorem longRangeMeasure_div_zero_ne (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (e₀ : Sym2 V)
    (hpos : 0 < J e₀) :
    longRangeMeasure (fun e => J e / (0 : ℝ)) (fun e => div_nonneg (hJ e) le_rfl) 0 ≠
      longRangeMeasure J hJ 1 := by
  intro h
  have hzero : longRangeMeasure (fun e => J e / (0 : ℝ)) (fun e => div_nonneg (hJ e) le_rfl) 0
      {ω : Config V | ∀ e ∈ ({e₀} : Finset (Sym2 V)), e ∈ ω} = 0 := by
    rw [longRangeMeasure_div_zero_eq_dirac]
    simp
  rw [h] at hzero
  have hne : longRangeMeasure J hJ 1
      {ω : Config V | ∀ e ∈ ({e₀} : Finset (Sym2 V)), e ∈ ω} ≠ 0 := by
    rw [longRangeMeasure, edgeMeasure_cylinder]
    simp only [Finset.prod_singleton]
    rw [ENNReal.coe_ne_zero]
    intro h0
    have hp : (0 : ℝ) < ((bernoulliEdgeProb J hJ 1 e₀ : unitInterval) : ℝ) := by
      rw [bernoulliEdgeProb_coe]
      have h1 : ((1 : ℝ≥0) : ℝ) * J e₀ = J e₀ := by norm_num
      rw [h1]
      have hexp : Real.exp (-(J e₀)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hcoe : ((bernoulliEdgeProb J hJ 1 e₀ : unitInterval) : ℝ) = 0 := by
      rw [← unitInterval.coe_toNNReal, h0]
      rfl
    linarith
  exact hne hzero

end Guard

/-! ## 5. The remaining normalisation items, and the two conventions kept apart

`source_raw_law_def` records definitionally that the paper's raw law `P_β(J)` is
`longRangeMeasure M.kernel M.kernel_nonneg β`; `kernel_div_row_summable` is the summability the
normalised row inherits from production's `kernel_row_summable`;
`source_two_intensity_div_incidentTotal` is the form in which an assembly of (3.1) needs the
transport (the left-hand side of the comparison is invariant, so the constant is the only thing
that rescales).

`source_law_zero` records where the `β = 0` convention differs from the `β = 0` convention of the
*constants*: the law is trivially the empty configuration, so nothing is lost there, whereas the
constant `|β₂-β₁|²/min{β₁,β₂}` is `0/0 = 0` in Lean and the estimate then fails as a real statement
(accepted counterexample in `.ultramath/smx3b3o7d/m3/SourcePositivity.lean`).  The law transport has
no `β = 0` exception; only `c = 0` is excluded (§4). -/

section Remaining

open PercLib.CriticalLRP.Orchestration

variable (M : SourceModelData)

/-- The paper's raw law `P_β(J)` of the source model, definitionally. -/
theorem source_raw_law_def (β : ℝ≥0) :
    M.law β = longRangeMeasure M.kernel M.kernel_nonneg β := rfl

/-- The normalised row is summable, and it is the raw row divided by `A`. -/
theorem kernel_div_row_summable {A : ℝ} (_hA : 0 < A) (v : M.V) :
    Summable (fun x : M.V => M.kernel s(v, x) / A) :=
  (M.kernel_row_summable v).div_const A

/-- At zero intensity the raw source law is the empty configuration.  No real-division convention is
engaged by the law at `β = 0`; the degenerate `β = 0` case of Theorem 3.1/1.3 is the constant's
`1/β₁`, not the law. -/
theorem source_law_zero : M.law 0 = dirac (∅ : Config M.V) := by
  rw [SourceModelData.law]
  exact longRangeMeasure_zero M.kernel M.kernel_nonneg

/-- **The left-hand side of a two-intensity comparison is invariant under the normalisation**, for
every event `E`: the squared probability difference of the normalised kernel at intensities
`A β₁, A β₂` equals that of the raw kernel at `β₁, β₂`.  Only the right-hand side (the constant and
the revealed weight) can change, which is why the honest constant is `4 A / β₁`. -/
theorem source_two_intensity_div_incidentTotal {A : ℝ} (hA : 0 < A)
    {β₁ β₁' β₂ β₂' : ℝ≥0} (h₁ : (β₁' : ℝ) = A * (β₁ : ℝ)) (h₂ : (β₂' : ℝ) = A * (β₂ : ℝ))
    (E : Set (Config M.V)) :
    ((longRangeMeasure (fun e => M.kernel e / A) (fun e => div_nonneg (M.kernel_nonneg e) hA.le)
          β₁' E).toReal -
        (longRangeMeasure (fun e => M.kernel e / A) (fun e => div_nonneg (M.kernel_nonneg e) hA.le)
          β₂' E).toReal) ^ 2 =
      ((M.law β₁ E).toReal - (M.law β₂ E).toReal) ^ 2 := by
  rw [SourceModelData.law, SourceModelData.law]
  exact rescale_two_intensities M.kernel M.kernel_nonneg hA h₁ h₂ _ E

end Remaining

/-! ## 6. The constant side: exact scaling of the revealed-weight functional

`longRangeMeasure_div` keeps the revealment probabilities `μ (RevSet T k e)` fixed, so the only
change in the revealed weight `∑_e J_e Rev_β(T,e)` is the factor `J_e ↦ J_e / A`.  The identity
below is exact in `ℝ≥0∞` and needs **no summability hypothesis**: at infinite revealed weight both
sides are `⊤`.  This is the reason the Theorem 3.1 right-hand side

  `(|β₂-β₁|² / min{β₁,β₂}) · max{P_{β₁}(E), P_{β₂}(E)} · ∑_e J_e Rev_{β₁}(T,e)`

is invariant under the normalisation: the coefficient gains a factor `A` and the revealed weight
loses the same factor, whatever the revealed weight is. -/

section Weights

variable {V : Type*}

/-- **Exact scaling of the revealed-weight functional in `ℝ≥0∞`.**  No summability hypothesis, and
`⊤` is covered (`⊤ * A⁻¹ = ⊤`). -/
theorem tsum_ofReal_div_mul (J : Sym2 V → ℝ) {A : ℝ} (hA : 0 < A) (w : Sym2 V → ℝ≥0∞) :
    ∑' e, ENNReal.ofReal (J e / A) * w e =
      (∑' e, ENNReal.ofReal (J e) * w e) * (ENNReal.ofReal A)⁻¹ := by
  have h : ∀ e, ENNReal.ofReal (J e / A) * w e
      = (ENNReal.ofReal (J e) * w e) * (ENNReal.ofReal A)⁻¹ := by
    intro e
    rw [ENNReal.ofReal_div_of_pos hA, ENNReal.div_eq_inv_mul]
    ac_rfl
  simp_rw [h]
  exact ENNReal.tsum_mul_right

/-- The shape in which a comparison consumes it: the revealed sets are those of one and the same
measure `μ` for both intensities (which `longRangeMeasure_div` provides), and the time sum is the
paper's `Rev_{β}(T,e)`. -/
theorem revealedWeight_div (J : Sym2 V → ℝ) {A : ℝ} (hA : 0 < A) (μ : Measure (Config V))
    (revSet : ℕ → Sym2 V → Set (Config V)) :
    ∑' e, ENNReal.ofReal (J e / A) * (∑' k, μ (revSet k e)) =
      (∑' e, ENNReal.ofReal (J e) * (∑' k, μ (revSet k e))) * (ENNReal.ofReal A)⁻¹ :=
  tsum_ofReal_div_mul J hA _

/-- **The coefficient `|β₂-β₁|² / min{β₁,β₂}` gains exactly the factor `A`** under
`(β₁,β₂) ↦ (A β₁, A β₂)`; combined with `tsum_ofReal_div_mul` this is the cancellation that makes
the Theorem 3.1 right-hand side invariant. -/
theorem comparisonConstant_mul {A β₁ β₂ : ℝ} (hA : 0 < A) :
    (A * β₂ - A * β₁) ^ 2 / min (A * β₁) (A * β₂)
      = A * ((β₂ - β₁) ^ 2 / min β₁ β₂) := by
  have hmin : min (A * β₁) (A * β₂) = A * min β₁ β₂ := by
    rcases le_total β₁ β₂ with h | h
    · rw [min_eq_left h, min_eq_left (by nlinarith)]
    · rw [min_eq_right h, min_eq_right (by nlinarith)]
  rw [hmin]
  field_simp

/-- **The Theorem 3.1 right-hand side is invariant under the normalisation**, for every revealed
weight, including `⊤`. -/
theorem comparisonRightSide_invariant {A β₁ β₂ : ℝ} (hA : 0 < A) (Rev : ℝ≥0∞) :
    ENNReal.ofReal ((A * β₂ - A * β₁) ^ 2 / min (A * β₁) (A * β₂)) *
        (Rev * (ENNReal.ofReal A)⁻¹) =
      ENNReal.ofReal ((β₂ - β₁) ^ 2 / min β₁ β₂) * Rev := by
  have hA0 : ENNReal.ofReal A ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hA
  have hAt : ENNReal.ofReal A ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [comparisonConstant_mul hA, ENNReal.ofReal_mul hA.le]
  have key : ENNReal.ofReal A * ENNReal.ofReal ((β₂ - β₁) ^ 2 / min β₁ β₂) *
        (Rev * (ENNReal.ofReal A)⁻¹) =
      (ENNReal.ofReal A * (ENNReal.ofReal A)⁻¹) *
        (ENNReal.ofReal ((β₂ - β₁) ^ 2 / min β₁ β₂) * Rev) := by
    ring
  rw [key, ENNReal.mul_inv_cancel hA0 hAt, one_mul]

end Weights

end SourceNormTransport

/-! ## Axiom audit -/
#print axioms SourceNormTransport.tsum_ofReal_div_mul
#print axioms SourceNormTransport.revealedWeight_div
#print axioms SourceNormTransport.comparisonConstant_mul
#print axioms SourceNormTransport.comparisonRightSide_invariant

#print axioms SourceNormTransport.bernoulliEdgeProb_div
#print axioms SourceNormTransport.longRangeMeasure_div
#print axioms SourceNormTransport.atParameter_div
#print axioms SourceNormTransport.longRangeMeasure_div_apply
#print axioms SourceNormTransport.longRangeMeasure_div_apply_toReal
#print axioms SourceNormTransport.longRangeMeasure_div_lintegral
#print axioms SourceNormTransport.rescale_two_intensities
#print axioms SourceNormTransport.source_law_div_incidentTotal
#print axioms SourceNormTransport.source_event_div_incidentTotal
#print axioms SourceNormTransport.source_lintegral_div_incidentTotal
#print axioms SourceNormTransport.source_row_total_div_incidentTotal
#print axioms SourceNormTransport.profile_div_nonneg
#print axioms SourceNormTransport.profile_div_antitoneOn
#print axioms SourceNormTransport.profile_div_differentiableOn
#print axioms SourceNormTransport.profile_div_eq_integral
#print axioms SourceNormTransport.profile_div_exists_error_const
#print axioms SourceNormTransport.profile_div_not_exists_error
#print axioms SourceNormTransport.longRangeMeasure_div_zero_eq_dirac
#print axioms SourceNormTransport.longRangeMeasure_div_zero_ne
#print axioms SourceNormTransport.source_raw_law_def
#print axioms SourceNormTransport.kernel_div_row_summable
#print axioms SourceNormTransport.source_law_zero
#print axioms SourceNormTransport.source_two_intensity_div_incidentTotal
