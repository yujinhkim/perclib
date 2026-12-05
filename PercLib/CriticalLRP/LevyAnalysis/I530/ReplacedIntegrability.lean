/-
Proposition I.5.30 (arXiv:2508.18807v1): edge-replaced integrability and the
common product-over-trees dominant.

This file attacks the two typed analytic inputs recorded as open for I.5.30:

* `hR_int`: integrability of every *edge-replaced* tree diagram, with the
  replacement kernel `R = κ * κ` (the a >= 2 branch) or `R = κ * 1_B * κ`
  (the a < 2 branch), at the actual source stopped kernel `κ` and for
  arbitrary monomial weights;
* `h_bound` / `h_lipsch`: one integrable dominant that works simultaneously for
  every tree diagram with every edge moved to a cutoff `t` in a whole
  neighbourhood of `t = 1`, obtained from uniform (in `t`) exponential moments.

The engine for both is a *family* (edge-dependent) version of the accepted
incidence-change-of-variables integrability theorem: the product over the edges
of a tree may use a different nonnegative kernel on each edge, as soon as each
kernel has an exponential-moment neighbourhood.

The final recurrence displays (I.5.38)/(I.5.39) still require the source's
lambda-derivative identity (I.5.43) at all cutoffs near one; that is not claimed
here.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I530.Brownian.Defs
public import Mathlib.Analysis.Convolution

/-!
# Edge-replaced integrability for the I.5.30 tree diagrams

Everything here is stated for the actual stopped kernel
`piLamStoppedFourierDensity μ hα hα2 1` of the accepted unit-cutoff stable
package, at arbitrary monomial weights, and for the two source replacement
kernels.  No finite window, no conditional majorant hypothesis, and no change
of the target conclusion.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory WithLp
open scoped ENNReal NNReal Topology Pointwise BigOperators

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ## A different marginal density on every coordinate -/

/-- A product of nonnegative marginal densities has an exponential-moment
neighbourhood when each weighted exponential is Haar-integrable.  Family
(edge-indexed) version of `exists_mgf_nhd_withDensity_pi`. -/
theorem exists_mgf_nhd_withDensity_pi_family [CompleteSpace E] {k : ℕ}
    (K : Fin k → E → ℝ) (hK : ∀ i, Measurable (K i))
    (hK0 : ∀ i x, 0 ≤ K i x)
    (D : Set E) (hD : D ∈ 𝓝 0)
    (hmgf : ∀ u ∈ D, ∀ i, Integrable (fun x => K i x * Real.exp (inner ℝ x u)) volume) :
    ∃ Q : Set (PiLp 2 (fun _ : Fin k => E)), Q ∈ 𝓝 0 ∧
      ∀ U ∈ Q, Integrable (fun y : PiLp 2 (fun _ : Fin k => E) =>
        Real.exp (inner ℝ y U))
      (Measure.map (toLp 2) ((Measure.pi (fun _ : Fin k => (volume : Measure E))).withDensity
        (fun x => ∏ i, ENNReal.ofReal (K i (x i))))) := by
  let Q : Set (PiLp 2 (fun _ : Fin k => E)) := {U | ∀ i, U.ofLp i ∈ D}
  have hQ : Q ∈ 𝓝 0 := by
    change ∀ᶠ (U : PiLp 2 (fun _ : Fin k => E)) in 𝓝 0, ∀ i, U.ofLp i ∈ D
    exact Filter.eventually_all.2 fun i =>
      (by fun_prop : ContinuousAt (fun U : PiLp 2 (fun _ : Fin k => E) =>
        U.ofLp i) 0).preimage_mem_nhds hD
  refine ⟨Q, hQ, ?_⟩
  intro U hU
  apply (integrable_map_equiv (MeasurableEquiv.toLp 2 (Fin k → E))
    (fun y : PiLp 2 (fun _ : Fin k => E) => Real.exp (inner ℝ y U))).mpr
  apply (integrable_withDensity_iff_integrable_smul'
    (f := fun x : Fin k → E => ∏ i, ENNReal.ofReal (K i (x i)))
    (g := fun x : Fin k → E => Real.exp (inner ℝ (toLp 2 x) U))
    (by fun_prop : Measurable (fun x : Fin k → E =>
      ∏ i, ENNReal.ofReal (K i (x i))))
    (by filter_upwards with x; exact ENNReal.prod_lt_top fun i hi =>
      ENNReal.ofReal_lt_top)).mpr
  have hInt : Integrable (fun x : Fin k → E =>
      ∏ i, (K i (x i) * Real.exp (inner ℝ (x i) (U.ofLp i))))
      (Measure.pi (fun _ : Fin k => (volume : Measure E))) :=
    Integrable.fintype_prod (μ := fun _ : Fin k => (volume : Measure E))
      (f := fun i x => K i x * Real.exp (inner ℝ x (U.ofLp i)))
      (fun i => hmgf (U.ofLp i) (hU i) i)
  convert hInt using 1
  ext x
  simp only [ENNReal.toReal_prod, ENNReal.toReal_ofReal (hK0 _ _), PiLp.inner_apply,
    Real.exp_sum, smul_eq_mul]
  rw [Finset.prod_mul_distrib]

/-- Any monomial in continuous linear forms is integrable against the exact
product family density on the `L²` product carrier. -/
theorem integrable_clm_pow_withDensity_pi_family [CompleteSpace E] {k : ℕ}
    (K : Fin k → E → ℝ) (hK : ∀ i, Measurable (K i))
    (hK0 : ∀ i x, 0 ≤ K i x)
    (D : Set E) (hD : D ∈ 𝓝 0)
    (hmgf : ∀ u ∈ D, ∀ i, Integrable (fun x => K i x * Real.exp (inner ℝ x u)) volume)
    {ι : Type*} (s : Finset ι)
    (L : ι → StrongDual ℝ (PiLp 2 (fun _ : Fin k => E))) (a : ι → ℕ) :
    Integrable (fun y : PiLp 2 (fun _ : Fin k => E) => ∏ i ∈ s, (L i y) ^ (a i))
      (Measure.map (toLp 2) ((Measure.pi (fun _ : Fin k => (volume : Measure E))).withDensity
        (fun x => ∏ j, ENNReal.ofReal (K j (x j))))) := by
  obtain ⟨Q, hQ, h⟩ := exists_mgf_nhd_withDensity_pi_family
    K hK hK0 D hD hmgf
  exact integrable_finset_clm_pow_of_mgf_nhd _ Q hQ h s L a

/-- Pull the product-monomial integrability back to the actual Lebesgue-density
integrand on ordinary finite function coordinates. -/
theorem integrable_density_mul_clm_pow_pi_family [CompleteSpace E] {k : ℕ}
    (K : Fin k → E → ℝ) (hK : ∀ i, Measurable (K i))
    (hK0 : ∀ i x, 0 ≤ K i x)
    (D : Set E) (hD : D ∈ 𝓝 0)
    (hmgf : ∀ u ∈ D, ∀ i, Integrable (fun x => K i x * Real.exp (inner ℝ x u)) volume)
    {ι : Type*} (s : Finset ι)
    (L : ι → StrongDual ℝ (PiLp 2 (fun _ : Fin k => E))) (a : ι → ℕ) :
    Integrable (fun x : Fin k → E => (∏ j, K j (x j)) *
      ∏ i ∈ s, (L i (toLp 2 x)) ^ (a i))
      (Measure.pi (fun _ : Fin k => (volume : Measure E))) := by
  have h := integrable_clm_pow_withDensity_pi_family K hK hK0 D hD hmgf s L a
  have hm : Integrable (fun x : Fin k → E => ∏ i ∈ s, (L i (toLp 2 x)) ^ (a i))
      ((Measure.pi (fun _ : Fin k => (volume : Measure E))).withDensity
        (fun x => ∏ j, ENNReal.ofReal (K j (x j)))) := by
    exact (integrable_map_equiv (MeasurableEquiv.toLp 2 (Fin k → E))
      (fun y : PiLp 2 (fun _ : Fin k => E) =>
        ∏ i ∈ s, (L i y) ^ (a i))).mp h
  have hout := (integrable_withDensity_iff_integrable_smul'
    (μ := Measure.pi (fun _ : Fin k => (volume : Measure E)))
    (f := fun x : Fin k → E => ∏ j, ENNReal.ofReal (K j (x j)))
    (g := fun x : Fin k → E => ∏ i ∈ s, (L i (toLp 2 x)) ^ (a i))
    (by fun_prop : Measurable (fun x : Fin k → E =>
      ∏ j, ENNReal.ofReal (K j (x j))))
    (by filter_upwards with x; exact ENNReal.prod_lt_top fun j hj =>
      ENNReal.ofReal_lt_top)).mp hm
  simpa only [ENNReal.toReal_prod, ENNReal.toReal_ofReal (hK0 _ _), smul_eq_mul] using hout

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ## A different kernel on every edge of the tree -/

/-- **Edge-dependent tree integrability.**  Arbitrary inner-product monomials
have integrable tree diagrams when each *edge* carries its own nonnegative
measurable kernel with a weighted-exponential neighbourhood.  This is the
product-over-trees bound needed for edge replacement: one edge is replaced by
`R = κ * κ` or `R = κ * 1_B * κ` while all other edges keep `κ`. -/
theorem integrable_tree_diagram_family [CompleteSpace E]
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    (e : Fin k ≃ {q // q ∈ orderedEdges G})
    (K : Fin (k + 1) × Fin (k + 1) → E → ℝ)
    (hK : ∀ q, Measurable (K q)) (hK0 : ∀ q x, 0 ≤ K q x)
    (D : Set E) (hD : D ∈ 𝓝 0)
    (hmgf : ∀ u ∈ D, ∀ q, Integrable (fun x => K q x * Real.exp (inner ℝ x u)) volume)
    {ι : Type*} (s : Finset ι) (v : ι → Fin k) (u : ι → E) (a : ι → ℕ) :
    Integrable (fun x : Fin k → E =>
      (∏ q ∈ orderedEdges G, K q (rootExtend x q.1 - rootExtend x q.2)) *
        ∏ q ∈ s, (inner ℝ (u q) (x (v q))) ^ (a q))
      (Measure.pi (fun _ : Fin k => (volume : Measure E))) := by
  let V := Fin k → E
  let Kf : Fin k → E → ℝ := fun j => K (e j).1
  let J : V ≃ₗ[ℝ] V := incidenceLinearEquiv hG.connected e
  let Jc : V ≃L[ℝ] V := J.toContinuousLinearEquiv
  let C : PiLp 2 (fun _ : Fin k => E) ≃L[ℝ] V :=
    PiLp.continuousLinearEquiv 2 ℝ _
  let L : ι → StrongDual ℝ (PiLp 2 (fun _ : Fin k => E)) := fun q =>
    (innerSL ℝ (u q)).comp (((ContinuousLinearMap.proj (v q) : V →L[ℝ] E)).comp
      ((C.trans J.symm.toContinuousLinearEquiv).toContinuousLinearMap))
  let F : V → ℝ := fun x =>
    (∏ q ∈ orderedEdges G, K q (rootExtend x q.1 - rootExtend x q.2)) *
      ∏ q ∈ s, (inner ℝ (u q) (x (v q))) ^ (a q)
  let H : V → ℝ := fun z => (∏ j, Kf j (z j)) *
    ∏ q ∈ s, (L q (toLp 2 z)) ^ (a q)
  have hInc : Integrable H (Measure.pi (fun _ : Fin k => (volume : Measure E))) := by
    exact integrable_density_mul_clm_pow_pi_family Kf
      (fun j => hK (e j).1) (fun j => hK0 (e j).1) D hD
      (fun w hw j => hmgf w hw (e j).1) s L a
  have hprod (z : V) :
      (∏ q ∈ orderedEdges G, K q (rootExtend (J.symm z) q.1 - rootExtend (J.symm z) q.2)) =
        ∏ j, Kf j (z j) := by
    let f : {q // q ∈ orderedEdges G} → ℝ := fun q =>
      K q.1 (rootExtend (J.symm z) q.1.1 - rootExtend (J.symm z) q.1.2)
    have h := e.prod_comp f
    dsimp [f] at h
    have hatt :
        (∏ q ∈ orderedEdges G,
          K q (rootExtend (J.symm z) q.1 - rootExtend (J.symm z) q.2)) =
          ∏ q ∈ (orderedEdges G).attach, f q := by
      simpa only [f] using (Finset.prod_attach (orderedEdges G)
        (fun q => K q (rootExtend (J.symm z) q.1 - rootExtend (J.symm z) q.2))).symm
    rw [hatt, ← h]
    apply Finset.prod_congr rfl
    intro j hj
    apply congrArg (K (e j).1)
    calc
      rootExtend (J.symm z) (e j).1.1 - rootExtend (J.symm z) (e j).1.2 =
          J (J.symm z) j := (incidenceLinearEquiv_apply hG.connected e (J.symm z) j).symm
      _ = z j := congrFun (J.apply_symm_apply z) j
  have hL (q : ι) (z : V) :
      L q (toLp 2 z) = inner ℝ (u q) ((J.symm z) (v q)) := by
    change inner ℝ (u q) ((J.symm (C (toLp 2 z))) (v q)) =
      inner ℝ (u q) ((J.symm z) (v q))
    rfl
  have hFJ : F ∘ J.symm = H := by
    funext z
    dsimp [F, H]
    rw [hprod z]
    apply congrArg ((∏ j, Kf j (z j)) * ·)
    apply Finset.prod_congr rfl
    intro q hq
    rw [hL q z]
  have hmain : Integrable F
      (Measure.map Jc.symm.toHomeomorph.toMeasurableEquiv
        (Measure.pi (fun _ : Fin k => (volume : Measure E)))) := by
    apply (integrable_map_equiv Jc.symm.toHomeomorph.toMeasurableEquiv F).mpr
    change Integrable (F ∘ J.symm) (Measure.pi (fun _ : Fin k => (volume : Measure E)))
    rw [hFJ]
    exact hInc
  let ρ : Measure V := Measure.pi (fun _ : Fin k => (volume : Measure E))
  let _ : ρ.IsAddHaarMeasure := by
    unfold ρ
    exact { lt_top_of_isCompact := fun _ hK => IsCompact.measure_lt_top hK }
  have hdet : LinearMap.det (J.symm : V →ₗ[ℝ] V) ≠ 0 := J.symm.isUnit_det'.ne_zero
  have hmap : Measure.map (J.symm : V →ₗ[ℝ] V) ρ =
      ENNReal.ofReal |(LinearMap.det (J.symm : V →ₗ[ℝ] V))⁻¹| • ρ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar ρ hdet
  change Integrable F ρ
  change Integrable F (Measure.map (J.symm : V →ₗ[ℝ] V) ρ) at hmain
  rw [hmap] at hmain
  exact (integrable_smul_measure
    (ne_of_gt (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hdet))))
    ENNReal.ofReal_ne_top).mp hmain

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ## Exponential moments of the two source replacement kernels -/

/-- The closed unit ball has a weighted exponential moment: `1_B` is bounded and
compactly supported. -/
theorem integrable_unitBallIndicator_mul_exp (u : E) :
    Integrable (fun y => unitBallIndicator y * Real.exp (inner ℝ y u)) volume := by
  have hb : Measurable (unitBallIndicator : E → ℝ) := by
    unfold unitBallIndicator
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      measurable_const measurable_const
  have hmeas : AEStronglyMeasurable
      (fun y => unitBallIndicator y * Real.exp (inner ℝ y u)) volume :=
    (hb.mul (by fun_prop)).aestronglyMeasurable
  have hdom : Integrable ((Metric.closedBall (0 : E) 1).indicator
      (fun _ => Real.exp ‖u‖)) volume := by
    rw [integrable_indicator_iff (measurableSet_closedBall)]
    exact integrableOn_const (measure_closedBall_lt_top).ne
  refine hdom.mono' hmeas (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Metric.closedBall (0 : E) 1
  · have hnorm : ‖y‖ ≤ 1 := by simpa using hy
    have hinner : inner ℝ y u ≤ ‖u‖ :=
      (real_inner_le_norm y u).trans (by
        calc ‖y‖ * ‖u‖ ≤ 1 * ‖u‖ :=
              mul_le_mul_of_nonneg_right hnorm (norm_nonneg u)
          _ = ‖u‖ := one_mul _)
    have h1 : unitBallIndicator y = 1 := by simp [unitBallIndicator, hnorm]
    have hnn : 0 ≤ unitBallIndicator y * Real.exp (inner ℝ y u) := by
      simp only [h1, one_mul]
      exact (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnn, Set.indicator_of_mem hy, h1, one_mul]
    exact Real.exp_le_exp.mpr hinner
  · have hzero : unitBallIndicator y = 0 := by
      have h1 : ¬ (‖y‖ ≤ 1) := by simpa using hy
      simp [unitBallIndicator, h1]
    rw [hzero, zero_mul, Real.norm_eq_abs, abs_zero, Set.indicator_of_notMem hy]

/-- Multiplicativity of the exponential turns the weighted convolution into an
`L¹` convolution of the weighted kernels. -/
theorem conv_mul_exp_eq_convolution (κ φ : E → ℝ) (u x : E) :
    conv volume κ φ x * Real.exp (inner ℝ x u) =
      ((fun y => κ y * Real.exp (inner ℝ y u)) ⋆[ContinuousLinearMap.mul ℝ ℝ,
        (volume : Measure E)] (fun y => φ y * Real.exp (inner ℝ y u))) x := by
  have h1 : (∫ y, κ (x - y) * φ y ∂volume) = ∫ y, κ y * φ (x - y) ∂volume := by
    have hsub := integral_sub_left_eq_self (fun y : E => κ y * φ (x - y)) volume x
    have hL : (∫ y : E, (fun z : E => κ z * φ (x - z)) (x - y)) =
        ∫ y, κ (x - y) * φ y := by
      apply integral_congr_ae
      filter_upwards with y
      simp
    rw [hL] at hsub
    exact hsub
  rw [conv, h1, convolution_def, mul_comm, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hsum : inner ℝ y u + inner ℝ (x - y) u = inner ℝ x u := by
    rw [← inner_add_left, add_sub_cancel]
  have hexp : Real.exp (inner ℝ y u) * Real.exp (inner ℝ (x - y) u) =
      Real.exp (inner ℝ x u) := by
    rw [← Real.exp_add, hsum]
  rw [← hexp]
  change Real.exp (inner ℝ y u) * Real.exp (inner ℝ (x - y) u) * (κ y * φ (x - y)) =
    (κ y * Real.exp (inner ℝ y u)) * (φ (x - y) * Real.exp (inner ℝ (x - y) u))
  ring

/-- The weighted self-convolution `κ * κ` has a weighted exponential moment
whenever `κ` does. -/
theorem integrable_conv_mul_exp (κ φ : E → ℝ) (u : E)
    (hκ : Integrable (fun y => κ y * Real.exp (inner ℝ y u)) volume)
    (hφ : Integrable (fun y => φ y * Real.exp (inner ℝ y u)) volume) :
    Integrable (fun z => conv volume κ φ z * Real.exp (inner ℝ z u)) volume := by
  have hconv : Integrable ((fun y => κ y * Real.exp (inner ℝ y u)) ⋆[ContinuousLinearMap.mul ℝ ℝ,
      (volume : Measure E)] (fun y => φ y * Real.exp (inner ℝ y u))) volume :=
    hκ.integrable_convolution (L := ContinuousLinearMap.mul ℝ ℝ) hφ
  refine hconv.congr (Eventually.of_forall fun z => ?_)
  exact (conv_mul_exp_eq_convolution κ φ u z).symm

/-- The threefold source kernel `κ * 1_B * κ` has a weighted exponential moment. -/
theorem integrable_conv_unitBall_conv_mul_exp (κ : E → ℝ) (u : E)
    (hκ : Integrable (fun y => κ y * Real.exp (inner ℝ y u)) volume) :
    Integrable (fun z => conv volume (conv volume κ unitBallIndicator) κ z *
      Real.exp (inner ℝ z u)) volume := by
  have hunit := integrable_unitBallIndicator_mul_exp (E := E) u
  exact integrable_conv_mul_exp (conv volume κ unitBallIndicator) κ u
    (integrable_conv_mul_exp κ unitBallIndicator u hκ hunit) hκ

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ## Integrability of an edge-replaced tree diagram -/

/-- **Edge replacement is integrable.**  Replace the kernel on a single edge of a
tree by any nonnegative measurable kernel `R` with a weighted-exponential
neighbourhood; the resulting diagram is still Haar-integrable against arbitrary
inner-product monomials.  This is the `hR_int` input of the recurrence theorem
`spatial_recurrence_of_scaling`. -/
theorem integrable_replacedIntegrand_of_mgf [CompleteSpace E]
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {κ R : E → ℝ} (hκm : Measurable κ) (hκ0 : ∀ x, 0 ≤ κ x)
    (hRm : Measurable R) (hR0 : ∀ x, 0 ≤ R x)
    (Dmg : Set E) (hD : Dmg ∈ 𝓝 0)
    (hmgfκ : ∀ u ∈ Dmg, Integrable (fun x => κ x * Real.exp (inner ℝ x u)) volume)
    (hmgfR : ∀ u ∈ Dmg, Integrable (fun x => R x * Real.exp (inner ℝ x u)) volume)
    {e₀ : Fin (k + 1) × Fin (k + 1)} (he₀ : e₀ ∈ orderedEdges G)
    {ι : Type*} (s : Finset ι) (v : ι → Fin k) (u : ι → E) (a : ι → ℕ) :
    Integrable (fun x : Fin k → E =>
        R (rootExtend x e₀.1 - rootExtend x e₀.2) *
          (∏ e ∈ (orderedEdges G).erase e₀, κ (rootExtend x e.1 - rootExtend x e.2)) *
          ∏ q ∈ s, (inner ℝ (u q) (x (v q))) ^ (a q))
      (Measure.pi (fun _ : Fin k => (volume : Measure E))) := by
  classical
  set K : Fin (k + 1) × Fin (k + 1) → E → ℝ :=
    fun q => if q = e₀ then R else κ with hK
  have hfam := integrable_tree_diagram_family hG (orderedEdgesFinEquiv hG) K
    (fun q => by
      simp only [hK]
      split_ifs with h
      · exact hRm
      · exact hκm)
    (fun q x => by
      simp only [hK]
      split_ifs with h
      · exact hR0 x
      · exact hκ0 x)
    Dmg hD
    (fun w hw q => by
      simp only [hK]
      split_ifs with h
      · exact hmgfR w hw
      · exact hmgfκ w hw)
    s v u a
  refine hfam.congr (Eventually.of_forall fun x => ?_)
  have hprod : (∏ q ∈ orderedEdges G, K q (rootExtend x q.1 - rootExtend x q.2)) =
      R (rootExtend x e₀.1 - rootExtend x e₀.2) *
        ∏ e ∈ (orderedEdges G).erase e₀,
          κ (rootExtend x e.1 - rootExtend x e.2) := by
    rw [← Finset.mul_prod_erase (orderedEdges G)
      (fun q => K q (rootExtend x q.1 - rootExtend x q.2)) he₀]
    congr 1
    · simp only [hK]
      simp
    · apply Finset.prod_congr rfl
      intro e he
      have hne : e ≠ e₀ := Finset.ne_of_mem_erase he
      simp only [hK]
      simp [hne]
  simp only [hprod]

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E]

/-- The production convolution of two measurable real kernels is measurable. -/
theorem measurable_conv (κ φ : E → ℝ) (hκ : Measurable κ) (hφ : Measurable φ) :
    Measurable (conv volume κ φ) := by
  have hsm : StronglyMeasurable (fun p : E × E => κ (p.1 - p.2) * φ p.2) := by
    apply Measurable.stronglyMeasurable
    fun_prop
  have hsm' : StronglyMeasurable
      (Function.uncurry (fun x : E => fun z : E => κ (x - z) * φ z)) := hsm
  have h := hsm'.integral_prod_right (ν := (volume : Measure E))
  exact h.measurable

/-- Nonnegativity of the production convolution of nonnegative kernels. -/
theorem conv_nonneg {κ φ : E → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hφ : ∀ x, 0 ≤ φ x) (x : E) :
    0 ≤ conv volume κ φ x :=
  integral_nonneg fun y => mul_nonneg (hκ (x - y)) (hφ y)

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The actual stopped unit-cutoff kernel has a weighted exponential moment on
the source's MGF neighbourhood. -/
theorem integrable_exp_mul_stoppedKernel (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {u : E} (hu : levyCoshPsi (PiOne α μ) u < 1) :
    Integrable (fun x => piLamStoppedFourierDensity μ hα hα2 1 x *
      Real.exp (inner ℝ x u)) volume :=
  integrable_exp_mul_piOneStoppedFourierDensity μ hα hα2 hu

/-- **`hR_int` for the `α ≥ 2` (Brownian-covariance) replacement kernel `κ * κ`.**
The edge-replaced diagram is Haar-integrable for every tree, every edge and every
inner-product monomial family. -/
theorem integrable_replacedIntegrand_stoppedKernel_conv (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {e₀ : Fin (k + 1) × Fin (k + 1)} (he₀ : e₀ ∈ orderedEdges G)
    {ι : Type*} (s : Finset ι) (v : ι → Fin k) (u : ι → E) (a : ι → ℕ) :
    Integrable (fun x : Fin k → E =>
        conv volume (piLamStoppedFourierDensity μ hα hα2 1)
            (piLamStoppedFourierDensity μ hα hα2 1)
            (rootExtend x e₀.1 - rootExtend x e₀.2) *
          (∏ e ∈ (orderedEdges G).erase e₀,
            piLamStoppedFourierDensity μ hα hα2 1
              (rootExtend x e.1 - rootExtend x e.2)) *
          ∏ q ∈ s, (inner ℝ (u q) (x (v q))) ^ (a q))
      (Measure.pi (fun _ : Fin k => (volume : Measure E))) := by
  refine integrable_replacedIntegrand_of_mgf hG
    (measurable_piLamStoppedFourierDensity μ hα hα2 one_pos)
    (piLamStoppedFourierDensity_nonneg μ hα hα2 one_pos)
    (measurable_conv _ _ (measurable_piLamStoppedFourierDensity μ hα hα2 one_pos)
      (measurable_piLamStoppedFourierDensity μ hα hα2 one_pos))
    (conv_nonneg (piLamStoppedFourierDensity_nonneg μ hα hα2 one_pos)
      (piLamStoppedFourierDensity_nonneg μ hα hα2 one_pos))
    {w | levyCoshPsi (PiOne α μ) w < 1} (nhds_setOf_levyCoshPsi_lt_one μ hα hα2)
    (fun w hw => integrable_exp_mul_stoppedKernel μ hα hα2 hw)
    (fun w hw => integrable_conv_mul_exp _ _ w
      (integrable_exp_mul_stoppedKernel μ hα hα2 hw)
      (integrable_exp_mul_stoppedKernel μ hα hα2 hw))
    he₀ s v u a

/-- **`hR_int` for the `α < 2` replacement kernel `κ * 1_B * κ`.** -/
theorem integrable_replacedIntegrand_stoppedKernel_convBall (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {e₀ : Fin (k + 1) × Fin (k + 1)} (he₀ : e₀ ∈ orderedEdges G)
    {ι : Type*} (s : Finset ι) (v : ι → Fin k) (u : ι → E) (a : ι → ℕ) :
    Integrable (fun x : Fin k → E =>
        conv volume
            (conv volume (piLamStoppedFourierDensity μ hα hα2 1) unitBallIndicator)
            (piLamStoppedFourierDensity μ hα hα2 1)
            (rootExtend x e₀.1 - rootExtend x e₀.2) *
          (∏ e ∈ (orderedEdges G).erase e₀,
            piLamStoppedFourierDensity μ hα hα2 1
              (rootExtend x e.1 - rootExtend x e.2)) *
          ∏ q ∈ s, (inner ℝ (u q) (x (v q))) ^ (a q))
      (Measure.pi (fun _ : Fin k => (volume : Measure E))) := by
  have hmid : Measurable (conv volume (piLamStoppedFourierDensity μ hα hα2 1)
      (unitBallIndicator (E := E))) := by
    apply measurable_conv
    · exact measurable_piLamStoppedFourierDensity μ hα hα2 one_pos
    · unfold unitBallIndicator
      exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
        measurable_const measurable_const
  have hmid0 : ∀ x, 0 ≤ conv volume (piLamStoppedFourierDensity μ hα hα2 1)
      (unitBallIndicator (E := E)) x :=
    conv_nonneg (piLamStoppedFourierDensity_nonneg μ hα hα2 one_pos)
      (fun x => by unfold unitBallIndicator; split_ifs <;> norm_num)
  refine integrable_replacedIntegrand_of_mgf hG
    (measurable_piLamStoppedFourierDensity μ hα hα2 one_pos)
    (piLamStoppedFourierDensity_nonneg μ hα hα2 one_pos)
    (measurable_conv _ _ hmid (measurable_piLamStoppedFourierDensity μ hα hα2 one_pos))
    (conv_nonneg hmid0 (piLamStoppedFourierDensity_nonneg μ hα hα2 one_pos))
    {w | levyCoshPsi (PiOne α μ) w < 1} (nhds_setOf_levyCoshPsi_lt_one μ hα hα2)
    (fun w hw => integrable_exp_mul_stoppedKernel μ hα hα2 hw)
    (fun w hw => integrable_conv_unitBall_conv_mul_exp _ w
      (integrable_exp_mul_stoppedKernel μ hα hα2 hw))
    he₀ s v u a

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

/-! ## The same statements in production `replacedIntegrand` syntax -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **`hR_int`, α ≥ 2 branch, in the production `replacedIntegrand` syntax.**
For every tree, every ordered edge and every vertex-supported inner-product
monomial family, the replaced integrand with `R = κ * κ` is integrable.  The
measure `Measure.pi (fun _ : Fin k => volume)` is definitionally the production
`piLebesgue d k` on the carrier `Fin k → (Fin d → ℝ)`. -/
theorem integrable_replacedIntegrand_stoppedKernel_conv_prod
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {e₀ : Fin (k + 1) × Fin (k + 1)} (he₀ : e₀ ∈ orderedEdges G)
    {ι : Type*} (s : Finset ι) (v : ι → Fin k) (u : ι → E) (a : ι → ℕ) :
    Integrable (replacedIntegrand G (piLamStoppedFourierDensity μ hα hα2 1)
      (conv volume (piLamStoppedFourierDensity μ hα hα2 1)
        (piLamStoppedFourierDensity μ hα hα2 1))
      (fun i x => ∏ q ∈ s with v q = i, (inner ℝ (u q) x) ^ (a q))
      e₀) (Measure.pi (fun _ : Fin k => (volume : Measure E))) := by
  have h := integrable_replacedIntegrand_stoppedKernel_conv μ hα hα2 hG he₀ s v u a
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [replacedIntegrand]
  congr 1
  calc (∏ q ∈ s, (inner ℝ (u q) (x (v q))) ^ (a q)) =
      ∏ i, ∏ q ∈ s with v q = i, (inner ℝ (u q) (x (v q))) ^ (a q) :=
        (Finset.prod_fiberwise s v (fun q => (inner ℝ (u q) (x (v q))) ^ (a q))).symm
    _ = ∏ i, ∏ q ∈ s with v q = i, (inner ℝ (u q) (x i)) ^ (a q) := by
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr rfl
        intro q hq
        rw [(Finset.mem_filter.mp hq).2]

/-- **`hR_int`, α < 2 branch, in the production `replacedIntegrand` syntax**,
with the threefold kernel `R = κ * 1_B * κ`. -/
theorem integrable_replacedIntegrand_stoppedKernel_convBall_prod
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {e₀ : Fin (k + 1) × Fin (k + 1)} (he₀ : e₀ ∈ orderedEdges G)
    {ι : Type*} (s : Finset ι) (v : ι → Fin k) (u : ι → E) (a : ι → ℕ) :
    Integrable (replacedIntegrand G (piLamStoppedFourierDensity μ hα hα2 1)
      (conv volume (conv volume (piLamStoppedFourierDensity μ hα hα2 1) unitBallIndicator)
        (piLamStoppedFourierDensity μ hα hα2 1))
      (fun i x => ∏ q ∈ s with v q = i, (inner ℝ (u q) x) ^ (a q))
      e₀) (Measure.pi (fun _ : Fin k => (volume : Measure E))) := by
  have h := integrable_replacedIntegrand_stoppedKernel_convBall μ hα hα2 hG he₀ s v u a
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [replacedIntegrand]
  congr 1
  calc (∏ q ∈ s, (inner ℝ (u q) (x (v q))) ^ (a q)) =
      ∏ i, ∏ q ∈ s with v q = i, (inner ℝ (u q) (x (v q))) ^ (a q) :=
        (Finset.prod_fiberwise s v (fun q => (inner ℝ (u q) (x (v q))) ^ (a q))).symm
    _ = ∏ i, ∏ q ∈ s with v q = i, (inner ℝ (u q) (x i)) ^ (a q) := by
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr rfl
        intro q hq
        rw [(Finset.mem_filter.mp hq).2]

/-! ## `hR_int` exactly as the production recurrence consumes it -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Edge-replaced integrability in `replacedIntegrand` syntax for an abstract
kernel with a weighted-exponential neighbourhood. -/
theorem integrable_replacedIntegrand_of_mgf_prod [CompleteSpace E]
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {κ R : E → ℝ} (hκm : Measurable κ) (hκ0 : ∀ x, 0 ≤ κ x)
    (hRm : Measurable R) (hR0 : ∀ x, 0 ≤ R x)
    (Dmg : Set E) (hD : Dmg ∈ 𝓝 0)
    (hmgfκ : ∀ u ∈ Dmg, Integrable (fun x => κ x * Real.exp (inner ℝ x u)) volume)
    (hmgfR : ∀ u ∈ Dmg, Integrable (fun x => R x * Real.exp (inner ℝ x u)) volume)
    {e₀ : Fin (k + 1) × Fin (k + 1)} (he₀ : e₀ ∈ orderedEdges G)
    {ι : Type*} (s : Finset ι) (v : ι → Fin k) (u : ι → E) (a : ι → ℕ) :
    Integrable (replacedIntegrand G κ R
      (fun i x => ∏ q ∈ s with v q = i, (inner ℝ (u q) x) ^ (a q)) e₀)
      (Measure.pi (fun _ : Fin k => (volume : Measure E))) := by
  have h := integrable_replacedIntegrand_of_mgf hG hκm hκ0 hRm hR0 Dmg hD
    hmgfκ hmgfR he₀ s v u a
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [replacedIntegrand]
  congr 1
  calc (∏ q ∈ s, (inner ℝ (u q) (x (v q))) ^ (a q)) =
      ∏ i, ∏ q ∈ s with v q = i, (inner ℝ (u q) (x (v q))) ^ (a q) :=
        (Finset.prod_fiberwise s v (fun q => (inner ℝ (u q) (x (v q))) ^ (a q))).symm
    _ = ∏ i, ∏ q ∈ s with v q = i, (inner ℝ (u q) (x i)) ^ (a q) := by
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr rfl
        intro q hq
        rw [(Finset.mem_filter.mp hq).2]

/-- **`hR_int` in production `parametricReplacedIntegrand` form.**  If the
parameter family equals the source kernel `κ` at parameter one, the parameter
derivative at one is `c` times a nonnegative kernel `R` with a weighted
exponential moment, then every edge-replaced parametric integrand at parameter
one is integrable.  This is verbatim the `hR_int` premise of
`spatial_recurrence_of_scaling`. -/
theorem integrable_parametricReplacedIntegrand_of_mgf [CompleteSpace E]
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    (K : ℝ → E → ℝ) (D : ℝ → E → ℝ) {κ R : E → ℝ} (c : ℝ)
    (hκm : Measurable κ) (hκ0 : ∀ x, 0 ≤ κ x)
    (hRm : Measurable R) (hR0 : ∀ x, 0 ≤ R x)
    (Dmg : Set E) (hD : Dmg ∈ 𝓝 0)
    (hmgfκ : ∀ u ∈ Dmg, Integrable (fun x => κ x * Real.exp (inner ℝ x u)) volume)
    (hmgfR : ∀ u ∈ Dmg, Integrable (fun x => R x * Real.exp (inner ℝ x u)) volume)
    (hKone : K 1 = κ) (hDone : D 1 = fun z => c * R z)
    {e₀ : Fin (k + 1) × Fin (k + 1)} (he₀ : e₀ ∈ orderedEdges G)
    {ι : Type*} (s : Finset ι) (v : ι → Fin k) (u : ι → E) (a : ι → ℕ) :
    Integrable (parametricReplacedIntegrand G K D
      (fun i x => ∏ q ∈ s with v q = i, (inner ℝ (u q) x) ^ (a q)) e₀ 1)
      (Measure.pi (fun _ : Fin k => (volume : Measure E))) := by
  have h := integrable_replacedIntegrand_of_mgf_prod hG hκm hκ0 hRm hR0 Dmg hD
    hmgfκ hmgfR he₀ s v u a
  have h2 := h.smul c
  refine h2.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, parametricReplacedIntegrand, replacedIntegrand,
    hKone, hDone]
  ring

/-! ## The remaining ordinary inputs of the recurrence, in parametric syntax -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The monomial weight attached to a vertex. -/
noncomputable def vertexMonomial {k : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Fin k)
    (u : ι → E) (a : ι → ℕ) (i : Fin k) (x : E) : ℝ :=
  ∏ q ∈ s with v q = i, (inner ℝ (u q) x) ^ (a q)

theorem measurable_vertexMonomial {k : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Fin k)
    (u : ι → E) (a : ι → ℕ) (i : Fin k) :
    Measurable (vertexMonomial s v u a i) := by
  unfold vertexMonomial
  fun_prop

/-- **`hF_int` in the production parametric syntax.**  The parametric integral at
parameter one is the original spatial diagram, already proved integrable. -/
theorem integrable_parametricIntegrand_stopped {k : ℕ} {G : SimpleGraph (Fin (k + 1))}
    (hG : G.IsTree) (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {ι : Type*} (s : Finset ι) (v : ι → Fin k) (u : ι → E) (a : ι → ℕ) :
    Integrable (parametricIntegrand G (fun lam => piLamStoppedFourierDensity μ hα hα2 lam)
      (vertexMonomial s v u a) 1) (Measure.pi (fun _ : Fin k => (volume : Measure E))) := by
  have h := integrable_piOneStoppedFourierDensity_spatialIntegrand μ hα hα2 hG s v u a
  convert h using 1
  ext x
  rfl

/-- **`hF_meas` in the production parametric syntax**, at every positive parameter. -/
theorem aestronglyMeasurable_parametricIntegrand_stopped {k : ℕ}
    {G : SimpleGraph (Fin (k + 1))} (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam)
    {ι : Type*} (s : Finset ι) (v : ι → Fin k) (u : ι → E) (a : ι → ℕ) :
    AEStronglyMeasurable (parametricIntegrand G (fun t => piLamStoppedFourierDensity μ hα hα2 t)
      (vertexMonomial s v u a) lam) (Measure.pi (fun _ : Fin k => (volume : Measure E))) := by
  have hre : ∀ i : Fin (k + 1), Measurable (fun x : Fin k → E => rootExtend x i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [rootExtend_zero]
      exact measurable_const
    · simpa only [rootExtend_succ] using measurable_pi_apply j
  apply Measurable.aestronglyMeasurable
  unfold parametricIntegrand
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro e _
    exact (measurable_piLamStoppedFourierDensity μ hα hα2 hlam).comp
      ((hre e.1).sub (hre e.2))
  · apply Finset.measurable_prod
    intro i _
    exact (measurable_vertexMonomial s v u a i).comp (by fun_prop)

end PercLib.CriticalLRP.LevyAnalysis

#print axioms
  PercLib.CriticalLRP.LevyAnalysis.integrable_replacedIntegrand_of_mgf_prod
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.integrable_parametricReplacedIntegrand_of_mgf
#print axioms PercLib.CriticalLRP.LevyAnalysis.measurable_conv
#print axioms PercLib.CriticalLRP.LevyAnalysis.conv_mul_exp_eq_convolution
#print axioms PercLib.CriticalLRP.LevyAnalysis.integrable_conv_mul_exp
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.integrable_conv_unitBall_conv_mul_exp
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.integrable_parametricIntegrand_stopped
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.aestronglyMeasurable_parametricIntegrand_stopped
#print axioms PercLib.CriticalLRP.LevyAnalysis.integrable_tree_diagram_family
#print axioms PercLib.CriticalLRP.LevyAnalysis.integrable_replacedIntegrand_of_mgf
#print axioms PercLib.CriticalLRP.LevyAnalysis.integrable_replacedIntegrand_stoppedKernel_conv
#print axioms PercLib.CriticalLRP.LevyAnalysis.integrable_replacedIntegrand_stoppedKernel_convBall
#print axioms PercLib.CriticalLRP.LevyAnalysis.integrable_replacedIntegrand_stoppedKernel_conv_prod
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.integrable_replacedIntegrand_stoppedKernel_convBall_prod
