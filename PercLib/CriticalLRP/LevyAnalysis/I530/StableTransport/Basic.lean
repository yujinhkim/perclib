module

public import PercLib.CriticalLRP.LevyAnalysis.I530.StableTreeRecurrence.Basic
public import PercLib.CriticalLRP.LevyAnalysis.BrownianStoppedDensity.CovarianceClock.Basic
public import PercLib.CriticalLRP.LevyAnalysis.I535.Fourier
public import PercLib.CriticalLRP.Orchestration.FlatNorm.Defs

/-!
Migration source: `.ultramath/smx743hoa/m1/Basic.lean` (accepted PARTIAL scope).
Integration base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480.
-/

/-!
# Jacobian-exact linear transport for stable tree recurrence

The middle factor of `κ * 1_B * κ` is an unscaled indicator.  It is not a
probability density unless the transported ball has unit volume.  Keeping that
factor separate gives an exact determinant-dependent recurrence and identifies
unit-ball volume one as the normalization which removes the determinant.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open PercLib.CriticalLRP.TreeRecurrence
open PercLib.CriticalLRP.Orchestration
open scoped ENNReal NNReal Topology Pointwise BigOperators FourierTransform
open scoped RealInnerProductSpace Convolution

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The absolute spatial Jacobian of a linear self-equivalence. -/
noncomputable def stableLinearJacobian (e : E ≃ₗ[ℝ] E) : ℝ :=
  |(LinearMap.det (e : E →ₗ[ℝ] E))|

/-- The ellipsoid obtained by transporting the genuine closed Euclidean unit ball. -/
def stableTransportedUnitBall (e : E ≃ₗ[ℝ] E) : Set E :=
  e '' Metric.closedBall (0 : E) 1

/-- The Minkowski norm whose closed unit ball is the transported ellipsoid. -/
noncomputable def stableTransportedNorm (e : E ≃ₗ[ℝ] E) (x : E) : ℝ :=
  ‖e.symm x‖

/-- This indicator carries no density Jacobian. -/
noncomputable def stableTransportedBallIndicator (e : E ≃ₗ[ℝ] E) (x : E) : ℝ :=
  unitBallIndicator (e.symm x)

/-- The literal transported replacement `κ_e * 1_{eB} * κ_e`. -/
noncomputable def stableTransportedReplacement (e : E ≃ₗ[ℝ] E) (K : E → ℝ) : E → ℝ :=
  fun x => conv volume
    (conv volume (linearTransportDensity e K) (stableTransportedBallIndicator e))
    (linearTransportDensity e K) x

/-- Riesz representative of the linear form pulled back through `e.symm`. -/
noncomputable def stableTransportedVector (e : E ≃ₗ[ℝ] E) (u : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    ((innerSL ℝ u).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Grouped monomials with each linear form transported contragrediently. -/
noncomputable def stableTransportedMonomial {k : ℕ} {τ : Type*}
    (e : E ≃ₗ[ℝ] E) (s : Finset τ) (v : τ → Fin k) (u : τ → E) (a : τ → ℕ) :
    Fin k → E → ℝ :=
  vertexMonomial s v (fun q => stableTransportedVector e (u q)) a

lemma stableLinearJacobian_pos (e : E ≃ₗ[ℝ] E) : 0 < stableLinearJacobian e := by
  exact abs_pos.mpr e.isUnit_det'.ne_zero

lemma stableLinearJacobian_ne_zero (e : E ≃ₗ[ℝ] E) : stableLinearJacobian e ≠ 0 :=
  (stableLinearJacobian_pos e).ne'

lemma stableTransportedVector_inner (e : E ≃ₗ[ℝ] E) (u x : E) :
    inner ℝ (stableTransportedVector e u) x = inner ℝ u (e.symm x) := by
  exact InnerProductSpace.toDual_symm_apply

lemma stableTransportedMonomial_apply {k : ℕ} {τ : Type*}
    (e : E ≃ₗ[ℝ] E) (s : Finset τ) (v : τ → Fin k) (u : τ → E) (a : τ → ℕ)
    (i : Fin k) (x : E) :
    stableTransportedMonomial e s v u a i x = vertexMonomial s v u a i (e.symm x) := by
  classical
  simp only [stableTransportedMonomial, vertexMonomial, stableTransportedVector_inner]

lemma stableTransportedNorm_unitBall (e : E ≃ₗ[ℝ] E) :
    {x | stableTransportedNorm e x ≤ 1} = stableTransportedUnitBall e := by
  ext x
  constructor
  · intro hx
    exact ⟨e.symm x, by simpa [stableTransportedNorm] using hx, e.apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [stableTransportedNorm] using hy

/-- The product equivalence and its determinant, in the form used by Haar transport. -/
noncomputable def stableProductEquiv {k : ℕ} (e : E ≃ₗ[ℝ] E) :
    (Fin k → E) ≃ₗ[ℝ] (Fin k → E) :=
  LinearEquiv.piCongrRight (fun _ : Fin k => e)

lemma stableProductEquiv_apply {k : ℕ} (e : E ≃ₗ[ℝ] E) (x : Fin k → E) (i : Fin k) :
    stableProductEquiv e x i = e (x i) := rfl

lemma stableProductEquiv_symm_apply {k : ℕ} (e : E ≃ₗ[ℝ] E)
    (x : Fin k → E) (i : Fin k) : (stableProductEquiv e).symm x i = e.symm (x i) := rfl

lemma det_stableProductEquiv {k : ℕ} (e : E ≃ₗ[ℝ] E) :
    LinearMap.det (stableProductEquiv (k := k) e).toLinearMap =
      (LinearMap.det (e : E →ₗ[ℝ] E)) ^ k := by
  let ep : (Fin k → E) →ₗ[ℝ] (Fin k → E) :=
    LinearMap.pi (fun i : Fin k => (e : E →ₗ[ℝ] E).comp (LinearMap.proj i))
  have he : (stableProductEquiv (k := k) e).toLinearMap = ep := by
    ext x i
    rfl
  rw [he, LinearMap.det_pi]
  simp

lemma abs_det_stableProductEquiv {k : ℕ} (e : E ≃ₗ[ℝ] E) :
    |LinearMap.det (stableProductEquiv (k := k) e).toLinearMap| =
      stableLinearJacobian e ^ k := by
  rw [det_stableProductEquiv, stableLinearJacobian, abs_pow]

lemma rootExtend_stableProductEquiv_symm {k : ℕ} (e : E ≃ₗ[ℝ] E)
    (x : Fin k → E) (i : Fin (k + 1)) :
    rootExtend ((stableProductEquiv e).symm x) i = e.symm (rootExtend x i) := by
  induction i using Fin.cases with
  | zero => simp
  | succ j => simp [stableProductEquiv_symm_apply]

/-- Haar change of variables on all non-root vertex coordinates at once. -/
lemma integral_comp_stableProductEquiv_symm {k : ℕ} (e : E ≃ₗ[ℝ] E)
    (f : (Fin k → E) → ℝ) :
    let ρ : Measure (Fin k → E) := Measure.pi fun _ : Fin k => volume
    (∫ x, f ((stableProductEquiv e).symm x) ∂ρ) =
      stableLinearJacobian e ^ k * ∫ z, f z ∂ρ := by
  classical
  dsimp only
  let ρ : Measure (Fin k → E) := Measure.pi fun _ : Fin k => volume
  let _ : ρ.IsAddHaarMeasure := by
    exact { lt_top_of_isCompact := fun _ hK => IsCompact.measure_lt_top hK }
  have h := integral_comp_linearEquiv_symm ρ (stableProductEquiv e) f
  rw [abs_det_stableProductEquiv] at h
  simpa only [smul_eq_mul] using h

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

private lemma stableTransportDensity_factor (e : E ≃ₗ[ℝ] E) :
    |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| = (stableLinearJacobian e)⁻¹ := by
  rw [stableLinearJacobian, abs_inv]

private lemma stableTransported_sub {k : ℕ} (e : E ≃ₗ[ℝ] E)
    (x : Fin k → E) (q : Fin (k + 1) × Fin (k + 1)) :
    e.symm (rootExtend x q.1 - rootExtend x q.2) =
      rootExtend ((stableProductEquiv e).symm x) q.1 -
        rootExtend ((stableProductEquiv e).symm x) q.2 := by
  rw [map_sub, rootExtend_stableProductEquiv_symm, rootExtend_stableProductEquiv_symm]

lemma spatialIntegrand_stableTransport {k : ℕ} {G : SimpleGraph (Fin (k + 1))}
    (hG : G.IsTree) (e : E ≃ₗ[ℝ] E) (K : E → ℝ) (P : Fin k → E → ℝ) (x : Fin k → E) :
    spatialIntegrand G (linearTransportDensity e K) (fun i y => P i (e.symm y)) x =
      (stableLinearJacobian e)⁻¹ ^ k * spatialIntegrand G K P ((stableProductEquiv e).symm x) := by
  classical
  simp only [spatialIntegrand, linearTransportDensity]
  simp_rw [stableTransported_sub, stableProductEquiv_symm_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, card_orderedEdges_of_isTree hG,
    stableTransportDensity_factor]
  ring

lemma replacedIntegrand_stableTransport {k : ℕ} {G : SimpleGraph (Fin (k + 1))}
    (e : E ≃ₗ[ℝ] E) (K R : E → ℝ) (P : Fin k → E → ℝ)
    (q : Fin (k + 1) × Fin (k + 1)) (x : Fin k → E) :
    replacedIntegrand G (linearTransportDensity e K) (fun y => R (e.symm y))
        (fun i y => P i (e.symm y)) q x =
      (stableLinearJacobian e)⁻¹ ^ ((orderedEdges G).erase q).card *
        replacedIntegrand G K R P q ((stableProductEquiv e).symm x) := by
  classical
  simp only [replacedIntegrand, linearTransportDensity]
  simp_rw [stableTransported_sub, stableProductEquiv_symm_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, stableTransportDensity_factor]
  ring

/-- Spatial diagrams are invariant under the exactly normalized density/Haar transport. -/
lemma spatialIntegral_stableTransport {k : ℕ} {G : SimpleGraph (Fin (k + 1))}
    (hG : G.IsTree) (e : E ≃ₗ[ℝ] E) (K : E → ℝ) (P : Fin k → E → ℝ) :
    let ρ : Measure (Fin k → E) := Measure.pi fun _ : Fin k => volume
    spatialIntegral G (linearTransportDensity e K) (fun i y => P i (e.symm y)) ρ =
      spatialIntegral G K P ρ := by
  classical
  dsimp only [spatialIntegral]
  let ρ : Measure (Fin k → E) := Measure.pi fun _ : Fin k => volume
  have hchange := integral_comp_stableProductEquiv_symm e (spatialIntegrand G K P)
  change (∫ x, spatialIntegrand G K P ((stableProductEquiv e).symm x) ∂ρ) =
    stableLinearJacobian e ^ k * ∫ z, spatialIntegrand G K P z ∂ρ at hchange
  calc
    (∫ x, spatialIntegrand G (linearTransportDensity e K)
        (fun i y => P i (e.symm y)) x ∂ρ) =
        ∫ x, (stableLinearJacobian e)⁻¹ ^ k *
          spatialIntegrand G K P ((stableProductEquiv e).symm x) ∂ρ := by
      apply integral_congr_ae
      filter_upwards with x
      exact spatialIntegrand_stableTransport hG e K P x
    _ = (stableLinearJacobian e)⁻¹ ^ k *
        ∫ x, spatialIntegrand G K P ((stableProductEquiv e).symm x) ∂ρ := by
      rw [MeasureTheory.integral_const_mul]
    _ = (stableLinearJacobian e)⁻¹ ^ k *
        (stableLinearJacobian e ^ k * ∫ z, spatialIntegrand G K P z ∂ρ) := by
      rw [hchange]
    _ = ((stableLinearJacobian e)⁻¹ * stableLinearJacobian e) ^ k *
        ∫ z, spatialIntegrand G K P z ∂ρ := by
      rw [mul_pow]
      ring
    _ = ∫ z, spatialIntegrand G K P z ∂ρ := by
      rw [inv_mul_cancel₀ (stableLinearJacobian_ne_zero e), one_pow, one_mul]

/-- An unscaled-indicator replacement transports with one residual spatial Jacobian. -/
lemma replacedIntegral_stableTransport {k : ℕ} {G : SimpleGraph (Fin (k + 1))}
    (hG : G.IsTree) (e : E ≃ₗ[ℝ] E) (K R : E → ℝ) (P : Fin k → E → ℝ)
    {q : Fin (k + 1) × Fin (k + 1)} (hq : q ∈ orderedEdges G) :
    let ρ : Measure (Fin k → E) := Measure.pi fun _ : Fin k => volume
    replacedIntegral G (linearTransportDensity e K) (fun y => R (e.symm y))
        (fun i y => P i (e.symm y)) ρ q =
      stableLinearJacobian e * replacedIntegral G K R P ρ q := by
  classical
  dsimp only [replacedIntegral]
  let ρ : Measure (Fin k → E) := Measure.pi fun _ : Fin k => volume
  let m := ((orderedEdges G).erase q).card
  have hm : m + 1 = k := by
    dsimp [m]
    rw [Finset.card_erase_of_mem hq, card_orderedEdges_of_isTree hG]
    have hpos : 0 < (orderedEdges G).card := Finset.card_pos.mpr ⟨q, hq⟩
    rw [card_orderedEdges_of_isTree hG] at hpos
    omega
  have hchange := integral_comp_stableProductEquiv_symm e (replacedIntegrand G K R P q)
  change (∫ x, replacedIntegrand G K R P q ((stableProductEquiv e).symm x) ∂ρ) =
    stableLinearJacobian e ^ k * ∫ z, replacedIntegrand G K R P q z ∂ρ at hchange
  calc
    (∫ x, replacedIntegrand G (linearTransportDensity e K) (fun y => R (e.symm y))
        (fun i y => P i (e.symm y)) q x ∂ρ) =
        ∫ x, (stableLinearJacobian e)⁻¹ ^ m *
          replacedIntegrand G K R P q ((stableProductEquiv e).symm x) ∂ρ := by
      apply integral_congr_ae
      filter_upwards with x
      exact replacedIntegrand_stableTransport e K R P q x
    _ = (stableLinearJacobian e)⁻¹ ^ m *
        ∫ x, replacedIntegrand G K R P q ((stableProductEquiv e).symm x) ∂ρ := by
      rw [MeasureTheory.integral_const_mul]
    _ = (stableLinearJacobian e)⁻¹ ^ m *
        (stableLinearJacobian e ^ k * ∫ z, replacedIntegrand G K R P q z ∂ρ) := by
      rw [hchange]
    _ = (stableLinearJacobian e)⁻¹ ^ m *
        (stableLinearJacobian e ^ (m + 1) *
          ∫ z, replacedIntegrand G K R P q z ∂ρ) := by rw [hm]
    _ = ((stableLinearJacobian e)⁻¹ * stableLinearJacobian e) ^ m *
        (stableLinearJacobian e * ∫ z, replacedIntegrand G K R P q z ∂ρ) := by
      rw [pow_succ, mul_pow]
      ring
    _ = stableLinearJacobian e * ∫ z, replacedIntegrand G K R P q z ∂ρ := by
      rw [inv_mul_cancel₀ (stableLinearJacobian_ne_zero e), one_pow, one_mul]

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

private lemma conv_const_mul_left (μ : Measure E) (c : ℝ) (f g : E → ℝ) (x : E) :
    conv μ (fun y => c * f y) g x = c * conv μ f g x := by
  unfold conv
  rw [← MeasureTheory.integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

private lemma conv_const_mul_right (μ : Measure E) (c : ℝ) (f g : E → ℝ) (x : E) :
    conv μ f (fun y => c * g y) x = c * conv μ f g x := by
  unfold conv
  rw [← MeasureTheory.integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

/-- The unscaled ellipsoid indicator gives precisely the pulled-back stable replacement. -/
lemma stableTransportedReplacement_apply (e : E ≃ₗ[ℝ] E) (K : E → ℝ) (x : E) :
    stableTransportedReplacement e K x =
      conv volume (conv volume K unitBallIndicator) K (e.symm x) := by
  let c : ℝ := |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹|
  let R : E → ℝ := fun y => conv volume (conv volume K unitBallIndicator) K y
  have hc : c ≠ 0 := by
    exact abs_ne_zero.mpr (inv_ne_zero e.isUnit_det'.ne_zero)
  have hb : linearTransportDensity e unitBallIndicator =
      fun y => c * stableTransportedBallIndicator e y := by
    rfl
  have hconv := linearTransportDensity_conv (volume : Measure E) e
    (conv volume K unitBallIndicator) K x
  have hinner : linearTransportDensity e (conv volume K unitBallIndicator) =
      conv volume (linearTransportDensity e K) (linearTransportDensity e unitBallIndicator) := by
    funext y
    exact linearTransportDensity_conv volume e K unitBallIndicator y
  have hmid : conv volume (linearTransportDensity e K)
        (fun y => c * stableTransportedBallIndicator e y) =
      fun y => c * conv volume (linearTransportDensity e K)
        (stableTransportedBallIndicator e) y := by
    funext y
    exact conv_const_mul_right volume c (linearTransportDensity e K)
      (stableTransportedBallIndicator e) y
  have hfactor :
      conv volume (linearTransportDensity e (conv volume K unitBallIndicator))
          (linearTransportDensity e K) x =
        c * stableTransportedReplacement e K x := by
    rw [hinner, hb, hmid, conv_const_mul_left]
    rfl
  apply mul_left_cancel₀ hc
  change c * stableTransportedReplacement e K x = linearTransportDensity e R x
  exact (hconv.trans hfactor).symm

/-- The volume of the transported ellipsoid, including the exact Jacobian. -/
lemma volume_stableTransportedUnitBall (e : E ≃ₗ[ℝ] E)
    (hball : (volume : Measure E) (Metric.closedBall (0 : E) 1) = 1) :
    volume (stableTransportedUnitBall e) = ENNReal.ofReal (stableLinearJacobian e) := by
  let B : Set E := Metric.closedBall (0 : E) 1
  let es : E →ₗ[ℝ] E := (e.symm : E →ₗ[ℝ] E)
  have hdet : LinearMap.det es ≠ 0 := e.symm.isUnit_det'.ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E) hdet
  have hpre : es ⁻¹' B = stableTransportedUnitBall e := by
    ext x
    constructor
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [es, B] using hy
  have hmes : Measurable (es : E → E) := by
    change Measurable (e.symm : E → E)
    exact e.symm.toContinuousLinearEquiv.continuous.measurable
  have h := congrArg (fun ν : Measure E => ν B) hmap
  rw [Measure.map_apply hmes measurableSet_closedBall, hpre, Measure.smul_apply, hball] at h
  simpa [es, stableLinearJacobian, LinearEquiv.det_coe_symm] using h

lemma stableTransportedBallIndicator_eq (e : E ≃ₗ[ℝ] E) (x : E) :
    stableTransportedBallIndicator e x =
      if stableTransportedNorm e x ≤ 1 then 1 else 0 := rfl

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Pushforward of a real density has exactly the inverse-determinant representative. -/
lemma withDensity_linearTransportDensity (e : E ≃ₗ[ℝ] E) (f : E → ℝ) :
    volume.withDensity (fun x => ENNReal.ofReal (linearTransportDensity e f x)) =
      Measure.map (e : E →ₗ[ℝ] E)
        (volume.withDensity (fun x => ENNReal.ofReal (f x))) := by
  let ec : E ≃L[ℝ] E := e.toContinuousLinearEquiv
  have hdet : LinearMap.det (e : E →ₗ[ℝ] E) ≠ 0 := e.isUnit_det'.ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E) hdet
  change _ = Measure.map (ec : E → E) _
  rw [I535.SourceSpace.map_withDensity_equiv]
  change _ = (Measure.map (e : E →ₗ[ℝ] E) volume).withDensity _
  rw [hmap, withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply congrArg (volume.withDensity ·)
  funext x
  rw [linearTransportDensity]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  rfl

/-- Additive Haar measure transforms with the inverse absolute determinant. -/
lemma map_volume_stableLinearEquiv (e : E ≃ₗ[ℝ] E) :
    Measure.map (e : E →ₗ[ℝ] E) (volume : Measure E) =
      ENNReal.ofReal ((stableLinearJacobian e)⁻¹) • volume := by
  simpa only [stableLinearJacobian, abs_inv] using
    Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E) e.isUnit_det'.ne_zero

/-- The transported canonical stopped density represents the pushforward stopped process law. -/
lemma withDensity_stableTransportedStoppedKernel (e : E ≃ₗ[ℝ] E)
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    volume.withDensity (fun x => ENNReal.ofReal (linearTransportDensity e
        (piLamStoppedFourierDensity (volume : Measure E) hα hα2 1) x)) =
      Measure.map (e : E →ₗ[ℝ] E)
        (piOneStoppedMeasure (volume : Measure E) hα hα2 : Measure E) := by
  rw [withDensity_linearTransportDensity, withDensity_piOneStoppedFourierDensity]

lemma volume_stableTransportedUnitBall_eq_one (e : E ≃ₗ[ℝ] E)
    (hball : (volume : Measure E) (Metric.closedBall (0 : E) 1) = 1)
    (hD : stableLinearJacobian e = 1) :
    volume (stableTransportedUnitBall e) = 1 := by
  rw [volume_stableTransportedUnitBall e hball, hD, ENNReal.ofReal_one]

/-- **Jacobian-exact stable tree transport.**  The replacement uses the unscaled
indicator of the transported ellipsoid.  A residual determinant therefore remains
on the left; it disappears exactly under unit-ball-volume normalization. -/
theorem stable_tree_recurrence_linearTransport
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : (volume : Measure E) (Metric.closedBall (0 : E) 1) = 1)
    {τ : Type*} (s : Finset τ) (v : τ → Fin k) (u : τ → E) (a : τ → ℕ)
    (p : ℕ) (hp : ∑ q ∈ s, a q = p) (e : E ≃ₗ[ℝ] E) :
    let K : ℝ → E → ℝ := fun l => piLamStoppedFourierDensity (volume : Measure E) hα hα2 l
    let KE : E → ℝ := linearTransportDensity e (K 1)
    let RE : E → ℝ := stableTransportedReplacement e (K 1)
    let PE : Fin k → E → ℝ := stableTransportedMonomial e s v u a
    let ρ : Measure (Fin k → E) := Measure.pi fun _ : Fin k => volume
    stableLinearJacobian e * (((p : ℝ) + α * (k : ℝ)) * spatialIntegral G KE PE ρ) =
      α * ∑ q ∈ orderedEdges G, replacedIntegral G KE RE PE ρ q := by
  classical
  dsimp only
  let K : ℝ → E → ℝ := fun l => piLamStoppedFourierDensity (volume : Measure E) hα hα2 l
  let R : E → ℝ := fun x => conv volume (conv volume (K 1) unitBallIndicator) (K 1) x
  let P : Fin k → E → ℝ := vertexMonomial s v u a
  let KE : E → ℝ := linearTransportDensity e (K 1)
  let RE : E → ℝ := stableTransportedReplacement e (K 1)
  let PE : Fin k → E → ℝ := stableTransportedMonomial e s v u a
  let ρ : Measure (Fin k → E) := Measure.pi fun _ : Fin k => volume
  have hP : PE = fun i y => P i (e.symm y) := by
    funext i x
    exact stableTransportedMonomial_apply e s v u a i x
  have hR : RE = fun y => R (e.symm y) := by
    funext x
    exact stableTransportedReplacement_apply e (K 1) x
  have hI : spatialIntegral G KE PE ρ = spatialIntegral G (K 1) P ρ := by
    dsimp only [KE]
    rw [hP]
    exact spatialIntegral_stableTransport hG e (K 1) P
  have hReplaced (q : Fin (k + 1) × Fin (k + 1)) (hq : q ∈ orderedEdges G) :
      replacedIntegral G KE RE PE ρ q =
        stableLinearJacobian e * replacedIntegral G (K 1) R P ρ q := by
    dsimp only [KE]
    rw [hP, hR]
    exact replacedIntegral_stableTransport hG e (K 1) R P hq
  have hcanon := stable_tree_recurrence hG hα hα2 hball s v u a p hp
  change ((p : ℝ) + α * (k : ℝ)) * spatialIntegral G (K 1) P ρ =
    α * ∑ q ∈ orderedEdges G, replacedIntegral G (K 1) R P ρ q at hcanon
  change stableLinearJacobian e * (((p : ℝ) + α * (k : ℝ)) * spatialIntegral G KE PE ρ) =
    α * ∑ q ∈ orderedEdges G, replacedIntegral G KE RE PE ρ q
  rw [hI]
  calc
    stableLinearJacobian e * (((p : ℝ) + α * (k : ℝ)) * spatialIntegral G (K 1) P ρ) =
        stableLinearJacobian e *
          (α * ∑ q ∈ orderedEdges G, replacedIntegral G (K 1) R P ρ q) := by rw [hcanon]
    _ = α * (stableLinearJacobian e *
        ∑ q ∈ orderedEdges G, replacedIntegral G (K 1) R P ρ q) := by ring
    _ = α * ∑ q ∈ orderedEdges G,
        stableLinearJacobian e * replacedIntegral G (K 1) R P ρ q := by
      rw [Finset.mul_sum]
    _ = α * ∑ q ∈ orderedEdges G, replacedIntegral G KE RE PE ρ q := by
      congr 1
      exact Finset.sum_congr rfl fun q hq => (hReplaced q hq).symm

/-- Unit-ball normalization removes every residual Jacobian from the recurrence. -/
theorem stable_tree_recurrence_linearTransport_normalized
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : (volume : Measure E) (Metric.closedBall (0 : E) 1) = 1)
    {τ : Type*} (s : Finset τ) (v : τ → Fin k) (u : τ → E) (a : τ → ℕ)
    (p : ℕ) (hp : ∑ q ∈ s, a q = p) (e : E ≃ₗ[ℝ] E)
    (hD : stableLinearJacobian e = 1) :
    let K : ℝ → E → ℝ := fun l => piLamStoppedFourierDensity (volume : Measure E) hα hα2 l
    let KE : E → ℝ := linearTransportDensity e (K 1)
    let RE : E → ℝ := stableTransportedReplacement e (K 1)
    let PE : Fin k → E → ℝ := stableTransportedMonomial e s v u a
    let ρ : Measure (Fin k → E) := Measure.pi fun _ : Fin k => volume
    ((p : ℝ) + α * (k : ℝ)) * spatialIntegral G KE PE ρ =
      α * ∑ q ∈ orderedEdges G, replacedIntegral G KE RE PE ρ q := by
  have h := stable_tree_recurrence_linearTransport hG hα hα2 hball s v u a p hp e
  dsimp only at h
  rw [hD, one_mul] at h
  exact h

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

/-- The production normalized flat norm is not the norm transported by any linear
equivalence from an inner-product space.  The two unit vectors `(2,0)` and
`(0,1/8)` already violate the parallelogram identity. -/
theorem flatNorm_no_linear_inner_product_model
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    ¬ ∃ e : (Fin 2 → ℝ) ≃ₗ[ℝ] F, ∀ x, ‖e x‖ = Flat.flatNorm x := by
  rintro ⟨e, he⟩
  let x : Fin 2 → ℝ := ![2, 0]
  let y : Fin 2 → ℝ := ![0, 1 / 8]
  have hp : ‖e x + e y‖ ^ 2 + ‖e x - e y‖ ^ 2 =
      2 * (‖e x‖ ^ 2 + ‖e y‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  rw [← map_add, ← map_sub] at hp
  simp only [he] at hp
  norm_num [x, y, Flat.flatNorm] at hp

end PercLib.CriticalLRP.LevyAnalysis
