/-
Source: T. Hutchcroft, Critical long-range percolation I, arXiv:2508.18807v1,
proof of Proposition I.5.2 (the bilinear forms `Sigma_r`).

This module constructs the directional second moments over the unit ball of the
source norm, proves their strict positivity, and identifies limits of the actual
cutoff directional moments normalized by the actual radial gyration numerator.
The exact-ODE corollaries are deliberately labelled as such: Lemma I.5.7 in the
paper is asymptotic, so these corollaries do not claim to prove Proposition I.5.2.
-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.Covariance
public import PercLib.CriticalLRP.Analysis.GyrationReduction
public import PercLib.CriticalLRP.Analysis.QuadraticBall
public import PercLib.CriticalLRP.LatticeGeometry.Cell.Normalization

/-!
# Canonical source-ball normalizations for directional covariances

For `alpha < 2` and `alpha = 2`, the normalized limit is
`(integral_B <y,u>^2 dy) / (integral_B ||y||_2^2 dy)`.  For `alpha > 2`,
the exact gyration ODE instead gives the ratio of the two corresponding
`r^(2*alpha)` limit coefficients.  All matrix convergence remains separate.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology Matrix MatrixOrder RealInnerProductSpace

namespace PercLib.CriticalLRP.Orchestration.M2.DirectionalCovariance

open PercLib.CriticalLRP.Analysis

/-- The closed unit ball of the norm defining the long-range model. -/
def sourceUnitBall {d : ℕ} (S : SourceNormData d) : Set (Fin d → ℝ) :=
  {y | S.ρ y ≤ 1}

/-- The source unit ball is closed. -/
theorem sourceUnitBall_isClosed {d : ℕ} (S : SourceNormData d) :
    IsClosed (sourceUnitBall S) :=
  isClosed_le S.ρ_continuous continuous_const

/-- Positive definiteness gives a positive lower norm bound. -/
theorem exists_pos_mul_norm_le {d : ℕ} (S : SourceNormData d) (hd : 0 < d) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : Fin d → ℝ, m * ‖x‖ ≤ S.ρ x := by
  apply LatticeGeometry.exists_pos_mul_norm_le_of_pos_def S.ρ_add_le
    S.ρ_continuous S.ρ_smul _ hd
  intro x hx
  by_contra hne
  have hpos := S.ρ_pos x hne
  rw [hx] at hpos
  exact lt_irrefl 0 hpos

/-- The source unit ball is bounded in the Euclidean metric. -/
theorem sourceUnitBall_isBounded {d : ℕ} (S : SourceNormData d) (hd : 0 < d) :
    Bornology.IsBounded (sourceUnitBall S) := by
  obtain ⟨m, hm, hmle⟩ := exists_pos_mul_norm_le S hd
  have hsub : sourceUnitBall S ⊆
      Metric.closedBall (0 : Fin d → ℝ) (max 0 (1 / m)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmx : m * ‖x‖ ≤ 1 := (hmle x).trans hx
    have hxm : ‖x‖ ≤ 1 / m := by
      rw [le_div_iff₀ hm]
      nlinarith
    exact hxm.trans (le_max_right _ _)
  exact Metric.isBounded_closedBall.subset hsub

/-- The source unit ball is compact in every positive dimension. -/
theorem sourceUnitBall_isCompact {d : ℕ} (S : SourceNormData d) (hd : 0 < d) :
    IsCompact (sourceUnitBall S) :=
  Metric.isCompact_of_isClosed_isBounded (sourceUnitBall_isClosed S)
    (sourceUnitBall_isBounded S hd)

/-- Continuous functions are integrable on the source unit ball. -/
theorem integrableOn_sourceUnitBall {d : ℕ} (S : SourceNormData d) (hd : 0 < d)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) : IntegrableOn f (sourceUnitBall S) :=
  hf.continuousOn.integrableOn_compact (sourceUnitBall_isCompact S hd)

/-- A nonnegative continuous integrand with a positive value strictly inside
the source unit ball has strictly positive integral. -/
theorem sourceUnitBall_integral_pos {d : ℕ} (S : SourceNormData d) (hd : 0 < d)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {x : Fin d → ℝ} (hx : S.ρ x < 1) (hfx : 0 < f x) :
    0 < ∫ y in sourceUnitBall S, f y := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall hf_nonneg) (integrableOn_sourceUnitBall S hd hf)).2
  have hopen_f : IsOpen {y : Fin d → ℝ | 0 < f y} :=
    isOpen_lt continuous_const hf
  have hopen_ball : IsOpen {y : Fin d → ℝ | S.ρ y < 1} :=
    isOpen_lt S.ρ_continuous continuous_const
  have hmeasure : 0 < volume ({y : Fin d → ℝ | 0 < f y} ∩
      {y : Fin d → ℝ | S.ρ y < 1}) :=
    (hopen_f.inter hopen_ball).measure_pos volume ⟨x, hfx, hx⟩
  apply lt_of_lt_of_le hmeasure (measure_mono _)
  intro y hy
  refine ⟨ne_of_gt hy.1, ?_⟩
  change S.ρ y ≤ 1
  exact hy.2.le

/-- The directional quadratic source-ball integral
`integral_B <y,u>^2 dy`, with `B = {rho <= 1}`. -/
noncomputable def sourceBallMoment {d : ℕ} (S : SourceNormData d)
    (u : Fin d → ℝ) : ℝ :=
  ∫ y in sourceUnitBall S, (dot y u) ^ 2

/-- The radial quadratic source-ball integral
`integral_B ||y||_2^2 dy`. -/
noncomputable def sourceBallRadialMoment {d : ℕ} (S : SourceNormData d) : ℝ :=
  ∫ y in sourceUnitBall S, dot y y

/-- The Euclidean coordinate quadratic form is strictly positive away from zero. -/
theorem dot_self_pos {d : ℕ} {u : Fin d → ℝ} (hu : u ≠ 0) : 0 < dot u u := by
  have hex : ∃ i, u i ≠ 0 := by
    by_contra h
    apply hu
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  apply lt_of_lt_of_le (mul_self_pos.mpr hi)
  exact Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)

/-- The source-ball directional moment is strictly positive in every nonzero
direction.  This supplies the paper's nonvanishing driving coefficient. -/
theorem sourceBallMoment_pos {d : ℕ} (S : SourceNormData d) (hd : 0 < d)
    {u : Fin d → ℝ} (hu : u ≠ 0) : 0 < sourceBallMoment S u := by
  let c : ℝ := (2 * S.ρ u)⁻¹
  have hρu : 0 < S.ρ u := S.ρ_pos u hu
  have hc : 0 < c := by dsimp [c]; positivity
  have hxρ : S.ρ (c • u) < 1 := by
    rw [S.ρ_smul, abs_of_pos hc]
    dsimp [c]
    rw [inv_mul_eq_div, div_lt_iff₀ (by positivity : 0 < 2 * S.ρ u)]
    nlinarith
  have hdot : dot (c • u) u = c * dot u u := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  apply sourceUnitBall_integral_pos S hd (f := fun y => (dot y u) ^ 2)
    (by unfold dot; fun_prop) (fun y => sq_nonneg _) hxρ
  rw [hdot]
  exact sq_pos_of_pos (mul_pos hc (dot_self_pos hu))

/-- The radial source-ball moment is strictly positive. -/
theorem sourceBallRadialMoment_pos {d : ℕ} (S : SourceNormData d) (hd : 0 < d) :
    0 < sourceBallRadialMoment S := by
  let i : Fin d := ⟨0, hd⟩
  let u : Fin d → ℝ := Pi.single i 1
  have hu : u ≠ 0 := by
    intro h
    have hval := congrFun h i
    simp [u] at hval
  let c : ℝ := (2 * S.ρ u)⁻¹
  have hρu : 0 < S.ρ u := S.ρ_pos u hu
  have hc : 0 < c := by dsimp [c]; positivity
  have hxρ : S.ρ (c • u) < 1 := by
    rw [S.ρ_smul, abs_of_pos hc]
    dsimp [c]
    rw [inv_mul_eq_div, div_lt_iff₀ (by positivity : 0 < 2 * S.ρ u)]
    nlinarith
  apply sourceUnitBall_integral_pos S hd (f := fun y => dot y y)
    (by unfold dot; fun_prop) (fun y => dot_self_nonneg y) hxρ
  have hne : c • u ≠ 0 := smul_ne_zero hc.ne' hu
  exact dot_self_pos hne

/-- The canonical long-range directional covariance normalization: the
source-ball directional moment divided by the source-ball radial moment. -/
noncomputable def sourceBallNormalizedMoment {d : ℕ} (S : SourceNormData d)
    (u : Fin d → ℝ) : ℝ :=
  sourceBallMoment S u / sourceBallRadialMoment S

/-- The canonical normalized source-ball moment is strictly positive in every
nonzero direction. -/
theorem sourceBallNormalizedMoment_pos {d : ℕ} (S : SourceNormData d) (hd : 0 < d)
    {u : Fin d → ℝ} (hu : u ≠ 0) : 0 < sourceBallNormalizedMoment S u :=
  div_pos (sourceBallMoment_pos S hd hu) (sourceBallRadialMoment_pos S hd)

/-- The unnormalized matrix of mixed coordinate moments over the source unit
ball. -/
noncomputable def sourceBallMatrix {d : ℕ} (S : SourceNormData d) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ∫ y in sourceUnitBall S, y i * y j

/-- The source-ball second-moment matrix, normalized to unit trace. -/
noncomputable def normalizedSourceBallMatrix {d : ℕ} (S : SourceNormData d) :
    Matrix (Fin d) (Fin d) ℝ :=
  (sourceBallRadialMoment S)⁻¹ • sourceBallMatrix S

/-- The source-ball mixed-moment matrix is symmetric. -/
theorem sourceBallMatrix_isSymm {d : ℕ} (S : SourceNormData d) :
    (sourceBallMatrix S).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  unfold sourceBallMatrix
  congr 1
  funext y
  ring

/-- The normalized source-ball matrix is symmetric. -/
theorem normalizedSourceBallMatrix_isSymm {d : ℕ} (S : SourceNormData d) :
    (normalizedSourceBallMatrix S).IsSymm :=
  (sourceBallMatrix_isSymm S).smul _

/-- The quadratic form of the raw source-ball matrix is the actual directional
source-ball integral. -/
theorem dotProduct_sourceBallMatrix_mulVec {d : ℕ} (S : SourceNormData d)
    (hd : 0 < d) (u : Fin d → ℝ) :
    u ⬝ᵥ (sourceBallMatrix S) *ᵥ u = sourceBallMoment S u := by
  have hint (i j : Fin d) (c : ℝ) : IntegrableOn
      (fun y : Fin d → ℝ => c * (y i * y j)) (sourceUnitBall S) := by
    apply integrableOn_sourceUnitBall S hd
    fun_prop
  calc
    u ⬝ᵥ (sourceBallMatrix S) *ᵥ u =
        ∑ i, ∑ j, u i * u j * ∫ y in sourceUnitBall S, y i * y j := by
      simp only [dotProduct, Matrix.mulVec, sourceBallMatrix]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ i, ∑ j, ∫ y in sourceUnitBall S, u i * u j * (y i * y j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [integral_const_mul]
    _ = ∑ i, ∫ y in sourceUnitBall S,
        ∑ j, u i * u j * (y i * y j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_finsetSum]
      intro j hj
      exact hint i j (u i * u j)
    _ = ∫ y in sourceUnitBall S,
        ∑ i, ∑ j, u i * u j * (y i * y j) := by
      rw [integral_finsetSum]
      intro i hi
      exact integrable_finsetSum _ (fun j _ => hint i j (u i * u j))
    _ = sourceBallMoment S u := by
      unfold sourceBallMoment
      congr 1
      funext y
      simp only [dot, pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

/-- The explicit normalized source-ball matrix has exactly the canonical
normalized directional quadratic form. -/
theorem dotProduct_normalizedSourceBallMatrix_mulVec {d : ℕ}
    (S : SourceNormData d) (hd : 0 < d) (u : Fin d → ℝ) :
    u ⬝ᵥ (normalizedSourceBallMatrix S) *ᵥ u = sourceBallNormalizedMoment S u := by
  rw [normalizedSourceBallMatrix]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_sourceBallMatrix_mulVec S hd]
  unfold sourceBallNormalizedMoment
  rw [div_eq_mul_inv, mul_comm]

/-- The trace of the raw source-ball matrix is exactly the radial source-ball
moment. -/
theorem sourceBallMatrix_trace {d : ℕ} (S : SourceNormData d) (hd : 0 < d) :
    (sourceBallMatrix S).trace = sourceBallRadialMoment S := by
  rw [sourceBallRadialMoment]
  change (∑ i, ∫ y in sourceUnitBall S, y i * y i) =
    ∫ y in sourceUnitBall S, dot y y
  calc
    (∑ i, ∫ y in sourceUnitBall S, y i * y i) =
        ∫ y in sourceUnitBall S, ∑ i, y i * y i := by
      rw [integral_finsetSum]
      intro i hi
      exact integrableOn_sourceUnitBall S hd (by fun_prop)
    _ = ∫ y in sourceUnitBall S, dot y y := by
      congr 1

/-- The normalized source-ball matrix has exactly unit trace. -/
theorem normalizedSourceBallMatrix_trace {d : ℕ} (S : SourceNormData d)
    (hd : 0 < d) : (normalizedSourceBallMatrix S).trace = 1 := by
  rw [normalizedSourceBallMatrix, Matrix.trace_smul, sourceBallMatrix_trace S hd]
  exact inv_mul_cancel₀ (sourceBallRadialMoment_pos S hd).ne'

/-- The normalized source-ball matrix is positive definite, independently of
any percolation asymptotic. -/
theorem normalizedSourceBallMatrix_posDef {d : ℕ} (S : SourceNormData d)
    (hd : 0 < d) : (normalizedSourceBallMatrix S).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (normalizedSourceBallMatrix_isSymm S))
  intro u hu
  simp only [star_trivial]
  rw [dotProduct_normalizedSourceBallMatrix_mulVec S hd]
  exact sourceBallNormalizedMoment_pos S hd hu

/-- Dividing two asymptotics with the same eventually nonzero weight gives
exactly the inverse-normalized moment ratio. -/
theorem tendsto_inv_mul_of_div_weight {F G W : ℝ → ℝ} {a b : ℝ}
    (hF : Tendsto (fun r => F r / W r) atTop (𝓝 a))
    (hG : Tendsto (fun r => G r / W r) atTop (𝓝 b)) (hb : b ≠ 0)
    (hW : ∀ᶠ r in atTop, W r ≠ 0) :
    Tendsto (fun r => (G r)⁻¹ * F r) atTop (𝓝 (a / b)) := by
  have hdiv := hF.div hG hb
  apply hdiv.congr'
  filter_upwards [hW] with r hr
  simp only [Pi.div_apply]
  field_simp

/-- A positive real asymptotic ratio forces the real numerator to be nonzero
eventually. -/
theorem eventually_toReal_ne_zero_of_tendsto_div_pos {G : ℝ → ℝ≥0∞}
    {W : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hlim : Tendsto (fun r => (G r).toReal / W r) atTop (𝓝 b)) :
    ∀ᶠ r in atTop, (G r).toReal ≠ 0 := by
  have hne : ∀ᶠ r in atTop, (G r).toReal / W r ≠ 0 :=
    hlim.eventually (eventually_ne_nhds hb.ne')
  filter_upwards [hne] with r hr
  intro hzero
  apply hr
  rw [hzero, zero_div]

/-- A positive real asymptotic ratio forces an extended-real numerator to be
finite eventually.  The contrapositive uses only `ENNReal.toReal_top`; no value
is assigned to an infinite moment in any subsequent identity. -/
theorem eventually_ne_top_of_tendsto_toReal_div_pos {G : ℝ → ℝ≥0∞}
    {W : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hlim : Tendsto (fun r => (G r).toReal / W r) atTop (𝓝 b)) :
    ∀ᶠ r in atTop, G r ≠ ⊤ := by
  have hne : ∀ᶠ r in atTop, (G r).toReal / W r ≠ 0 :=
    hlim.eventually (eventually_ne_nhds hb.ne')
  filter_upwards [hne] with r hr
  intro htop
  apply hr
  rw [htop, ENNReal.toReal_top, zero_div]

/-- Dividing two asymptotics with the same radial power gives exactly the
inverse-normalized moment ratio used by `normalizedCutoffCovariance`. -/
theorem tendsto_inv_mul_of_div_rpow {F G : ℝ → ℝ} {p a b : ℝ}
    (hF : Tendsto (fun r => F r / r ^ p) atTop (𝓝 a))
    (hG : Tendsto (fun r => G r / r ^ p) atTop (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun r => (G r)⁻¹ * F r) atTop (𝓝 (a / b)) := by
  apply tendsto_inv_mul_of_div_weight hF hG hb
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (Real.rpow_pos_of_pos hr p).ne'

/-- Source-asymptotic form for `alpha < 2`: common-power asymptotics of the
actual directional and radial moments give the canonical normalized limit.
Here `c` is the source coefficient `alpha^2 / beta_c`. -/
theorem tendsto_normalized_displacement_of_asymptotic_lt (M : SourceModelData)
    {c : ℝ} (hc : 0 < c) (hα : M.α < 2) (u : Fin M.d → ℝ)
    (hF : Tendsto (fun r => (displacementMoment M 1 r u).toReal /
      r ^ (2 + M.α)) atTop
      (𝓝 (c * sourceBallMoment M.S u / (2 - M.α))))
    (hG : Tendsto (fun r => (gyrationMoment M r).toReal /
      r ^ (2 + M.α)) atTop
      (𝓝 (c * sourceBallRadialMoment M.S / (2 - M.α)))) :
    Tendsto (fun r => (gyrationMoment M r).toReal⁻¹ *
      (displacementMoment M 1 r u).toReal) atTop
      (𝓝 (sourceBallNormalizedMoment M.S u)) := by
  have hrad : 0 < sourceBallRadialMoment M.S :=
    sourceBallRadialMoment_pos M.S (by have hd := M.hd; omega)
  have hb : c * sourceBallRadialMoment M.S / (2 - M.α) ≠ 0 := by
    positivity
  have hlim := tendsto_inv_mul_of_div_rpow hF hG hb
  have heq : (c * sourceBallMoment M.S u / (2 - M.α)) /
      (c * sourceBallRadialMoment M.S / (2 - M.α)) =
      sourceBallNormalizedMoment M.S u := by
    unfold sourceBallNormalizedMoment
    have hc0 : c ≠ 0 := hc.ne'
    have hr0 : sourceBallRadialMoment M.S ≠ 0 := hrad.ne'
    have hα0 : 2 - M.α ≠ 0 := by linarith
    field_simp
  rwa [heq] at hlim

/-- In the exactly driven `alpha < 2` regime, the actual directional moment
normalized by the actual radial gyration numerator tends to the canonical
source-ball normalization. -/
theorem tendsto_normalized_displacement_of_exact_lt (M : SourceModelData)
    {c : ℝ} (hc : 0 < c) (hα : M.α < 2) (u : Fin M.d → ℝ)
    (hF : ∀ r : ℝ, 0 < r → HasDerivAt
      (fun s => (displacementMoment M 1 s u).toReal)
      ((2 * M.α / r) * (displacementMoment M 1 r u).toReal +
        c * r ^ (M.α + 1) * sourceBallMoment M.S u) r)
    (hG : ∀ r : ℝ, 0 < r → HasDerivAt
      (fun s => (gyrationMoment M s).toReal)
      ((2 * M.α / r) * (gyrationMoment M r).toReal +
        c * r ^ (M.α + 1) * sourceBallRadialMoment M.S) r) :
    Tendsto (fun r => (gyrationMoment M r).toReal⁻¹ *
      (displacementMoment M 1 r u).toReal) atTop
      (𝓝 (sourceBallNormalizedMoment M.S u)) := by
  exact tendsto_normalized_displacement_of_asymptotic_lt M hc hα u
    (Gyration.tendsto_div_rpow_of_lt hα hF)
    (Gyration.tendsto_div_rpow_of_lt hα hG)

/-- Source-asymptotic form for `alpha = 2`: the common weight is literally
`r^4 * log r`, and the normalized limit is again the source-ball ratio. -/
theorem tendsto_normalized_displacement_of_asymptotic_two (M : SourceModelData)
    {c : ℝ} (hc : 0 < c) (u : Fin M.d → ℝ)
    (hF : Tendsto (fun r => (displacementMoment M 1 r u).toReal /
      (r ^ (4 : ℝ) * Real.log r)) atTop (𝓝 (c * sourceBallMoment M.S u)))
    (hG : Tendsto (fun r => (gyrationMoment M r).toReal /
      (r ^ (4 : ℝ) * Real.log r)) atTop
      (𝓝 (c * sourceBallRadialMoment M.S))) :
    Tendsto (fun r => (gyrationMoment M r).toReal⁻¹ *
      (displacementMoment M 1 r u).toReal) atTop
      (𝓝 (sourceBallNormalizedMoment M.S u)) := by
  have hrad : 0 < sourceBallRadialMoment M.S :=
    sourceBallRadialMoment_pos M.S (by have hd := M.hd; omega)
  have hb : c * sourceBallRadialMoment M.S ≠ 0 :=
    (mul_pos hc hrad).ne'
  have hlim := tendsto_inv_mul_of_div_weight hF hG hb (by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    have hr0 : 0 < r := by linarith
    exact mul_ne_zero (Real.rpow_pos_of_pos hr0 4).ne'
      (ne_of_gt (Real.log_pos hr)))
  have heq : (c * sourceBallMoment M.S u) /
      (c * sourceBallRadialMoment M.S) = sourceBallNormalizedMoment M.S u := by
    unfold sourceBallNormalizedMoment
    exact mul_div_mul_left _ _ hc.ne'
  rwa [heq] at hlim

/-- In the exactly driven critical regime `alpha = 2`, the normalized
directional moment has the same explicit source-ball limit. -/
theorem tendsto_normalized_displacement_of_exact_two (M : SourceModelData)
    {c : ℝ} (hc : 0 < c) (u : Fin M.d → ℝ)
    (hF : ∀ r : ℝ, 0 < r → HasDerivAt
      (fun s => (displacementMoment M 1 s u).toReal)
      ((4 / r) * (displacementMoment M 1 r u).toReal +
        c * r ^ ((2 : ℝ) + 1) * sourceBallMoment M.S u) r)
    (hG : ∀ r : ℝ, 0 < r → HasDerivAt
      (fun s => (gyrationMoment M s).toReal)
      ((4 / r) * (gyrationMoment M r).toReal +
        c * r ^ ((2 : ℝ) + 1) * sourceBallRadialMoment M.S) r) :
    Tendsto (fun r => (gyrationMoment M r).toReal⁻¹ *
      (displacementMoment M 1 r u).toReal) atTop
      (𝓝 (sourceBallNormalizedMoment M.S u)) := by
  exact tendsto_normalized_displacement_of_asymptotic_two M hc u
    (Gyration.tendsto_div_rpow_log hF) (Gyration.tendsto_div_rpow_log hG)

/-- Transfer a directional-moment limit to the quadratic form of the accepted
concrete cutoff covariance matrix, using only eventual radial finiteness. -/
theorem tendsto_dotProduct_normalizedCutoffCovariance_of_moment
    (M : SourceModelData) {Q : (Fin M.d → ℝ) → ℝ} (u : Fin M.d → ℝ)
    (hfin : ∀ᶠ s in atTop, gyrationMoment M s ≠ ⊤)
    (hmoment : Tendsto (fun r => (gyrationMoment M r).toReal⁻¹ *
      (displacementMoment M 1 r u).toReal) atTop (𝓝 (Q u))) :
    Tendsto (fun r => u ⬝ᵥ (normalizedCutoffCovariance M r) *ᵥ u) atTop
      (𝓝 (Q u)) := by
  apply hmoment.congr'
  exact hfin.mono fun s hs =>
    (dotProduct_normalizedCutoffCovariance_mulVec M s hs u).symm

/-- The matrix canonically obtained from a quadratic form by polarization. -/
noncomputable def polarizedMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (Q : (n → ℝ) → ℝ) : Matrix n n ℝ :=
  fun i j => (Q (Pi.single i 1 + Pi.single j 1) -
    Q (Pi.single i 1 - Pi.single j 1)) / 4

/-- A real symmetric matrix entry is recovered from its quadratic form by
polarization on coordinate basis vectors. -/
theorem apply_eq_quadratic_polarization {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.IsSymm) (i j : n) :
    A i j = (((Pi.single i 1 + Pi.single j 1) ⬝ᵥ
      A *ᵥ (Pi.single i 1 + Pi.single j 1)) -
      ((Pi.single i 1 - Pi.single j 1) ⬝ᵥ
        A *ᵥ (Pi.single i 1 - Pi.single j 1))) / 4 := by
  have hij : (Pi.single i (1 : ℝ)) ⬝ᵥ A *ᵥ (Pi.single j 1) = A i j := by
    simp
  have hji : (Pi.single j (1 : ℝ)) ⬝ᵥ A *ᵥ (Pi.single i 1) = A i j := by
    rw [hA.dotProduct_mulVec_comm]
    exact hij
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, hij, hji]
  ring

/-- Pointwise convergence of every quadratic form determines convergence of a
family of real symmetric matrices, with no operator-norm estimate required. -/
theorem tendsto_matrix_of_tendsto_quadratic {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℝ) (S : Matrix n n ℝ) (Q : (n → ℝ) → ℝ)
    (hA : ∀ r, (A r).IsSymm) (hS : S.IsSymm)
    (hQ : ∀ u, Tendsto (fun r => u ⬝ᵥ (A r) *ᵥ u) atTop (𝓝 (Q u)))
    (hSQ : ∀ u, u ⬝ᵥ S *ᵥ u = Q u) : Tendsto A atTop (𝓝 S) := by
  classical
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  let up : n → ℝ := Pi.single i 1 + Pi.single j 1
  let um : n → ℝ := Pi.single i 1 - Pi.single j 1
  have hlim := ((hQ up).sub (hQ um)).div_const 4
  have htarget : (Q up - Q um) / 4 = S i j := by
    rw [← hSQ up, ← hSQ um]
    exact (apply_eq_quadratic_polarization S hS i j).symm
  rw [htarget] at hlim
  apply hlim.congr'
  apply Eventually.of_forall
  intro r
  exact (apply_eq_quadratic_polarization (A r) (hA r) i j).symm

/-- Entrywise matrix convergence constructed directly by polarization, with the
limit written canonically in terms of the directional limits. -/
theorem tendsto_polarizedMatrix_of_tendsto_quadratic {n : Type*} [Fintype n]
    [DecidableEq n] (A : ℝ → Matrix n n ℝ) (Q : (n → ℝ) → ℝ)
    (hA : ∀ r, (A r).IsSymm)
    (hQ : ∀ u, Tendsto (fun r => u ⬝ᵥ (A r) *ᵥ u) atTop (𝓝 (Q u))) :
    Tendsto A atTop (𝓝 (polarizedMatrix Q)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  let up : n → ℝ := Pi.single i 1 + Pi.single j 1
  let um : n → ℝ := Pi.single i 1 - Pi.single j 1
  have hlim := ((hQ up).sub (hQ um)).div_const 4
  apply hlim.congr'
  apply Eventually.of_forall
  intro r
  exact (apply_eq_quadratic_polarization (A r) (hA r) i j).symm

/-- The concrete normalized cutoff covariance is symmetric at every radius,
without any finiteness assumption. -/
theorem normalizedCutoffCovariance_isSymm (M : SourceModelData) (r : ℝ) :
    (normalizedCutoffCovariance M r).IsSymm := by
  rw [normalizedCutoffCovariance]
  exact (Matrix.isHermitian_iff_isSymm.mp
    (cutoffSecondMomentMatrix_isHermitian M r)).smul _

/-- Full matrix convergence directly from the source-shaped `alpha < 2`
unnormalized spatial asymptotics. -/
theorem tendsto_normalizedCutoffCovariance_of_asymptotic_lt (M : SourceModelData)
    {c : ℝ} (hc : 0 < c) (hα : M.α < 2)
    (hF : ∀ u : Fin M.d → ℝ, Tendsto
      (fun r => (displacementMoment M 1 r u).toReal / r ^ (2 + M.α)) atTop
      (𝓝 (c * sourceBallMoment M.S u / (2 - M.α))))
    (hG : Tendsto (fun r => (gyrationMoment M r).toReal /
      r ^ (2 + M.α)) atTop
      (𝓝 (c * sourceBallRadialMoment M.S / (2 - M.α)))) :
    Tendsto (normalizedCutoffCovariance M) atTop
      (𝓝 (normalizedSourceBallMatrix M.S)) := by
  have hrad : 0 < sourceBallRadialMoment M.S :=
    sourceBallRadialMoment_pos M.S (by have hd := M.hd; omega)
  have hfin : ∀ᶠ s in atTop, gyrationMoment M s ≠ ⊤ :=
    eventually_ne_top_of_tendsto_toReal_div_pos
      (div_pos (mul_pos hc hrad) (by linarith)) hG
  refine tendsto_matrix_of_tendsto_quadratic (normalizedCutoffCovariance M)
    (normalizedSourceBallMatrix M.S) (sourceBallNormalizedMoment M.S)
    (normalizedCutoffCovariance_isSymm M)
    (normalizedSourceBallMatrix_isSymm M.S) ?_ ?_
  · intro u
    exact tendsto_dotProduct_normalizedCutoffCovariance_of_moment M u hfin
      (tendsto_normalized_displacement_of_asymptotic_lt M hc hα u (hF u) hG)
  · intro u
    exact dotProduct_normalizedSourceBallMatrix_mulVec M.S
      (by have hd := M.hd; omega) u

/-- Full matrix convergence in the exactly driven `alpha < 2` regime.  The
explicit limit is the unit-trace, positive-definite source-ball matrix. -/
theorem tendsto_normalizedCutoffCovariance_exact_lt (M : SourceModelData)
    {c : ℝ} (hc : 0 < c) (hα : M.α < 2)
    (hF : ∀ (u : Fin M.d → ℝ) (r : ℝ), 0 < r → HasDerivAt
      (fun s => (displacementMoment M 1 s u).toReal)
      ((2 * M.α / r) * (displacementMoment M 1 r u).toReal +
        c * r ^ (M.α + 1) * sourceBallMoment M.S u) r)
    (hG : ∀ r : ℝ, 0 < r → HasDerivAt
      (fun s => (gyrationMoment M s).toReal)
      ((2 * M.α / r) * (gyrationMoment M r).toReal +
        c * r ^ (M.α + 1) * sourceBallRadialMoment M.S) r) :
    Tendsto (normalizedCutoffCovariance M) atTop
      (𝓝 (normalizedSourceBallMatrix M.S)) := by
  exact tendsto_normalizedCutoffCovariance_of_asymptotic_lt M hc hα
    (fun u => Gyration.tendsto_div_rpow_of_lt hα (hF u))
    (Gyration.tendsto_div_rpow_of_lt hα hG)

/-- Full matrix convergence directly from the source-shaped `alpha = 2`
unnormalized asymptotics, including the exact logarithmic weight. -/
theorem tendsto_normalizedCutoffCovariance_of_asymptotic_two (M : SourceModelData)
    {c : ℝ} (hc : 0 < c)
    (hF : ∀ u : Fin M.d → ℝ, Tendsto
      (fun r => (displacementMoment M 1 r u).toReal /
        (r ^ (4 : ℝ) * Real.log r)) atTop (𝓝 (c * sourceBallMoment M.S u)))
    (hG : Tendsto (fun r => (gyrationMoment M r).toReal /
      (r ^ (4 : ℝ) * Real.log r)) atTop
      (𝓝 (c * sourceBallRadialMoment M.S))) :
    Tendsto (normalizedCutoffCovariance M) atTop
      (𝓝 (normalizedSourceBallMatrix M.S)) := by
  have hrad : 0 < sourceBallRadialMoment M.S :=
    sourceBallRadialMoment_pos M.S (by have hd := M.hd; omega)
  have hfin : ∀ᶠ s in atTop, gyrationMoment M s ≠ ⊤ :=
    eventually_ne_top_of_tendsto_toReal_div_pos (mul_pos hc hrad) hG
  refine tendsto_matrix_of_tendsto_quadratic (normalizedCutoffCovariance M)
    (normalizedSourceBallMatrix M.S) (sourceBallNormalizedMoment M.S)
    (normalizedCutoffCovariance_isSymm M)
    (normalizedSourceBallMatrix_isSymm M.S) ?_ ?_
  · intro u
    exact tendsto_dotProduct_normalizedCutoffCovariance_of_moment M u hfin
      (tendsto_normalized_displacement_of_asymptotic_two M hc u (hF u) hG)
  · intro u
    exact dotProduct_normalizedSourceBallMatrix_mulVec M.S
      (by have hd := M.hd; omega) u

/-- Full matrix convergence in the exactly driven critical regime `alpha = 2`,
with logarithmic radial weight handled by the common-weight ratio lemma. -/
theorem tendsto_normalizedCutoffCovariance_exact_two (M : SourceModelData)
    {c : ℝ} (hc : 0 < c)
    (hF : ∀ (u : Fin M.d → ℝ) (r : ℝ), 0 < r → HasDerivAt
      (fun s => (displacementMoment M 1 s u).toReal)
      ((4 / r) * (displacementMoment M 1 r u).toReal +
        c * r ^ ((2 : ℝ) + 1) * sourceBallMoment M.S u) r)
    (hG : ∀ r : ℝ, 0 < r → HasDerivAt
      (fun s => (gyrationMoment M s).toReal)
      ((4 / r) * (gyrationMoment M r).toReal +
        c * r ^ ((2 : ℝ) + 1) * sourceBallRadialMoment M.S) r) :
    Tendsto (normalizedCutoffCovariance M) atTop
      (𝓝 (normalizedSourceBallMatrix M.S)) := by
  exact tendsto_normalizedCutoffCovariance_of_asymptotic_two M hc
    (fun u => Gyration.tendsto_div_rpow_log (hF u))
    (Gyration.tendsto_div_rpow_log hG)

/-- The leading coefficient supplied by the exact gyration ODE when
`alpha > 2`: `lim F(r) / r^(2*alpha)`. -/
noncomputable def exactGyrationCoefficient (F : ℝ → ℝ) (c Q α : ℝ) : ℝ :=
  F 1 + c * Q / (α - 2)

/-- The normalized directional limit in the exact `alpha > 2` regime. -/
noncomputable def exactGyrationNormalizedMoment (F G : ℝ → ℝ)
    (c Q R α : ℝ) : ℝ :=
  exactGyrationCoefficient F c Q α / exactGyrationCoefficient G c R α

/-- The canonical covariance matrix in the exact `alpha > 2` regime, obtained by
polarizing the actual normalized directional moments. -/
noncomputable def exactGyrationCovariance (M : SourceModelData) (c : ℝ) :
    Matrix (Fin M.d) (Fin M.d) ℝ :=
  polarizedMatrix fun u => exactGyrationNormalizedMoment
    (fun r => (displacementMoment M 1 r u).toReal)
    (fun r => (gyrationMoment M r).toReal) c
    (sourceBallMoment M.S u) (sourceBallRadialMoment M.S) M.α

/-- In the exactly driven `alpha > 2` regime, normalization by the radial
gyration numerator gives the ratio of the two explicit ODE coefficients. -/
theorem tendsto_normalized_displacement_of_exact_gt (M : SourceModelData)
    {c : ℝ} (hc : 0 < c) (hα : 2 < M.α) (u : Fin M.d → ℝ)
    (hF : ∀ r : ℝ, 0 < r → HasDerivAt
      (fun s => (displacementMoment M 1 s u).toReal)
      ((2 * M.α / r) * (displacementMoment M 1 r u).toReal +
        c * r ^ (M.α + 1) * sourceBallMoment M.S u) r)
    (hG : ∀ r : ℝ, 0 < r → HasDerivAt
      (fun s => (gyrationMoment M s).toReal)
      ((2 * M.α / r) * (gyrationMoment M r).toReal +
        c * r ^ (M.α + 1) * sourceBallRadialMoment M.S) r) :
    Tendsto (fun r => (gyrationMoment M r).toReal⁻¹ *
      (displacementMoment M 1 r u).toReal) atTop
      (𝓝 (exactGyrationNormalizedMoment
        (fun r => (displacementMoment M 1 r u).toReal)
        (fun r => (gyrationMoment M r).toReal) c
        (sourceBallMoment M.S u) (sourceBallRadialMoment M.S) M.α)) := by
  have hrad : 0 < sourceBallRadialMoment M.S :=
    sourceBallRadialMoment_pos M.S (by have hd := M.hd; omega)
  have hGnonneg : ∀ r : ℝ, 0 < r → 0 ≤ (gyrationMoment M r).toReal :=
    fun r hr => ENNReal.toReal_nonneg
  have hb : 0 < exactGyrationCoefficient
      (fun r => (gyrationMoment M r).toReal) c (sourceBallRadialMoment M.S) M.α := by
    unfold exactGyrationCoefficient
    exact Gyration.pos_limit_of_gt hα (mul_pos hc hrad) hG hGnonneg
  exact tendsto_inv_mul_of_div_rpow
    (Gyration.tendsto_div_rpow_of_gt hα hF)
    (Gyration.tendsto_div_rpow_of_gt hα hG) hb.ne'

/-- The `alpha > 2` normalized limit is strictly positive in every nonzero
direction; no positive limiting matrix is assumed. -/
theorem exactGyrationNormalizedMoment_pos (M : SourceModelData)
    {c : ℝ} (hc : 0 < c) (hα : 2 < M.α) {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hF : ∀ r : ℝ, 0 < r → HasDerivAt
      (fun s => (displacementMoment M 1 s u).toReal)
      ((2 * M.α / r) * (displacementMoment M 1 r u).toReal +
        c * r ^ (M.α + 1) * sourceBallMoment M.S u) r)
    (hG : ∀ r : ℝ, 0 < r → HasDerivAt
      (fun s => (gyrationMoment M s).toReal)
      ((2 * M.α / r) * (gyrationMoment M r).toReal +
        c * r ^ (M.α + 1) * sourceBallRadialMoment M.S) r) :
    0 < exactGyrationNormalizedMoment
      (fun r => (displacementMoment M 1 r u).toReal)
      (fun r => (gyrationMoment M r).toReal) c
      (sourceBallMoment M.S u) (sourceBallRadialMoment M.S) M.α := by
  have hdir : 0 < sourceBallMoment M.S u :=
    sourceBallMoment_pos M.S (by have hd := M.hd; omega) hu
  have hrad : 0 < sourceBallRadialMoment M.S :=
    sourceBallRadialMoment_pos M.S (by have hd := M.hd; omega)
  have hFnonneg : ∀ r : ℝ, 0 < r → 0 ≤ (displacementMoment M 1 r u).toReal :=
    fun r hr => ENNReal.toReal_nonneg
  have hGnonneg : ∀ r : ℝ, 0 < r → 0 ≤ (gyrationMoment M r).toReal :=
    fun r hr => ENNReal.toReal_nonneg
  apply div_pos
  · exact Gyration.pos_limit_of_gt hα (mul_pos hc hdir) hF hFnonneg
  · exact Gyration.pos_limit_of_gt hα (mul_pos hc hrad) hG hGnonneg

/-- Full canonical matrix convergence in the exactly driven `alpha > 2` regime.
The matrix entries are defined by polarization of the actual directional limit;
no arbitrary covariance matrix or finite-moment hypothesis is supplied. -/
theorem tendsto_normalizedCutoffCovariance_exact_gt (M : SourceModelData)
    {c : ℝ} (hc : 0 < c) (hα : 2 < M.α)
    (hF : ∀ (u : Fin M.d → ℝ) (r : ℝ), 0 < r → HasDerivAt
      (fun s => (displacementMoment M 1 s u).toReal)
      ((2 * M.α / r) * (displacementMoment M 1 r u).toReal +
        c * r ^ (M.α + 1) * sourceBallMoment M.S u) r)
    (hG : ∀ r : ℝ, 0 < r → HasDerivAt
      (fun s => (gyrationMoment M s).toReal)
      ((2 * M.α / r) * (gyrationMoment M r).toReal +
        c * r ^ (M.α + 1) * sourceBallRadialMoment M.S) r) :
    Tendsto (normalizedCutoffCovariance M) atTop
      (𝓝 (exactGyrationCovariance M c)) := by
  let Q : (Fin M.d → ℝ) → ℝ := fun u => exactGyrationNormalizedMoment
    (fun r => (displacementMoment M 1 r u).toReal)
    (fun r => (gyrationMoment M r).toReal) c
    (sourceBallMoment M.S u) (sourceBallRadialMoment M.S) M.α
  have hrad : 0 < sourceBallRadialMoment M.S :=
    sourceBallRadialMoment_pos M.S (by have hd := M.hd; omega)
  have hGnonneg : ∀ r : ℝ, 0 < r → 0 ≤ (gyrationMoment M r).toReal :=
    fun r hr => ENNReal.toReal_nonneg
  have hb : 0 < exactGyrationCoefficient
      (fun r => (gyrationMoment M r).toReal) c (sourceBallRadialMoment M.S) M.α :=
    Gyration.pos_limit_of_gt hα (mul_pos hc hrad) hG hGnonneg
  have hfin : ∀ᶠ s in atTop, gyrationMoment M s ≠ ⊤ :=
    eventually_ne_top_of_tendsto_toReal_div_pos hb
      (Gyration.tendsto_div_rpow_of_gt hα hG)
  have hQ : ∀ u, Tendsto (fun r => u ⬝ᵥ (normalizedCutoffCovariance M r) *ᵥ u)
      atTop (𝓝 (Q u)) := by
    intro u
    exact tendsto_dotProduct_normalizedCutoffCovariance_of_moment M u hfin
      (tendsto_normalized_displacement_of_exact_gt M hc hα u (hF u) hG)
  exact tendsto_polarizedMatrix_of_tendsto_quadratic (normalizedCutoffCovariance M) Q
    (normalizedCutoffCovariance_isSymm M) hQ

/-- The canonical exact `alpha > 2` covariance matrix is positive definite. -/
theorem exactGyrationCovariance_posDef (M : SourceModelData)
    {c : ℝ} (hc : 0 < c) (hα : 2 < M.α)
    (hF : ∀ (u : Fin M.d → ℝ) (r : ℝ), 0 < r → HasDerivAt
      (fun s => (displacementMoment M 1 s u).toReal)
      ((2 * M.α / r) * (displacementMoment M 1 r u).toReal +
        c * r ^ (M.α + 1) * sourceBallMoment M.S u) r)
    (hG : ∀ r : ℝ, 0 < r → HasDerivAt
      (fun s => (gyrationMoment M s).toReal)
      ((2 * M.α / r) * (gyrationMoment M r).toReal +
        c * r ^ (M.α + 1) * sourceBallRadialMoment M.S) r) :
    (exactGyrationCovariance M c).PosDef := by
  have hrad : 0 < sourceBallRadialMoment M.S :=
    sourceBallRadialMoment_pos M.S (by have hd := M.hd; omega)
  have hGnonneg : ∀ r : ℝ, 0 < r → 0 ≤ (gyrationMoment M r).toReal :=
    fun r hr => ENNReal.toReal_nonneg
  have hb : 0 < exactGyrationCoefficient
      (fun r => (gyrationMoment M r).toReal) c (sourceBallRadialMoment M.S) M.α :=
    Gyration.pos_limit_of_gt hα (mul_pos hc hrad) hG hGnonneg
  have hfin : ∀ᶠ s in atTop, gyrationMoment M s ≠ ⊤ :=
    eventually_ne_top_of_tendsto_toReal_div_pos hb
      (Gyration.tendsto_div_rpow_of_gt hα hG)
  let Q : (Fin M.d → ℝ) → ℝ := fun u => exactGyrationNormalizedMoment
    (fun r => (displacementMoment M 1 r u).toReal)
    (fun r => (gyrationMoment M r).toReal) c
    (sourceBallMoment M.S u) (sourceBallRadialMoment M.S) M.α
  refine posDef_of_tendsto_normalizedCutoffCovariance M
    (tendsto_normalizedCutoffCovariance_exact_gt M hc hα hF hG) hfin (Q := Q) ?_ ?_
  · intro u
    exact tendsto_normalized_displacement_of_exact_gt M hc hα u (hF u) hG
  · intro u hu
    exact exactGyrationNormalizedMoment_pos M hc hα hu (hF u) hG

/-- The canonical exact `alpha > 2` covariance matrix has exactly unit trace. -/
theorem exactGyrationCovariance_trace (M : SourceModelData)
    {c : ℝ} (hc : 0 < c) (hα : 2 < M.α)
    (hF : ∀ (u : Fin M.d → ℝ) (r : ℝ), 0 < r → HasDerivAt
      (fun s => (displacementMoment M 1 s u).toReal)
      ((2 * M.α / r) * (displacementMoment M 1 r u).toReal +
        c * r ^ (M.α + 1) * sourceBallMoment M.S u) r)
    (hG : ∀ r : ℝ, 0 < r → HasDerivAt
      (fun s => (gyrationMoment M s).toReal)
      ((2 * M.α / r) * (gyrationMoment M r).toReal +
        c * r ^ (M.α + 1) * sourceBallRadialMoment M.S) r) :
    (exactGyrationCovariance M c).trace = 1 := by
  have hrad : 0 < sourceBallRadialMoment M.S :=
    sourceBallRadialMoment_pos M.S (by have hd := M.hd; omega)
  have hGnonneg : ∀ r : ℝ, 0 < r → 0 ≤ (gyrationMoment M r).toReal :=
    fun r hr => ENNReal.toReal_nonneg
  have hb : 0 < exactGyrationCoefficient
      (fun r => (gyrationMoment M r).toReal) c (sourceBallRadialMoment M.S) M.α :=
    Gyration.pos_limit_of_gt hα (mul_pos hc hrad) hG hGnonneg
  have hGasym := Gyration.tendsto_div_rpow_of_gt hα hG
  have hfin : ∀ᶠ s in atTop, gyrationMoment M s ≠ ⊤ :=
    eventually_ne_top_of_tendsto_toReal_div_pos hb hGasym
  have hpos : ∀ᶠ s in atTop, (gyrationMoment M s).toReal ≠ 0 :=
    eventually_toReal_ne_zero_of_tendsto_div_pos hb hGasym
  exact trace_eq_one_of_tendsto_normalizedCutoffCovariance M
    (tendsto_normalizedCutoffCovariance_exact_gt M hc hα hF hG) hfin hpos

/-- The accepted covariance positive-definiteness adapter, with its formerly
abstract positive directional limits now constructed explicitly for `alpha < 2`
from the exact gyration ODE. -/
theorem posDef_of_tendsto_normalizedCutoffCovariance_exact_lt
    (M : SourceModelData) {S : Matrix (Fin M.d) (Fin M.d) ℝ} {c : ℝ}
    (hc : 0 < c) (hα : M.α < 2)
    (hlim : Tendsto (normalizedCutoffCovariance M) atTop (𝓝 S))
    (hfin : ∀ᶠ s in atTop, gyrationMoment M s ≠ ⊤)
    (hF : ∀ (u : Fin M.d → ℝ) (r : ℝ), 0 < r → HasDerivAt
      (fun s => (displacementMoment M 1 s u).toReal)
      ((2 * M.α / r) * (displacementMoment M 1 r u).toReal +
        c * r ^ (M.α + 1) * sourceBallMoment M.S u) r)
    (hG : ∀ r : ℝ, 0 < r → HasDerivAt
      (fun s => (gyrationMoment M s).toReal)
      ((2 * M.α / r) * (gyrationMoment M r).toReal +
        c * r ^ (M.α + 1) * sourceBallRadialMoment M.S) r) : S.PosDef := by
  refine posDef_of_tendsto_normalizedCutoffCovariance M hlim hfin
    (Q := sourceBallNormalizedMoment M.S) ?_ ?_
  · intro u
    exact tendsto_normalized_displacement_of_exact_lt M hc hα u (hF u) hG
  · intro u hu
    exact sourceBallNormalizedMoment_pos M.S (by have hd := M.hd; omega) hu

/-- The corresponding explicit directional-input package in the exactly driven
critical regime `alpha = 2`. -/
theorem posDef_of_tendsto_normalizedCutoffCovariance_exact_two
    (M : SourceModelData) {S : Matrix (Fin M.d) (Fin M.d) ℝ} {c : ℝ}
    (hc : 0 < c)
    (hlim : Tendsto (normalizedCutoffCovariance M) atTop (𝓝 S))
    (hfin : ∀ᶠ s in atTop, gyrationMoment M s ≠ ⊤)
    (hF : ∀ (u : Fin M.d → ℝ) (r : ℝ), 0 < r → HasDerivAt
      (fun s => (displacementMoment M 1 s u).toReal)
      ((4 / r) * (displacementMoment M 1 r u).toReal +
        c * r ^ ((2 : ℝ) + 1) * sourceBallMoment M.S u) r)
    (hG : ∀ r : ℝ, 0 < r → HasDerivAt
      (fun s => (gyrationMoment M s).toReal)
      ((4 / r) * (gyrationMoment M r).toReal +
        c * r ^ ((2 : ℝ) + 1) * sourceBallRadialMoment M.S) r) : S.PosDef := by
  refine posDef_of_tendsto_normalizedCutoffCovariance M hlim hfin
    (Q := sourceBallNormalizedMoment M.S) ?_ ?_
  · intro u
    exact tendsto_normalized_displacement_of_exact_two M hc u (hF u) hG
  · intro u hu
    exact sourceBallNormalizedMoment_pos M.S (by have hd := M.hd; omega) hu

/-- The explicit directional-input package in the exactly driven
short-range regime `alpha > 2`. -/
theorem posDef_of_tendsto_normalizedCutoffCovariance_exact_gt
    (M : SourceModelData) {S : Matrix (Fin M.d) (Fin M.d) ℝ} {c : ℝ}
    (hc : 0 < c) (hα : 2 < M.α)
    (hlim : Tendsto (normalizedCutoffCovariance M) atTop (𝓝 S))
    (hfin : ∀ᶠ s in atTop, gyrationMoment M s ≠ ⊤)
    (hF : ∀ (u : Fin M.d → ℝ) (r : ℝ), 0 < r → HasDerivAt
      (fun s => (displacementMoment M 1 s u).toReal)
      ((2 * M.α / r) * (displacementMoment M 1 r u).toReal +
        c * r ^ (M.α + 1) * sourceBallMoment M.S u) r)
    (hG : ∀ r : ℝ, 0 < r → HasDerivAt
      (fun s => (gyrationMoment M s).toReal)
      ((2 * M.α / r) * (gyrationMoment M r).toReal +
        c * r ^ (M.α + 1) * sourceBallRadialMoment M.S) r) : S.PosDef := by
  let Q : (Fin M.d → ℝ) → ℝ := fun u => exactGyrationNormalizedMoment
    (fun r => (displacementMoment M 1 r u).toReal)
    (fun r => (gyrationMoment M r).toReal) c
    (sourceBallMoment M.S u) (sourceBallRadialMoment M.S) M.α
  refine posDef_of_tendsto_normalizedCutoffCovariance M hlim hfin (Q := Q) ?_ ?_
  · intro u
    exact tendsto_normalized_displacement_of_exact_gt M hc hα u (hF u) hG
  · intro u hu
    exact exactGyrationNormalizedMoment_pos M hc hα hu (hF u) hG

end PercLib.CriticalLRP.Orchestration.M2.DirectionalCovariance

namespace PercLib.CriticalLRP.Orchestration.M2.DirectionalCovariance

#print axioms sourceUnitBall_isCompact
#print axioms sourceBallMoment_pos
#print axioms sourceBallRadialMoment_pos
#print axioms sourceBallNormalizedMoment_pos
#print axioms dotProduct_sourceBallMatrix_mulVec
#print axioms normalizedSourceBallMatrix_trace
#print axioms normalizedSourceBallMatrix_posDef
#print axioms tendsto_inv_mul_of_div_weight
#print axioms eventually_ne_top_of_tendsto_toReal_div_pos
#print axioms tendsto_normalized_displacement_of_asymptotic_lt
#print axioms tendsto_normalized_displacement_of_asymptotic_two
#print axioms tendsto_normalizedCutoffCovariance_of_asymptotic_lt
#print axioms tendsto_normalizedCutoffCovariance_of_asymptotic_two
#print axioms tendsto_normalizedCutoffCovariance_exact_lt
#print axioms tendsto_normalizedCutoffCovariance_exact_two
#print axioms tendsto_normalizedCutoffCovariance_exact_gt
#print axioms exactGyrationCovariance_posDef
#print axioms exactGyrationCovariance_trace

end PercLib.CriticalLRP.Orchestration.M2.DirectionalCovariance
