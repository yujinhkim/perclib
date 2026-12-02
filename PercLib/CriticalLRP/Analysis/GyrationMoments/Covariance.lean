/-
Source: T. Hutchcroft, Critical long-range percolation I, arXiv:2508.18807v1,
proof of Proposition I.5.2 (construction of `Sigma_r`) and Definition I.5.16.

Scope: the concrete covariance matrix of the normalized cutoff two-point weights.
No covariance limit or displacement-limit theorem is asserted here.
-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.Limit
public import PercLib.CriticalLRP.LevyAnalysis.GaussianCovariance.Carrier
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Instances.Matrix

/-!
# Concrete cutoff covariances

The matrix below is the matrix of the bilinear form `Sigma_r` in the proof of
Proposition I.5.2. Its normalizer is the gyration numerator, rather than an
unknown limiting covariance or an asymptotic constant.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open PercLib.CriticalLRP.LevyAnalysis
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace PercLib.CriticalLRP.Orchestration.M2

variable (M : SourceModelData) (r : ℝ)

/-- The unnormalized matrix of second coordinate moments against the actual
cutoff two-point function. -/
noncomputable def cutoffSecondMomentMatrix : Matrix (Fin M.d) (Fin M.d) ℝ :=
  fun i j => ∑' y : M.V,
    toVec y i * toVec y j * cutTwoPoint M r y

/-- The concrete matrix `Sigma_r`: the second-moment matrix divided by the
cutoff gyration numerator `E_r[sum_{x in K} ||x||^2]`. -/
noncomputable def normalizedCutoffCovariance : Matrix (Fin M.d) (Fin M.d) ℝ :=
  (gyrationMoment M r).toReal⁻¹ • cutoffSecondMomentMatrix M r

/-- Evaluating a real cutoff two-point weight needs no summability hypothesis. -/
lemma toReal_ofReal_mul_cutTwoPointE (z : M.V) (a : ℝ) (ha : 0 ≤ a) :
    (ENNReal.ofReal a * cutTwoPointE M r z).toReal = a * cutTwoPoint M r z := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha]
  rfl

/-- Finiteness of the gyration numerator gives summability of its real
coordinate weights. -/
lemma summable_radial_twoPoint (hfin : gyrationMoment M r ≠ ⊤) :
    Summable fun y : M.V => dot (toVec y) (toVec y) * cutTwoPoint M r y := by
  have h := ENNReal.summable_toReal (f := fun y : M.V =>
    ENNReal.ofReal (dot (toVec y) (toVec y)) * cutTwoPointE M r y) (by
      rwa [← gyrationMoment_eq_tsum])
  simpa only [toReal_ofReal_mul_cutTwoPointE M r _ _ (dot_self_nonneg _)] using h

/-- Finiteness of the radial second moment implies absolute summability of
every coordinate cross-moment. -/
lemma summable_coordinate_twoPoint (hfin : gyrationMoment M r ≠ ⊤)
    (i j : Fin M.d) :
    Summable fun y : M.V => toVec y i * toVec y j * cutTwoPoint M r y := by
  let g : M.V → ℝ := fun y =>
    dot (toVec y) (toVec y) * cutTwoPoint M r y
  apply Summable.of_norm_bounded ((summable_radial_twoPoint M r hfin).add
    (summable_radial_twoPoint M r hfin))
  intro y
  have ht : 0 ≤ cutTwoPoint M r y := cutTwoPoint_nonneg M r y
  have hi : toVec y i ^ 2 ≤ dot (toVec y) (toVec y) := by
    unfold dot
    simpa only [pow_two] using
      Finset.single_le_sum (fun k _ => sq_nonneg (toVec y k)) (Finset.mem_univ i)
  have hj : toVec y j ^ 2 ≤ dot (toVec y) (toVec y) := by
    unfold dot
    simpa only [pow_two] using
      Finset.single_le_sum (fun k _ => sq_nonneg (toVec y k)) (Finset.mem_univ j)
  have hab : |toVec y i * toVec y j| ≤ toVec y i ^ 2 + toVec y j ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|toVec y i| - |toVec y j|), abs_nonneg (toVec y i),
      abs_nonneg (toVec y j), sq_abs (toVec y i), sq_abs (toVec y j)]
  change |toVec y i * toVec y j * cutTwoPoint M r y| ≤ g y + g y
  rw [abs_mul, abs_of_nonneg ht]
  dsimp only [g]
  calc
    |toVec y i * toVec y j| * cutTwoPoint M r y
        ≤ (toVec y i ^ 2 + toVec y j ^ 2) * cutTwoPoint M r y :=
      mul_le_mul_of_nonneg_right hab ht
    _ ≤ (dot (toVec y) (toVec y) + dot (toVec y) (toVec y)) *
        cutTwoPoint M r y := by gcongr
    _ = dot (toVec y) (toVec y) * cutTwoPoint M r y +
        dot (toVec y) (toVec y) * cutTwoPoint M r y := by ring

/-- The concrete second-moment matrix is symmetric. -/
lemma cutoffSecondMomentMatrix_isHermitian :
    (cutoffSecondMomentMatrix M r).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  apply Matrix.IsSymm.ext
  intro i j
  apply tsum_congr
  intro y
  rw [mul_comm (toVec y j) (toVec y i)]

/-- The quadratic form of the concrete second-moment matrix is exactly the
real directional second displacement moment. -/
lemma dotProduct_cutoffSecondMomentMatrix_mulVec
    (hfin : gyrationMoment M r ≠ ⊤) (u : Fin M.d → ℝ) :
    u ⬝ᵥ (cutoffSecondMomentMatrix M r) *ᵥ u =
      ∑' y : M.V, (dot (toVec y) u) ^ 2 * cutTwoPoint M r y := by
  have hs (i j : Fin M.d) :=
    summable_coordinate_twoPoint M r hfin i j
  calc
    u ⬝ᵥ (cutoffSecondMomentMatrix M r) *ᵥ u =
        ∑ i, ∑ j, u i * u j * ∑' y : M.V,
          toVec y i * toVec y j * cutTwoPoint M r y := by
      simp only [dotProduct, Matrix.mulVec, cutoffSecondMomentMatrix]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ i, ∑ j, ∑' y : M.V, u i * u j *
          (toVec y i * toVec y j * cutTwoPoint M r y) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact (Summable.tsum_mul_left (u i * u j) (hs i j)).symm
    _ = ∑ i, ∑' y : M.V, ∑ j, u i * u j *
          (toVec y i * toVec y j * cutTwoPoint M r y) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (Summable.tsum_finsetSum (s := Finset.univ) fun j _ =>
        Summable.mul_left (u i * u j) (hs i j)).symm
    _ = ∑' y : M.V, ∑ i, ∑ j, u i * u j *
          (toVec y i * toVec y j * cutTwoPoint M r y) := by
      exact (Summable.tsum_finsetSum (s := Finset.univ) fun i _ =>
        summable_sum (s := Finset.univ) fun j _ =>
          Summable.mul_left (u i * u j) (hs i j)).symm
    _ = ∑' y : M.V, (dot (toVec y) u) ^ 2 * cutTwoPoint M r y := by
      apply tsum_congr
      intro y
      simp only [dot, pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

/-- The unnormalized concrete covariance is positive semidefinite whenever the
radial second moment is finite. -/
lemma cutoffSecondMomentMatrix_posSemidef (hfin : gyrationMoment M r ≠ ⊤) :
    (cutoffSecondMomentMatrix M r).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (cutoffSecondMomentMatrix_isHermitian M r)
  intro u
  simp only [star_trivial]
  rw [dotProduct_cutoffSecondMomentMatrix_mulVec M r hfin]
  exact tsum_nonneg fun y => mul_nonneg (sq_nonneg _) (cutTwoPoint_nonneg M r y)

/-- The normalized cutoff covariance is positive semidefinite. -/
lemma normalizedCutoffCovariance_posSemidef (hfin : gyrationMoment M r ≠ ⊤) :
    (normalizedCutoffCovariance M r).PosSemidef := by
  rw [normalizedCutoffCovariance]
  exact (cutoffSecondMomentMatrix_posSemidef M r hfin).smul
    (inv_nonneg.mpr ENNReal.toReal_nonneg)

/-- The normalized matrix quadratic form is the normalized real directional
second moment. -/
lemma dotProduct_normalizedCutoffCovariance_mulVec
    (hfin : gyrationMoment M r ≠ ⊤) (u : Fin M.d → ℝ) :
    u ⬝ᵥ (normalizedCutoffCovariance M r) *ᵥ u =
      (gyrationMoment M r).toReal⁻¹ * (displacementMoment M 1 r u).toReal := by
  rw [normalizedCutoffCovariance]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_cutoffSecondMomentMatrix_mulVec M r hfin]
  rw [displacementMoment_toReal_eq_tsum]

/-- The trace of the unnormalized second-moment matrix is the real gyration
numerator. -/
lemma cutoffSecondMomentMatrix_trace (hfin : gyrationMoment M r ≠ ⊤) :
    (cutoffSecondMomentMatrix M r).trace = (gyrationMoment M r).toReal := by
  have hs (i : Fin M.d) : Summable fun y : M.V =>
      toVec y i * toVec y i * cutTwoPoint M r y :=
    summable_coordinate_twoPoint M r hfin i i
  rw [gyrationMoment_toReal_eq_tsum]
  calc
    ∑ i, ∑' y : M.V, toVec y i * toVec y i * cutTwoPoint M r y =
        ∑' y : M.V, ∑ i, toVec y i * toVec y i * cutTwoPoint M r y :=
      (Summable.tsum_finsetSum (s := Finset.univ) fun i _ => hs i).symm
    _ = ∑' y : M.V, dot (toVec y) (toVec y) * cutTwoPoint M r y := by
      apply tsum_congr
      intro y
      simp only [dot, Finset.sum_mul]

/-- The concrete cutoff covariance has exactly unit trace whenever its
normalizer is finite and nonzero. -/
lemma normalizedCutoffCovariance_trace (hfin : gyrationMoment M r ≠ ⊤)
    (hpos : (gyrationMoment M r).toReal ≠ 0) :
    (normalizedCutoffCovariance M r).trace = 1 := by
  rw [normalizedCutoffCovariance, Matrix.trace_smul,
    cutoffSecondMomentMatrix_trace M r hfin]
  exact inv_mul_cancel₀ hpos

/-- The gyration numerator is the source normalizer `xi_2^2(r) E_r|K|`. -/
lemma xi2sq_mul_cutMoment_one (hzero : M.cutMoment 1 r ≠ 0)
    (hvol : M.cutMoment 1 r ≠ ⊤) :
    xi2sq M r * M.cutMoment 1 r = gyrationMoment M r := by
  rw [xi2sq]
  exact ENNReal.div_mul_cancel hzero hvol

/-- With finite nonzero first moment, the definition uses literally the
source's denominator `xi_2^2(r) E_r|K|`. -/
lemma normalizedCutoffCovariance_eq_sourceNormalizer
    (hzero : M.cutMoment 1 r ≠ 0) (hvol : M.cutMoment 1 r ≠ ⊤) :
    normalizedCutoffCovariance M r =
      (xi2sq M r * M.cutMoment 1 r).toReal⁻¹ • cutoffSecondMomentMatrix M r := by
  rw [xi2sq_mul_cutMoment_one M r hzero hvol, normalizedCutoffCovariance]

/-- The Gaussian covariance bilinear form for the concrete cutoff matrix is
the actual normalized directional second displacement moment. -/
lemma covarianceBilin_multivariateGaussian_normalizedCutoffCovariance
    (hfin : gyrationMoment M r ≠ ⊤) (u : EuclideanSpace ℝ (Fin M.d)) :
    covarianceBilin (multivariateGaussian 0 (normalizedCutoffCovariance M r)) u u =
      (gyrationMoment M r).toReal⁻¹ *
        (displacementMoment M 1 r (fun i => u i)).toReal := by
  rw [covarianceBilin_multivariateGaussian_zero_apply
    (normalizedCutoffCovariance_posSemidef M r hfin), real_inner_comm,
    Matrix.inner_toEuclideanCLM]
  exact dotProduct_normalizedCutoffCovariance_mulVec M r hfin (fun i => u i)

/-- The exponential-time Gaussian associated to the actual normalized cutoff
covariance has the source matrix-characteristic function. -/
lemma charFun_expGaussianMixture_normalizedCutoffCovariance
    (hfin : gyrationMoment M r ≠ ⊤) (u : EuclideanSpace ℝ (Fin M.d)) :
    charFun (expGaussianMixture
      (multivariateGaussian 0 (normalizedCutoffCovariance M r))) u =
        (1 + ((((gyrationMoment M r).toReal⁻¹ *
          (displacementMoment M 1 r (fun i => u i)).toReal) : ℝ) : ℂ) / 2)⁻¹ := by
  rw [charFun_expGaussianMixture_multivariateGaussian_zero
    (normalizedCutoffCovariance_posSemidef M r hfin), real_inner_comm,
    Matrix.inner_toEuclideanCLM,
    dotProduct_normalizedCutoffCovariance_mulVec M r hfin]

/-- Positive semidefiniteness passes to a genuine limit of the concrete cutoff
covariance matrices. -/
lemma posSemidef_of_tendsto_normalizedCutoffCovariance
    {S : Matrix (Fin M.d) (Fin M.d) ℝ}
    (hlim : Tendsto (normalizedCutoffCovariance M) atTop (𝓝 S))
    (hfin : ∀ᶠ s in atTop, gyrationMoment M s ≠ ⊤) : S.PosSemidef := by
  exact Matrix.posSemidef_is_closed.mem_of_tendsto hlim
    (hfin.mono fun s hs => normalizedCutoffCovariance_posSemidef M s hs)

/-- The source's positive-definiteness argument for a limiting covariance:
positive limits of every nonzero directional normalized second moment imply
positive definiteness of the limiting matrix. Matrix convergence and directional
moment convergence are separate, explicit inputs. -/
lemma posDef_of_tendsto_normalizedCutoffCovariance
    {S : Matrix (Fin M.d) (Fin M.d) ℝ} {Q : (Fin M.d → ℝ) → ℝ}
    (hlim : Tendsto (normalizedCutoffCovariance M) atTop (𝓝 S))
    (hfin : ∀ᶠ s in atTop, gyrationMoment M s ≠ ⊤)
    (hQ : ∀ u : Fin M.d → ℝ, Tendsto (fun s =>
      (gyrationMoment M s).toReal⁻¹ * (displacementMoment M 1 s u).toReal)
      atTop (𝓝 (Q u)))
    (hQpos : ∀ u : Fin M.d → ℝ, u ≠ 0 → 0 < Q u) : S.PosDef := by
  have hpsd := posSemidef_of_tendsto_normalizedCutoffCovariance M hlim hfin
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian
  intro u hu
  have hcont : Continuous fun A : Matrix (Fin M.d) (Fin M.d) ℝ =>
      u ⬝ᵥ A *ᵥ u :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  have hmat : Tendsto (fun s => u ⬝ᵥ (normalizedCutoffCovariance M s) *ᵥ u)
      atTop (𝓝 (u ⬝ᵥ S *ᵥ u)) := (hcont.tendsto S).comp hlim
  have hmoment : Tendsto (fun s => (gyrationMoment M s).toReal⁻¹ *
      (displacementMoment M 1 s u).toReal) atTop (𝓝 (u ⬝ᵥ S *ᵥ u)) := by
    apply hmat.congr'
    exact hfin.mono fun s hs => dotProduct_normalizedCutoffCovariance_mulVec M s hs u
  have heq : u ⬝ᵥ S *ᵥ u = Q u := tendsto_nhds_unique hmoment (hQ u)
  simp only [star_trivial]
  rw [heq]
  exact hQpos u hu

/-- The stopped Brownian law associated to a genuine concrete covariance limit
has the matrix characteristic function of Definition I.5.16. -/
lemma charFun_expGaussianMixture_of_tendsto_normalizedCutoffCovariance
    {S : Matrix (Fin M.d) (Fin M.d) ℝ}
    (hlim : Tendsto (normalizedCutoffCovariance M) atTop (𝓝 S))
    (hfin : ∀ᶠ s in atTop, gyrationMoment M s ≠ ⊤)
    (u : EuclideanSpace ℝ (Fin M.d)) :
    charFun (expGaussianMixture (multivariateGaussian 0 S)) u =
      (1 + ((inner ℝ ((Matrix.toEuclideanCLM (n := Fin M.d) (𝕜 := ℝ) S) u) u : ℝ) : ℂ) /
        2)⁻¹ := by
  exact charFun_expGaussianMixture_multivariateGaussian_zero
    (posSemidef_of_tendsto_normalizedCutoffCovariance M hlim hfin) u

/-- Positive directional limits also give absolute continuity of the stopped
Gaussian attached to a genuine concrete covariance limit. -/
lemma expGaussianMixture_absolutelyContinuous_of_tendsto_covariance
    {S : Matrix (Fin M.d) (Fin M.d) ℝ} {Q : (Fin M.d → ℝ) → ℝ}
    (hlim : Tendsto (normalizedCutoffCovariance M) atTop (𝓝 S))
    (hfin : ∀ᶠ s in atTop, gyrationMoment M s ≠ ⊤)
    (hQ : ∀ u : Fin M.d → ℝ, Tendsto (fun s =>
      (gyrationMoment M s).toReal⁻¹ * (displacementMoment M 1 s u).toReal)
      atTop (𝓝 (Q u)))
    (hQpos : ∀ u : Fin M.d → ℝ, u ≠ 0 → 0 < Q u) :
    expGaussianMixture (multivariateGaussian 0 S) ≪ volume := by
  exact expGaussianMixture_multivariateGaussian_zero_absolutelyContinuous
    (posDef_of_tendsto_normalizedCutoffCovariance M hlim hfin hQ hQpos)

/-- Unit trace passes to a genuine limit of the concrete cutoff covariance
matrices if the normalizers are eventually finite and nonzero. -/
lemma trace_eq_one_of_tendsto_normalizedCutoffCovariance
    {S : Matrix (Fin M.d) (Fin M.d) ℝ}
    (hlim : Tendsto (normalizedCutoffCovariance M) atTop (𝓝 S))
    (hfin : ∀ᶠ s in atTop, gyrationMoment M s ≠ ⊤)
    (hpos : ∀ᶠ s in atTop, (gyrationMoment M s).toReal ≠ 0) : S.trace = 1 := by
  have ht : Tendsto (fun s => (normalizedCutoffCovariance M s).trace) atTop
      (𝓝 S.trace) := (continuous_id.matrix_trace.tendsto S).comp hlim
  have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  exact tendsto_nhds_unique_of_eventuallyEq ht hconst
    ((hfin.and hpos).mono fun s hs => normalizedCutoffCovariance_trace M s hs.1 hs.2)

end PercLib.CriticalLRP.Orchestration.M2

namespace PercLib.CriticalLRP.Orchestration.M2

#print axioms cutoffSecondMomentMatrix_posSemidef
#print axioms normalizedCutoffCovariance_posSemidef
#print axioms dotProduct_normalizedCutoffCovariance_mulVec
#print axioms cutoffSecondMomentMatrix_trace
#print axioms normalizedCutoffCovariance_trace
#print axioms covarianceBilin_multivariateGaussian_normalizedCutoffCovariance
#print axioms charFun_expGaussianMixture_normalizedCutoffCovariance
#print axioms posSemidef_of_tendsto_normalizedCutoffCovariance
#print axioms posDef_of_tendsto_normalizedCutoffCovariance
#print axioms charFun_expGaussianMixture_of_tendsto_normalizedCutoffCovariance
#print axioms expGaussianMixture_absolutelyContinuous_of_tendsto_covariance
#print axioms trace_eq_one_of_tendsto_normalizedCutoffCovariance

end PercLib.CriticalLRP.Orchestration.M2
