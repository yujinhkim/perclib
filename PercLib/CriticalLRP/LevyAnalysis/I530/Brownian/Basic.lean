/-
Brownian covariance-factor inputs for Proposition I.5.30 (I.5.38--I.5.43).
The accepted stable density package is in Defs.lean.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I530.Brownian.Defs
public import Mathlib.MeasureTheory.Group.IntegralConvolution

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators ENNReal NNReal MeasureTheory Convolution

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

/-- The exact exponential-moment domain of a centred Gaussian's stopped law. -/
def brownianStoppedMGFDomain {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (γ : Measure E) : Set E :=
  {u | covarianceBilin γ u u < 2}

/-- The stopped Gaussian MGF domain is a neighbourhood of the origin. -/
theorem brownianStoppedMGFDomain_mem_nhds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (γ : Measure E) : brownianStoppedMGFDomain γ ∈ 𝓝 0 := by
  have hcont : Continuous (fun u : E => covarianceBilin γ u u) := by fun_prop
  apply (isOpen_lt hcont continuous_const).mem_nhds
  simp

/-- Joint time-space measurability gives a measurable stopped heat representative. -/
theorem measurable_realEuclideanBrownianResolventDensity
    {ι : Type*} [Fintype ι] (a : ℝ) :
    Measurable (realEuclideanBrownianResolventDensity (ι := ι) a) := by
  unfold realEuclideanBrownianResolventDensity
  have hmeas : Measurable (fun p : EuclideanSpace ℝ ι × ℝ =>
      Real.exp (-(a * p.2)) * euclideanGaussianPDFReal p.2.toNNReal p.1) := by
    unfold euclideanGaussianPDFReal piGaussianPDFReal
    fun_prop
  exact hmeas.stronglyMeasurable.integral_prod_right'.measurable

/-- The canonical covariance-transported Brownian density is measurable. -/
theorem measurable_posDefBrownianResolventDensity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (a : ℝ) :
    Measurable (posDefBrownianResolventDensity hS a) := by
  unfold posDefBrownianResolventDensity linearTransportDensity
  exact measurable_const.mul ((measurable_realEuclideanBrownianResolventDensity a).comp
    (posDefSqrtLinearEquiv hS).symm.toContinuousLinearEquiv.continuous.measurable)

/-- The canonical covariance Brownian density is nonnegative everywhere. -/
theorem posDefBrownianResolventDensity_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (a : ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ posDefBrownianResolventDensity hS a x := by
  unfold posDefBrownianResolventDensity linearTransportDensity
  exact mul_nonneg (abs_nonneg _) (realEuclideanBrownianResolventDensity_nonneg _ _)

/-- Exponential moments of the actual stopped Gaussian law transfer to its
canonical Haar density. -/
theorem integrable_exp_mul_posDefBrownianResolventDensity
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {u : EuclideanSpace ℝ ι}
    (hu : u ∈ brownianStoppedMGFDomain
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) S)) :
    Integrable (fun x => posDefBrownianResolventDensity hS 1 x *
      Real.exp (inner ℝ x u)) volume := by
  change covarianceBilin (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) u u < 2 at hu
  have hm := integrable_exp_inner_expGaussianMixture
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) (by simp) u hu
  rw [expGaussianMixture_multivariateGaussian_zero_eq_withDensity_posDef hS] at hm
  have hout := (integrable_withDensity_iff_integrable_smul'
    (f := fun x => ENNReal.ofReal (posDefBrownianResolventDensity hS 1 x))
    (g := fun x => Real.exp (inner ℝ x u))
    (measurable_posDefBrownianResolventDensity hS 1).ennreal_ofReal
    (by filter_upwards with x; exact ENNReal.ofReal_lt_top)).mp hm
  have hto (x : EuclideanSpace ℝ ι) :
      (ENNReal.ofReal (posDefBrownianResolventDensity hS 1 x)).toReal =
        posDefBrownianResolventDensity hS 1 x :=
    ENNReal.toReal_ofReal (posDefBrownianResolventDensity_nonneg hS 1 x)
  simpa only [hto, smul_eq_mul] using hout

/-- In particular, the canonical Brownian density itself is Haar-integrable. -/
theorem integrable_posDefBrownianResolventDensity
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (posDefBrownianResolventDensity hS 1) volume := by
  have h := integrable_exp_mul_posDefBrownianResolventDensity hS
    (u := 0) (mem_of_mem_nhds (brownianStoppedMGFDomain_mem_nhds
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) S)))
  simpa using h

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

/-- Exponential moments pass to the self-convolution of a probability law.
The proof uses the product measure directly. -/
theorem integrable_exp_inner_measure_conv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (ν : Measure E) [IsProbabilityMeasure ν] (u : E)
    (h : Integrable (fun x => Real.exp (inner ℝ x u)) ν) :
    Integrable (fun x => Real.exp (inner ℝ x u)) (ν ∗ ν) := by
  apply (integrable_conv_iff (by fun_prop)).mpr
  constructor
  · filter_upwards with x
    simpa only [inner_add_left, Real.exp_add] using
      h.const_mul (Real.exp (inner ℝ x u))
  · convert h.mul_const (∫ y, Real.exp (inner ℝ y u) ∂ν) using 1
    ext x
    simp only [inner_add_left, Real.exp_add, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le, integral_const_mul]

/-- The real convolution used by `TreeRecurrence` is the `ENNReal`
lconvolution almost everywhere whenever the nonnegative density is integrable. -/
theorem ofReal_treeConv_ae {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [BorelSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]
    [(volume : Measure E).IsAddHaarMeasure] [SigmaFinite (volume : Measure E)]
    {K : E → ℝ}
    (hK0 : ∀ x, 0 ≤ K x) (hKint : Integrable K volume) :
    (fun x => ENNReal.ofReal (TreeRecurrence.conv volume K K x)) =ᵐ[volume]
      ((fun x => ENNReal.ofReal (K x)) ⋆ₗ (fun x => ENNReal.ofReal (K x))) := by
  have hex : ∀ᵐ x : E ∂volume, Integrable (fun y => K (x - y) * K y) volume := by
    have h := hKint.ae_convolution_exists (ContinuousLinearMap.lsmul ℝ ℝ) hKint
    filter_upwards [h] with x hx
    simpa only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, mul_comm] using hx
  filter_upwards [hex] with x hx
  unfold TreeRecurrence.conv
  rw [ofReal_integral_eq_lintegral_ofReal hx]
  · unfold lconvolution
    apply lintegral_congr
    intro y
    rw [ENNReal.ofReal_mul (hK0 _), show -y + x = x - y by abel, mul_comm]
  · exact ae_of_all _ fun y => mul_nonneg (hK0 _) (hK0 _)

/-- The stopped Gaussian self-convolution has the literal real Brownian
self-convolution as its Haar density. -/
theorem expGaussianMixture_self_conv_eq_withDensity_posDef_treeConv
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    expGaussianMixture (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) ∗
        expGaussianMixture (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) =
      volume.withDensity (fun x => ENNReal.ofReal (TreeRecurrence.conv volume
        (posDefBrownianResolventDensity hS 1)
        (posDefBrownianResolventDensity hS 1) x)) := by
  rw [expGaussianMixture_multivariateGaussian_zero_eq_withDensity_posDef hS]
  rw [MeasureTheory.conv_withDensity_eq_lconvolution
    (measurable_posDefBrownianResolventDensity hS 1).ennreal_ofReal
    (measurable_posDefBrownianResolventDensity hS 1).ennreal_ofReal]
  apply withDensity_congr_ae
  exact (ofReal_treeConv_ae (posDefBrownianResolventDensity_nonneg hS 1)
    (integrable_posDefBrownianResolventDensity hS)).symm

/-- Exponential moments for the literal Brownian self-convolution density. -/
theorem integrable_exp_mul_posDefBrownianSelfConvolution
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {u : EuclideanSpace ℝ ι}
    (hu : u ∈ brownianStoppedMGFDomain
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) S)) :
    Integrable (fun x => TreeRecurrence.conv volume
      (posDefBrownianResolventDensity hS 1)
      (posDefBrownianResolventDensity hS 1) x * Real.exp (inner ℝ x u)) volume := by
  change covarianceBilin (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) u u < 2 at hu
  have hbase := integrable_exp_inner_expGaussianMixture
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) (by simp) u hu
  have hm := integrable_exp_inner_measure_conv
    (expGaussianMixture (multivariateGaussian (0 : EuclideanSpace ℝ ι) S)) u hbase
  rw [expGaussianMixture_self_conv_eq_withDensity_posDef_treeConv hS] at hm
  have hRmeas : Measurable (TreeRecurrence.conv volume
      (posDefBrownianResolventDensity hS 1)
      (posDefBrownianResolventDensity hS 1)) := by
    unfold TreeRecurrence.conv
    exact (((measurable_posDefBrownianResolventDensity hS 1).comp
      (measurable_fst.sub measurable_snd)).mul
      ((measurable_posDefBrownianResolventDensity hS 1).comp measurable_snd)).stronglyMeasurable
      |>.integral_prod_right'.measurable
  have hout := (integrable_withDensity_iff_integrable_smul'
    (f := fun x => ENNReal.ofReal (TreeRecurrence.conv volume
      (posDefBrownianResolventDensity hS 1)
      (posDefBrownianResolventDensity hS 1) x))
    (g := fun x => Real.exp (inner ℝ x u)) hRmeas.ennreal_ofReal
    (by filter_upwards with x; exact ENNReal.ofReal_lt_top)).mp hm
  have hR0 (x : EuclideanSpace ℝ ι) : 0 ≤ TreeRecurrence.conv volume
      (posDefBrownianResolventDensity hS 1)
      (posDefBrownianResolventDensity hS 1) x := by
    unfold TreeRecurrence.conv
    exact integral_nonneg fun y => mul_nonneg
      (posDefBrownianResolventDensity_nonneg hS 1 _)
      (posDefBrownianResolventDensity_nonneg hS 1 _)
  have hto (x : EuclideanSpace ℝ ι) :
      (ENNReal.ofReal (TreeRecurrence.conv volume
        (posDefBrownianResolventDensity hS 1)
        (posDefBrownianResolventDensity hS 1) x)).toReal =
        TreeRecurrence.conv volume (posDefBrownianResolventDensity hS 1)
          (posDefBrownianResolventDensity hS 1) x :=
    ENNReal.toReal_ofReal (hR0 x)
  simpa only [hto, smul_eq_mul] using hout

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

/-- A common MGF neighbourhood for two kernels gives integrability of every
one-edge-replaced tree monomial.  The dominating diagram uses `K + R`. -/
theorem integrable_tree_diagram_replaced_of_mgf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (K R : E → ℝ)
    (hK : Measurable K) (hR : Measurable R)
    (hK0 : ∀ x, 0 ≤ K x) (hR0 : ∀ x, 0 ≤ R x)
    (D : Set E) (hD : D ∈ 𝓝 0)
    (hKmgf : ∀ u ∈ D, Integrable (fun x => K x * Real.exp (inner ℝ x u)) volume)
    (hRmgf : ∀ u ∈ D, Integrable (fun x => R x * Real.exp (inner ℝ x u)) volume)
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    (e : Fin k ≃ {q // q ∈ orderedEdges G})
    {e₀ : Fin (k + 1) × Fin (k + 1)} (he₀ : e₀ ∈ orderedEdges G)
    {ι : Type*} (s : Finset ι) (v : ι → Fin k) (u : ι → E) (a : ι → ℕ) :
    Integrable (fun x : Fin k → E =>
      R (rootExtend x e₀.1 - rootExtend x e₀.2) *
        (∏ q ∈ (orderedEdges G).erase e₀,
          K (rootExtend x q.1 - rootExtend x q.2)) *
        ∏ q ∈ s, (inner ℝ (u q) (x (v q))) ^ (a q))
      (Measure.pi (fun _ : Fin k => (volume : Measure E))) := by
  classical
  let H : E → ℝ := fun z => K z + R z
  have hHm : Measurable H := hK.add hR
  have hH0 (z : E) : 0 ≤ H z := add_nonneg (hK0 z) (hR0 z)
  have hHmgf : ∀ w ∈ D,
      Integrable (fun x => H x * Real.exp (inner ℝ x w)) volume := by
    intro w hw
    have hsum := (hKmgf w hw).add (hRmgf w hw)
    apply hsum.congr
    filter_upwards with x
    dsimp [H]
    ring
  have hH := integrable_tree_diagram_of_mgf H hHm hH0 D hD hHmgf hG e s v u a
  have hroot (i : Fin (k + 1)) :
      Measurable (fun x : Fin k → E => rootExtend x i) := by
    induction i using Fin.cases with
    | zero => exact measurable_const
    | succ j => exact measurable_pi_apply j
  have hed (q : Fin (k + 1) × Fin (k + 1)) :
      Measurable (fun x : Fin k → E => rootExtend x q.1 - rootExtend x q.2) :=
    (hroot q.1).sub (hroot q.2)
  have hmon (q : ι) :
      Measurable (fun x : Fin k → E => inner ℝ (u q) (x (v q))) := by fun_prop
  apply Integrable.mono' hH.norm
  · exact (((hR.comp (hed e₀)).mul (Finset.measurable_prod _
      (fun q _ => hK.comp (hed q)))).mul (Finset.measurable_prod _
      (fun q _ => (hmon q).pow_const (a q)))).aestronglyMeasurable
  filter_upwards with x
  let M : ℝ := ∏ q ∈ s, (inner ℝ (u q) (x (v q))) ^ (a q)
  let Kprod : ℝ := ∏ q ∈ (orderedEdges G).erase e₀,
    K (rootExtend x q.1 - rootExtend x q.2)
  let Herase : ℝ := ∏ q ∈ (orderedEdges G).erase e₀,
    H (rootExtend x q.1 - rootExtend x q.2)
  let Hprod : ℝ := ∏ q ∈ orderedEdges G,
    H (rootExtend x q.1 - rootExtend x q.2)
  have hKprod0 : 0 ≤ Kprod := Finset.prod_nonneg fun q _ => hK0 _
  have hHprod0 : 0 ≤ Hprod := Finset.prod_nonneg fun q _ => hH0 _
  have hprodle : Kprod ≤ Herase := by
    apply Finset.prod_le_prod₀
    · intro q hq
      exact hK0 _
    · intro q hq
      exact le_add_of_nonneg_right (hR0 _)
  have hfirst : R (rootExtend x e₀.1 - rootExtend x e₀.2) * Kprod ≤
      H (rootExtend x e₀.1 - rootExtend x e₀.2) * Herase := by
    apply mul_le_mul _ hprodle hKprod0 (hH0 _)
    exact le_add_of_nonneg_left (hK0 _)
  have hHer : H (rootExtend x e₀.1 - rootExtend x e₀.2) * Herase = Hprod := by
    dsimp [Herase, Hprod]
    exact Finset.mul_prod_erase (orderedEdges G)
      (fun q => H (rootExtend x q.1 - rootExtend x q.2)) he₀
  change ‖R (rootExtend x e₀.1 - rootExtend x e₀.2) * Kprod * M‖ ≤ ‖Hprod * M‖
  rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (hR0 _) hKprod0),
    norm_mul, Real.norm_of_nonneg hHprod0, ← hHer]
  exact mul_le_mul_of_nonneg_right hfirst (norm_nonneg M)

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

/-- The canonical Brownian self-convolution kernel appearing in (I.5.43). -/
noncomputable def posDefBrownianSelfConvolution
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) : ℝ :=
  TreeRecurrence.conv volume (posDefBrownianResolventDensity hS 1)
    (posDefBrownianResolventDensity hS 1) x

/-- Measurability of the canonical Brownian self-convolution. -/
theorem measurable_posDefBrownianSelfConvolution
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Measurable (posDefBrownianSelfConvolution hS) := by
  unfold posDefBrownianSelfConvolution TreeRecurrence.conv
  exact (((measurable_posDefBrownianResolventDensity hS 1).comp
    (measurable_fst.sub measurable_snd)).mul
    ((measurable_posDefBrownianResolventDensity hS 1).comp
      measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

/-- The real self-convolution is nonnegative under its integral convention. -/
theorem posDefBrownianSelfConvolution_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    0 ≤ posDefBrownianSelfConvolution hS x := by
  unfold posDefBrownianSelfConvolution TreeRecurrence.conv
  exact integral_nonneg fun _ => mul_nonneg
    (posDefBrownianResolventDensity_nonneg hS 1 _)
    (posDefBrownianResolventDensity_nonneg hS 1 _)

/-- Compact name for the self-convolution MGF integrability proved above. -/
theorem integrable_exp_mul_posDefBrownianSelfConvolution'
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {u : EuclideanSpace ℝ ι}
    (hu : u ∈ brownianStoppedMGFDomain
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) S)) :
    Integrable (fun x => posDefBrownianSelfConvolution hS x *
      Real.exp (inner ℝ x u)) volume := by
  exact integrable_exp_mul_posDefBrownianSelfConvolution hS hu

/-- All-tree/all-inner-product-monomial integrability of the canonical
Brownian covariance kernel. -/
theorem integrable_posDefBrownianResolventDensity_tree_diagram
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    (e : Fin k ≃ {q // q ∈ orderedEdges G})
    {τ : Type*} (s : Finset τ) (v : τ → Fin k) (u : τ → EuclideanSpace ℝ ι)
    (a : τ → ℕ) :
    Integrable (fun x : Fin k → EuclideanSpace ℝ ι =>
      (∏ q ∈ orderedEdges G,
        posDefBrownianResolventDensity hS 1
          (rootExtend x q.1 - rootExtend x q.2)) *
        ∏ q ∈ s, (inner ℝ (u q) (x (v q))) ^ (a q))
      (Measure.pi (fun _ : Fin k => (volume : Measure (EuclideanSpace ℝ ι)))) := by
  exact integrable_tree_diagram_of_mgf
    (posDefBrownianResolventDensity hS 1)
    (measurable_posDefBrownianResolventDensity hS 1)
    (posDefBrownianResolventDensity_nonneg hS 1)
    (brownianStoppedMGFDomain (multivariateGaussian (0 : EuclideanSpace ℝ ι) S))
    (brownianStoppedMGFDomain_mem_nhds _)
    (fun _ hu => integrable_exp_mul_posDefBrownianResolventDensity hS hu)
    hG e s v u a

/-- The same all-tree/monomial package for the Brownian self-convolution. -/
theorem integrable_posDefBrownianSelfConvolution_tree_diagram
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    (e : Fin k ≃ {q // q ∈ orderedEdges G})
    {τ : Type*} (s : Finset τ) (v : τ → Fin k) (u : τ → EuclideanSpace ℝ ι)
    (a : τ → ℕ) :
    Integrable (fun x : Fin k → EuclideanSpace ℝ ι =>
      (∏ q ∈ orderedEdges G, posDefBrownianSelfConvolution hS
        (rootExtend x q.1 - rootExtend x q.2)) *
        ∏ q ∈ s, (inner ℝ (u q) (x (v q))) ^ (a q))
      (Measure.pi (fun _ : Fin k => (volume : Measure (EuclideanSpace ℝ ι)))) := by
  exact integrable_tree_diagram_of_mgf
    (posDefBrownianSelfConvolution hS)
    (measurable_posDefBrownianSelfConvolution hS)
    (posDefBrownianSelfConvolution_nonneg hS)
    (brownianStoppedMGFDomain (multivariateGaussian (0 : EuclideanSpace ℝ ι) S))
    (brownianStoppedMGFDomain_mem_nhds _)
    (fun _ hu => integrable_exp_mul_posDefBrownianSelfConvolution' hS hu)
    hG e s v u a

/-- Every ordered Brownian edge replacement is integrable for every tree and
every finite inner-product monomial. -/
theorem integrable_posDefBrownianResolventDensity_replaced_tree_diagram
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    (e : Fin k ≃ {q // q ∈ orderedEdges G})
    {e₀ : Fin (k + 1) × Fin (k + 1)} (he₀ : e₀ ∈ orderedEdges G)
    {τ : Type*} (s : Finset τ) (v : τ → Fin k) (u : τ → EuclideanSpace ℝ ι)
    (a : τ → ℕ) :
    Integrable (fun x : Fin k → EuclideanSpace ℝ ι =>
      posDefBrownianSelfConvolution hS (rootExtend x e₀.1 - rootExtend x e₀.2) *
        (∏ q ∈ (orderedEdges G).erase e₀, posDefBrownianResolventDensity hS 1
          (rootExtend x q.1 - rootExtend x q.2)) *
        ∏ q ∈ s, (inner ℝ (u q) (x (v q))) ^ (a q))
      (Measure.pi (fun _ : Fin k => (volume : Measure (EuclideanSpace ℝ ι)))) := by
  exact integrable_tree_diagram_replaced_of_mgf
    (posDefBrownianResolventDensity hS 1) (posDefBrownianSelfConvolution hS)
    (measurable_posDefBrownianResolventDensity hS 1)
    (measurable_posDefBrownianSelfConvolution hS)
    (posDefBrownianResolventDensity_nonneg hS 1)
    (posDefBrownianSelfConvolution_nonneg hS)
    (brownianStoppedMGFDomain (multivariateGaussian (0 : EuclideanSpace ℝ ι) S))
    (brownianStoppedMGFDomain_mem_nhds _)
    (fun _ hu => integrable_exp_mul_posDefBrownianResolventDensity hS hu)
    (fun _ hu => integrable_exp_mul_posDefBrownianSelfConvolution' hS hu)
    hG e he₀ s v u a

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

/-- The source Brownian stopped-clock kernel on the positive rate scale. -/
noncomputable def posDefBrownianClockKernel
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (lam : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  posDefBrownianResolventDensity hS (lam ^ 2)⁻¹ x

/-- At clock one the source kernel is the canonical unit Brownian density. -/
theorem posDefBrownianClockKernel_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    posDefBrownianClockKernel hS 1 = posDefBrownianResolventDensity hS 1 := by
  funext x
  simp [posDefBrownianClockKernel]

/-- The exact Brownian factor of (I.5.43), with the derivative expressed by the
named self-convolution kernel. -/
theorem hasDerivAt_posDefBrownianClockKernel
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    HasDerivAt (fun lam => posDefBrownianClockKernel hS lam x)
      (2 * posDefBrownianSelfConvolution hS x) 1 := by
  exact hasDerivAt_posDefBrownianResolventDensity_inv_sq hS hx

/-- Production `spatialIntegrand` form of Brownian all-tree monomial
integrability, with the monomial atoms grouped by vertex. -/
theorem integrable_posDefBrownianResolventDensity_spatialIntegrand
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {τ : Type*} (s : Finset τ) (v : τ → Fin k) (u : τ → EuclideanSpace ℝ ι)
    (a : τ → ℕ) :
    Integrable (spatialIntegrand G (posDefBrownianResolventDensity hS 1)
      (fun i x => ∏ q ∈ s with v q = i, (inner ℝ (u q) x) ^ (a q)))
      (Measure.pi (fun _ : Fin k => (volume : Measure (EuclideanSpace ℝ ι)))) := by
  let P : Fin k → EuclideanSpace ℝ ι → ℝ := fun i x =>
    ∏ q ∈ s with v q = i, (inner ℝ (u q) x) ^ (a q)
  have h := integrable_posDefBrownianResolventDensity_tree_diagram hS hG
    (orderedEdgesFinEquiv hG) s v u a
  change Integrable (spatialIntegrand G (posDefBrownianResolventDensity hS 1) P)
    (Measure.pi (fun _ : Fin k => (volume : Measure (EuclideanSpace ℝ ι))))
  convert h using 1
  ext x
  simp only [spatialIntegrand, P]
  apply congrArg ((∏ q ∈ orderedEdges G, posDefBrownianResolventDensity hS 1
    (rootExtend x q.1 - rootExtend x q.2)) * ·)
  calc
    (∏ j, ∏ q ∈ s with v q = j, (inner ℝ (u q) (x j)) ^ (a q)) =
        ∏ j, ∏ q ∈ s with v q = j, (inner ℝ (u q) (x (v q))) ^ (a q) := by
      apply Finset.prod_congr rfl
      intro j hj
      apply Finset.prod_congr rfl
      intro q hq
      rw [(Finset.mem_filter.mp hq).2]
    _ = _ := Finset.prod_fiberwise s v
      (fun q => inner ℝ (u q) (x (v q)) ^ (a q))

/-- Production `replacedIntegrand` form of every Brownian ordered-edge
replacement, again with arbitrary grouped inner-product monomials. -/
theorem integrable_posDefBrownianResolventDensity_replacedIntegrand
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {e₀ : Fin (k + 1) × Fin (k + 1)} (he₀ : e₀ ∈ orderedEdges G)
    {τ : Type*} (s : Finset τ) (v : τ → Fin k) (u : τ → EuclideanSpace ℝ ι)
    (a : τ → ℕ) :
    Integrable (replacedIntegrand G (posDefBrownianResolventDensity hS 1)
      (posDefBrownianSelfConvolution hS)
      (fun i x => ∏ q ∈ s with v q = i, (inner ℝ (u q) x) ^ (a q)) e₀)
      (Measure.pi (fun _ : Fin k => (volume : Measure (EuclideanSpace ℝ ι)))) := by
  let P : Fin k → EuclideanSpace ℝ ι → ℝ := fun i x =>
    ∏ q ∈ s with v q = i, (inner ℝ (u q) x) ^ (a q)
  have h := integrable_posDefBrownianResolventDensity_replaced_tree_diagram hS hG
    (orderedEdgesFinEquiv hG) he₀ s v u a
  change Integrable (replacedIntegrand G (posDefBrownianResolventDensity hS 1)
    (posDefBrownianSelfConvolution hS) P e₀)
    (Measure.pi (fun _ : Fin k => (volume : Measure (EuclideanSpace ℝ ι))))
  convert h using 1
  ext x
  simp only [replacedIntegrand, P]
  apply congrArg ((posDefBrownianSelfConvolution hS
    (rootExtend x e₀.1 - rootExtend x e₀.2) *
      ∏ q ∈ (orderedEdges G).erase e₀, posDefBrownianResolventDensity hS 1
        (rootExtend x q.1 - rootExtend x q.2)) * ·)
  calc
    (∏ j, ∏ q ∈ s with v q = j, (inner ℝ (u q) (x j)) ^ (a q)) =
        ∏ j, ∏ q ∈ s with v q = j, (inner ℝ (u q) (x (v q))) ^ (a q) := by
      apply Finset.prod_congr rfl
      intro j hj
      apply Finset.prod_congr rfl
      intro q hq
      rw [(Finset.mem_filter.mp hq).2]
    _ = _ := Finset.prod_fiberwise s v
      (fun q => inner ℝ (u q) (x (v q)) ^ (a q))

/-- The original integrand and every literal `2 * κ * κ` edge replacement are
integrable in the actual clock-parametric syntax. -/
theorem integrable_posDefBrownian_clock_tree_and_replacements
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {τ : Type*} (s : Finset τ) (v : τ → Fin k) (u : τ → EuclideanSpace ℝ ι)
    (a : τ → ℕ) :
    Integrable (parametricIntegrand G (posDefBrownianClockKernel hS)
      (fun i x => ∏ q ∈ s with v q = i, (inner ℝ (u q) x) ^ (a q)) 1)
      (Measure.pi (fun _ : Fin k => (volume : Measure (EuclideanSpace ℝ ι)))) ∧
      ∀ e₀ ∈ orderedEdges G,
        Integrable (parametricReplacedIntegrand G (posDefBrownianClockKernel hS)
          (fun _ x => 2 * posDefBrownianSelfConvolution hS x)
          (fun i x => ∏ q ∈ s with v q = i, (inner ℝ (u q) x) ^ (a q)) e₀ 1)
          (Measure.pi (fun _ : Fin k => (volume : Measure (EuclideanSpace ℝ ι)))) := by
  constructor
  · apply (integrable_posDefBrownianResolventDensity_spatialIntegrand
      hS hG s v u a).congr
    filter_upwards with x
    unfold spatialIntegrand parametricIntegrand
    rw [posDefBrownianClockKernel_one]
  · intro e₀ he₀
    have h := (integrable_posDefBrownianResolventDensity_replacedIntegrand hS hG
      he₀ s v u a).const_mul 2
    convert h using 1
    ext x
    simp only [posDefBrownianClockKernel_one, parametricReplacedIntegrand,
      replacedIntegrand]
    ring

/-- The clock-parametric Brownian tree integrands are measurable at every rate,
so the neighbourhood measurability premise is automatic. -/
theorem aestronglyMeasurable_posDefBrownian_clock_parametricIntegrand
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {k : ℕ} (G : SimpleGraph (Fin (k + 1)))
    {τ : Type*} (s : Finset τ) (v : τ → Fin k) (u : τ → EuclideanSpace ℝ ι)
    (a : τ → ℕ) (lam : ℝ) :
    AEStronglyMeasurable (parametricIntegrand G (posDefBrownianClockKernel hS)
      (fun i x => ∏ q ∈ s with v q = i, (inner ℝ (u q) x) ^ (a q)) lam)
      (Measure.pi (fun _ : Fin k => (volume : Measure (EuclideanSpace ℝ ι)))) := by
  have hroot (i : Fin (k + 1)) :
      Measurable (fun x : Fin k → EuclideanSpace ℝ ι => rootExtend x i) := by
    induction i using Fin.cases with
    | zero => exact measurable_const
    | succ j => exact measurable_pi_apply j
  have hed (q : Fin (k + 1) × Fin (k + 1)) :
      Measurable (fun x : Fin k → EuclideanSpace ℝ ι =>
        rootExtend x q.1 - rootExtend x q.2) := (hroot q.1).sub (hroot q.2)
  have hmon (q : τ) : Measurable (fun x : Fin k → EuclideanSpace ℝ ι =>
      inner ℝ (u q) (x (v q))) := by fun_prop
  apply Measurable.aestronglyMeasurable
  unfold parametricIntegrand posDefBrownianClockKernel
  exact ((Finset.measurable_prod _ (fun q _ =>
    (measurable_posDefBrownianResolventDensity hS _).comp (hed q))).mul
    (Finset.measurable_prod _ (fun i _ => Finset.measurable_prod _
      (fun q hq => by
        rw [← (Finset.mem_filter.mp hq).2]
        exact (hmon q).pow_const (a q)))))

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

/-- Positive-time heat integrand scaling for the isotropic Brownian resolvent. -/
theorem realEuclidean_clockHeat_scaling_integrand
    {ι : Type*} [Fintype ι] {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (x : EuclideanSpace ℝ ι) :
    Real.exp (-(((lam ^ 2)⁻¹) * (lam ^ 2 * t))) *
        euclideanGaussianPDFReal (lam ^ 2 * t).toNNReal (lam • x) =
      lam ^ (-(Fintype.card ι : ℝ)) *
        (Real.exp (-(1 * t)) * euclideanGaussianPDFReal t.toNNReal x) := by
  have hclock : -(((lam ^ 2)⁻¹) * (lam ^ 2 * t)) = -(1 * t) := by
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hlam.ne'), one_mul]
  have hgauss : -(‖lam • x‖ ^ 2 / 2) / (lam ^ 2 * t) = -(‖x‖ ^ 2 / 2) / t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
    field_simp
  have hpower : (lam ^ 2 * t) ^ (-(Fintype.card ι : ℝ) / 2) =
      lam ^ (-(Fintype.card ι : ℝ)) * t ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [Real.mul_rpow (sq_nonneg lam) ht.le, ← Real.rpow_natCast lam 2,
      ← Real.rpow_mul hlam.le]
    congr 2
    ring
  rw [euclideanGaussianPDFReal_toNNReal_eq (mul_pos (sq_pos_of_pos hlam) ht) (lam • x),
    euclideanGaussianPDFReal_toNNReal_eq ht x, hclock, hgauss, hpower]
  ring

/-- Exact spatial scaling of the isotropic stopped Brownian resolvent. -/
theorem realEuclideanBrownianResolventDensity_scaling
    {ι : Type*} [Fintype ι] {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ ι) :
    realEuclideanBrownianResolventDensity 1 x =
      lam ^ ((Fintype.card ι : ℝ) - 2) *
        realEuclideanBrownianResolventDensity (lam ^ 2)⁻¹ (lam • x) := by
  let F : ℝ → ℝ := fun s => Real.exp (-(((lam ^ 2)⁻¹) * s)) *
    euclideanGaussianPDFReal s.toNNReal (lam • x)
  let g : ℝ → ℝ := fun s => Real.exp (-(1 * s)) * euclideanGaussianPDFReal s.toNNReal x
  have hchange := integral_comp_mul_left_Ioi F 0 (sq_pos_of_pos hlam)
  have hreal : realEuclideanBrownianResolventDensity (lam ^ 2)⁻¹ (lam • x) =
      lam ^ 2 * ∫ s in Ioi (0 : ℝ), F (lam ^ 2 * s) := by
    simp only [F, mul_zero, smul_eq_mul] at hchange
    calc
      realEuclideanBrownianResolventDensity (lam ^ 2)⁻¹ (lam • x) =
          lam ^ 2 * ((lam ^ 2)⁻¹ *
            realEuclideanBrownianResolventDensity (lam ^ 2)⁻¹ (lam • x)) := by
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hlam.ne'), one_mul]
      _ = lam ^ 2 * ∫ s in Ioi (0 : ℝ), F (lam ^ 2 * s) :=
        congrArg (fun z : ℝ => lam ^ 2 * z) hchange.symm
  have hscaled : realEuclideanBrownianResolventDensity (lam ^ 2)⁻¹ (lam • x) =
      lam ^ (2 - (Fintype.card ι : ℝ)) *
        realEuclideanBrownianResolventDensity 1 x := by
    rw [hreal]
    calc
      lam ^ 2 * ∫ s in Ioi (0 : ℝ), F (lam ^ 2 * s) =
          ∫ s in Ioi (0 : ℝ), lam ^ 2 * F (lam ^ 2 * s) := by
        rw [MeasureTheory.integral_const_mul]
      _ = ∫ s in Ioi (0 : ℝ),
          lam ^ (2 - (Fintype.card ι : ℝ)) * g s := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        have hp := realEuclidean_clockHeat_scaling_integrand hlam hs x
        have hpF : F (lam ^ 2 * s) =
            lam ^ (-(Fintype.card ι : ℝ)) * g s := by
          dsimp [F, g] at hp ⊢
          exact hp
        calc
          lam ^ 2 * F (lam ^ 2 * s) =
              lam ^ (2 : ℝ) * F (lam ^ 2 * s) := by rw [Real.rpow_two]
          _ = lam ^ (2 : ℝ) * (lam ^ (-(Fintype.card ι : ℝ)) * g s) := by rw [hpF]
          _ = (lam ^ (2 : ℝ) * lam ^ (-(Fintype.card ι : ℝ))) * g s := by ring
          _ = lam ^ (2 - (Fintype.card ι : ℝ)) * g s := by
            rw [← Real.rpow_add hlam]
            congr 2
      _ = lam ^ (2 - (Fintype.card ι : ℝ)) *
          realEuclideanBrownianResolventDensity 1 x := by
        rw [MeasureTheory.integral_const_mul]
        rfl
  rw [hscaled, ← mul_assoc, ← Real.rpow_add hlam]
  simp

/-- Exact spatial scaling for the canonical covariance Brownian density. -/
theorem posDefBrownianResolventDensity_scaling
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ ι) :
    posDefBrownianResolventDensity hS 1 x =
      lam ^ ((Fintype.card ι : ℝ) - 2) *
        posDefBrownianResolventDensity hS (lam ^ 2)⁻¹ (lam • x) := by
  let e := posDefSqrtLinearEquiv hS
  have hreal := realEuclideanBrownianResolventDensity_scaling (ι := ι) hlam (e.symm x)
  have hes : e.symm (lam • x) = lam • e.symm x := by
    rw [map_smul]
  unfold posDefBrownianResolventDensity linearTransportDensity
  change |(LinearMap.det (e : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))⁻¹| *
      realEuclideanBrownianResolventDensity 1 (e.symm x) = _
  rw [hes]
  change _ = lam ^ ((Fintype.card ι : ℝ) - 2) *
    (|(LinearMap.det (e : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))⁻¹| *
      realEuclideanBrownianResolventDensity (lam ^ 2)⁻¹ (lam • e.symm x))
  rw [hreal]
  ring

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence WithLp

/-- The volume-compatible identification of a plain finite-coordinate tree
assignment with an assignment in `EuclideanSpace`. -/
def toEuclideanTree {d k : ℕ} (x : Fin k → (Fin d → ℝ)) :
    Fin k → EuclideanSpace ℝ (Fin d) := fun i => toLp 2 (x i)

/-- The plain-carrier Brownian resolvent transported by `toLp 2`. -/
noncomputable def plainPosDefBrownianResolventDensity
    {d : ℕ} [DecidableEq (Fin d)] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (a : ℝ) (x : Fin d → ℝ) : ℝ :=
  posDefBrownianResolventDensity hS a (toLp 2 x)

/-- The plain-carrier Brownian self-convolution transported by `toLp 2`. -/
noncomputable def plainPosDefBrownianSelfConvolution
    {d : ℕ} [DecidableEq (Fin d)] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (x : Fin d → ℝ) : ℝ :=
  posDefBrownianSelfConvolution hS (toLp 2 x)

/-- The plain-carrier source Brownian clock kernel. -/
noncomputable def plainPosDefBrownianClockKernel
    {d : ℕ} [DecidableEq (Fin d)] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (lam : ℝ) (x : Fin d → ℝ) : ℝ :=
  plainPosDefBrownianResolventDensity hS (lam ^ 2)⁻¹ x

/-- Productwise `toLp 2` preserves the production tree Lebesgue measure. -/
theorem measurePreserving_toEuclideanTree {d k : ℕ} :
    MeasurePreserving (toEuclideanTree (d := d) (k := k)) (piLebesgue d k)
      (Measure.pi (fun _ : Fin k =>
        (volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
  unfold toEuclideanTree piLebesgue
  exact measurePreserving_pi _ _ (fun _ => PiLp.volume_preserving_toLp (Fin d))

/-- Root-extended edge differences commute with `toEuclideanTree`. -/
theorem rootExtend_toEuclideanTree_sub {d k : ℕ}
    (x : Fin k → (Fin d → ℝ)) (q : Fin (k + 1) × Fin (k + 1)) :
    rootExtend (toEuclideanTree x) q.1 - rootExtend (toEuclideanTree x) q.2 =
      toLp 2 (rootExtend x q.1 - rootExtend x q.2) := by
  rcases q with ⟨i, j⟩
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [rootExtend, toEuclideanTree]

/-- Coordinate monomials computed in the standard basis of `EuclideanSpace`
pull back to the original plain coordinate monomials. -/
theorem coordinateMonomial_prod_toEuclideanTree {d k : ℕ}
    (w : Fin k → Fin d → ℕ) (x : Fin k → (Fin d → ℝ)) :
    (∏ q : Fin k × Fin d,
      inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ q.2)
        (toEuclideanTree x q.1) ^ (w q.1 q.2)) =
      ∏ i, coordinateMonomial (w i) (x i) := by
  rw [Fintype.prod_prod_type]
  unfold coordinateMonomial
  apply Finset.prod_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro j hj
  rw [EuclideanSpace.basisFun_inner]
  rfl

/-- Exact plain-carrier scaling for the Brownian clock kernel. -/
theorem plainPosDefBrownianClockKernel_scaling {d : ℕ} [DecidableEq (Fin d)]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {lam : ℝ} (hlam : 0 < lam)
    (x : Fin d → ℝ) :
    plainPosDefBrownianResolventDensity hS 1 x =
      lam ^ ((d : ℝ) - 2) * plainPosDefBrownianClockKernel hS lam (lam • x) := by
  change posDefBrownianResolventDensity hS 1 (toLp 2 x) =
    lam ^ ((d : ℝ) - 2) *
      posDefBrownianResolventDensity hS (lam ^ 2)⁻¹ (toLp 2 (lam • x))
  have h := posDefBrownianResolventDensity_scaling hS hlam (toLp 2 x)
  simpa only [Fintype.card_fin, WithLp.toLp_smul] using h

end PercLib.CriticalLRP.LevyAnalysis

