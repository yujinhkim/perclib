
module

public import PercLib.CriticalLRP.LevyAnalysis.I530.BrownianDominant
public import PercLib.CriticalLRP.Analysis.TreeRecurrence.Scaling

/-!
One-dimensional Brownian packaging for Proposition I.5.30.

This file transports the accepted Euclidean local dominant to the production
`piLebesgue` carrier and discharges the ordinary measurability/integrability
inputs of `spatial_recurrence_of_scaling`.  It is not a stable-branch or
arbitrary-covariance result.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped ENNReal NNReal Topology Pointwise BigOperators

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

/-- Integrability pulls back along the production plain/Euclidean tree isometry. -/
theorem integrable_plain_of_euclidean {k : ℕ}
    {f : (Fin k → EuclideanSpace ℝ (Fin 1)) → ℝ} {g : (Fin k → (Fin 1 → ℝ)) → ℝ}
    (hf : Integrable f (Measure.pi (fun _ : Fin k =>
      (volume : Measure (EuclideanSpace ℝ (Fin 1))))))
    (hfg : ∀ x, g x = f (toEuclideanTree x)) :
    Integrable g (piLebesgue 1 k) := by
  have h := measurePreserving_toEuclideanTree.integrable_comp_of_integrable hf
  exact h.congr (ae_of_all _ fun x => (hfg x).symm)

/-- The original unit-cutoff Brownian diagram is integrable on the Euclidean carrier. -/
theorem integrable_euclidBrownian_spatialIntegrand {k : ℕ}
    {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree) (w : Fin k → Fin 1 → ℕ) :
    Integrable (spatialIntegrand G (euclidResolventKernel 1) (euclidMonomial w))
      (Measure.pi (fun _ : Fin k => (volume : Measure (EuclideanSpace ℝ (Fin 1))))) := by
  have h := integrable_tree_diagram_of_mgf
    (euclidResolventKernel 1) (measurable_euclidResolventKernel _)
    (euclidResolventKernel_nonneg _) brownianMajorantDomain brownianMajorantDomain_mem_nhds
    (fun u hu => integrable_exp_inner_euclidResolvent (a := 1) (by norm_num) (by
      have hu' := hu
      simp only [brownianMajorantDomain, Set.mem_ofPred_eq] at hu'
      linarith))
    hG (TreeRecurrence.orderedEdgesFinEquiv hG)
    (Finset.univ : Finset (Fin k)) id
    (fun _ => EuclideanSpace.basisFun (Fin 1) ℝ 0) (fun i => w i 0)
  change Integrable (spatialIntegrand G (euclidResolventKernel 1) (euclidMonomial w)) _
  convert h using 1
  ext x
  simp only [spatialIntegrand]
  apply congrArg ((∏ q ∈ orderedEdges G, euclidResolventKernel 1
    (rootExtend x q.1 - rootExtend x q.2)) * ·)
  calc
    (∏ j, euclidMonomial w j (x j)) =
        ∏ j, ∏ q ∈ (Finset.univ : Finset (Fin k)) with id q = j,
          (inner ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0) (x j)) ^ (w q 0) := by
      apply Finset.prod_congr rfl
      intro j _hj
      have hj := congrFun (congrFun (euclidMonomial_eq_vertex w) j) (x j)
      simpa only [id_eq] using hj.symm
    _ = ∏ j, ∏ q ∈ (Finset.univ : Finset (Fin k)) with id q = j,
          (inner ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0) (x (id q))) ^ (w q 0) := by
      apply Finset.prod_congr rfl
      intro j _hj
      apply Finset.prod_congr rfl
      intro q hq
      rw [(Finset.mem_filter.mp hq).2]
    _ = ∏ q ∈ (Finset.univ : Finset (Fin k)),
          (inner ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0) (x (id q))) ^ (w q 0) :=
      Finset.prod_fiberwise Finset.univ id
        (fun q => (inner ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0) (x (id q))) ^ (w q 0))

/-- Pullback of the original diagram to the production plain carrier. -/
theorem parametricIntegrand_plainBrownian_one_comp {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) (w : Fin k → Fin 1 → ℕ)
    (x : Fin k → (Fin 1 → ℝ)) :
    parametricIntegrand G plainBrownianStoppedKernel
        (fun i => coordinateMonomial (w i)) 1 x =
      spatialIntegrand G (euclidResolventKernel 1) (euclidMonomial w) (toEuclideanTree x) := by
  simp only [parametricIntegrand, spatialIntegrand, plainBrownianStoppedKernel,
    brownianStoppedKernel_one, euclidResolventKernel, euclidEdgeDiff_apply,
    euclidMonomial_eq_coordinateMonomial]

/-- The exact `hF_int` premise for the one-dimensional Brownian recurrence. -/
theorem integrable_parametricIntegrand_plainBrownian_one {k : ℕ}
    {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree) (w : Fin k → Fin 1 → ℕ) :
    Integrable (parametricIntegrand G plainBrownianStoppedKernel
      (fun i => coordinateMonomial (w i)) 1) (piLebesgue 1 k) := by
  exact integrable_plain_of_euclidean (integrable_euclidBrownian_spatialIntegrand hG w)
    (parametricIntegrand_plainBrownian_one_comp G w)

/-- Every unit-cutoff derivative replacement is integrable on the Euclidean carrier. -/
theorem integrable_two_mul_euclidBrownian_replacedIntegrand {k : ℕ}
    {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree) (w : Fin k → Fin 1 → ℕ)
    {e : Fin (k + 1) × Fin (k + 1)} (he : e ∈ orderedEdges G) :
    Integrable (fun y => 2 * replacedIntegrand G (euclidResolventKernel 1)
      (euclidGammaKernel 1) (euclidMonomial w) e y)
      (Measure.pi (fun _ : Fin k => (volume : Measure (EuclideanSpace ℝ (Fin 1))))) := by
  have h := integrable_replacedIntegrand_of_mgf_prod (E := EuclideanSpace ℝ (Fin 1))
    hG (measurable_euclidResolventKernel _) (euclidResolventKernel_nonneg _)
    (measurable_euclidGammaKernel _) (euclidGammaKernel_nonneg _)
    brownianMajorantDomain brownianMajorantDomain_mem_nhds
    (fun u hu => integrable_exp_inner_euclidResolvent (a := 1) (by norm_num) (by
      have hu' := hu
      simp only [brownianMajorantDomain, Set.mem_ofPred_eq] at hu'
      linarith))
    (fun u hu => integrable_exp_inner_euclidGamma (a := 1) (by norm_num) (by
      have hu' := hu
      simp only [brownianMajorantDomain, Set.mem_ofPred_eq] at hu'
      linarith))
    he (Finset.univ : Finset (Fin k)) id
    (fun _ => EuclideanSpace.basisFun (Fin 1) ℝ 0) (fun i => w i 0)
  rw [euclidMonomial_eq_vertex w] at h
  exact h.const_mul 2

/-- Pullback of a derivative-replaced diagram to the production plain carrier. -/
theorem parametricReplacedIntegrand_plainBrownian_one_comp {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) (w : Fin k → Fin 1 → ℕ)
    (e : Fin (k + 1) × Fin (k + 1)) (x : Fin k → (Fin 1 → ℝ)) :
    parametricReplacedIntegrand G plainBrownianStoppedKernel plainBrownianStoppedKernelSlope
        (fun i => coordinateMonomial (w i)) e 1 x =
      2 * replacedIntegrand G (euclidResolventKernel 1) (euclidGammaKernel 1)
        (euclidMonomial w) e (toEuclideanTree x) := by
  simp only [parametricReplacedIntegrand, replacedIntegrand, plainBrownianStoppedKernel,
    plainBrownianStoppedKernelSlope, brownianStoppedKernel_one, brownianStoppedKernelSlope_one,
    euclidResolventKernel, euclidGammaKernel, euclidEdgeDiff_apply,
    euclidMonomial_eq_coordinateMonomial, realGammaTwoGaussianDensityAt,
    realGammaTwoGaussianDensity, one_mul]
  ring

/-- The exact `hR_int` premise for the one-dimensional Brownian recurrence. -/
theorem integrable_parametricReplacedIntegrand_plainBrownian_one {k : ℕ}
    {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree) (w : Fin k → Fin 1 → ℕ)
    {e : Fin (k + 1) × Fin (k + 1)} (he : e ∈ orderedEdges G) :
    Integrable (parametricReplacedIntegrand G plainBrownianStoppedKernel
      plainBrownianStoppedKernelSlope (fun i => coordinateMonomial (w i)) e 1)
      (piLebesgue 1 k) := by
  exact integrable_plain_of_euclidean
    (integrable_two_mul_euclidBrownian_replacedIntegrand hG w he)
    (parametricReplacedIntegrand_plainBrownian_one_comp G w e)

/-- The plain-carrier parametric integrands are measurable at every cutoff. -/
theorem measurable_parametricIntegrand_plainBrownian {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) (w : Fin k → Fin 1 → ℕ) (t : ℝ) :
    Measurable (parametricIntegrand G plainBrownianStoppedKernel
      (fun i => coordinateMonomial (w i)) t) := by
  have hroot (i : Fin (k + 1)) : Measurable (fun x : Fin k → (Fin 1 → ℝ) => rootExtend x i) := by
    induction i using Fin.cases with
    | zero => exact measurable_const
    | succ j => exact measurable_pi_apply j
  have hed (e : Fin (k + 1) × Fin (k + 1)) :
      Measurable (fun x : Fin k → (Fin 1 → ℝ) => rootExtend x e.1 - rootExtend x e.2) :=
    (hroot e.1).sub (hroot e.2)
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro e _he
    exact (measurable_realBrownianResolventDensity _).comp
      ((measurable_pi_apply 0).comp (hed e))
  · apply Finset.measurable_prod
    intro i _hi
    exact (by
      unfold coordinateMonomial
      fun_prop : Measurable (coordinateMonomial (w i))).comp (measurable_pi_apply i)

/-- The product-form dominant is exactly the pullback of the Euclidean dominant. -/
theorem brownianDominantProd_eq_comp {k : ℕ} (G : SimpleGraph (Fin (k + 1)))
    (w : Fin k → Fin 1 → ℕ) (x : Fin k → (Fin 1 → ℝ)) :
    brownianDominantProd G w x = brownianDominantEuclid G w (toEuclideanTree x) := by
  unfold brownianDominantProd brownianDominantEuclid
  congr 1
  apply Finset.sum_congr rfl
  intro e _he
  simp only [replacedIntegrand, euclidResolventKernel, euclidGammaKernel,
    euclidEdgeDiff_apply, euclidMonomial_eq_coordinateMonomial, norm_mul, norm_prod,
    Real.norm_of_nonneg (realGammaTwoGaussianDensityAt_nonneg _ _),
    Real.norm_of_nonneg (realBrownianResolventDensity_nonneg _)]

/-- Integrability of the exact dominant on `piLebesgue`. -/
theorem integrable_brownianDominantProd {k : ℕ} {G : SimpleGraph (Fin (k + 1))}
    (hG : G.IsTree) (w : Fin k → Fin 1 → ℕ) :
    Integrable (brownianDominantProd G w) (piLebesgue 1 k) := by
  exact integrable_plain_of_euclidean (integrable_brownianDominantEuclid hG w)
    (brownianDominantProd_eq_comp G w)

/-- Uniform domination of the sum over all ordered edge replacements. -/
theorem norm_sum_parametricReplacedIntegrand_plainBrownian_le {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) (w : Fin k → Fin 1 → ℕ) {t : ℝ}
    (ht : t ∈ brownianCutoffNhd) (x : Fin k → (Fin 1 → ℝ)) :
    ‖∑ e ∈ orderedEdges G, parametricReplacedIntegrand G plainBrownianStoppedKernel
      plainBrownianStoppedKernelSlope (fun i => coordinateMonomial (w i)) e t x‖ ≤
        brownianDominantProd G w x := by
  calc
    _ ≤ ∑ e ∈ orderedEdges G, ‖parametricReplacedIntegrand G plainBrownianStoppedKernel
        plainBrownianStoppedKernelSlope (fun i => coordinateMonomial (w i)) e t x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ e ∈ orderedEdges G, (128 / 27 : ℝ) *
        (realGammaTwoGaussianDensityAt (16 / 25) ((rootExtend x e.1 - rootExtend x e.2) 0) *
          (∏ e' ∈ (orderedEdges G).erase e,
            realBrownianResolventDensity (16 / 25)
              ((rootExtend x e'.1 - rootExtend x e'.2) 0)) *
          ∏ i, ‖coordinateMonomial (w i) (x i)‖) := by
      apply Finset.sum_le_sum
      intro e _he
      exact norm_parametricReplacedIntegrand_le G w ht x e
    _ = brownianDominantProd G w x := by
      rw [brownianDominantProd, Finset.mul_sum]

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

/-- The isotropic Euclidean stopped density in one coordinate is the explicit real
stopped heat density. -/
theorem realEuclideanBrownianResolventDensity_toLp_fin_one
    (a : ℝ) (x : Fin 1 → ℝ) :
    realEuclideanBrownianResolventDensity a (toLp 2 x) =
      realBrownianResolventDensity a (x 0) := by
  simp [realEuclideanBrownianResolventDensity, realBrownianResolventDensity,
    euclideanGaussianPDFReal, piGaussianPDFReal]

/-- Exact Brownian heat/resolvent scaling on the production one-coordinate carrier. -/
theorem plainBrownianStoppedKernel_scaling {lam : ℝ} (hlam : 0 < lam)
    (z : Fin 1 → ℝ) :
    realBrownianResolventDensity 1 (z 0) =
      lam ^ ((1 : ℝ) - 2) * plainBrownianStoppedKernel lam (lam • z) := by
  have h := realEuclideanBrownianResolventDensity_scaling (ι := Fin 1) hlam (toLp 2 z)
  rw [← WithLp.toLp_smul] at h
  rw [realEuclideanBrownianResolventDensity_toLp_fin_one,
    realEuclideanBrownianResolventDensity_toLp_fin_one] at h
  simpa only [Fintype.card_fin, Nat.cast_one, plainBrownianStoppedKernel,
    brownianStoppedKernel, Pi.smul_apply, smul_eq_mul] using h

/-- The ordinary tree scaling input, with no process-level hypothesis left: it is
proved from the actual Gaussian heat-density scaling. -/
theorem spatialIntegral_plainBrownian_scaling {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) (hG : G.IsTree)
    (w : Fin k → Fin 1 → ℕ) (p : ℕ) (hp : ∑ i, monomialDegree (w i) = p)
    {lam : ℝ} (hlam : 0 < lam) :
    spatialIntegral G (fun z => realBrownianResolventDensity 1 (z 0))
        (fun i => coordinateMonomial (w i)) (piLebesgue 1 k) =
      lam ^ (-((p : ℝ) + 2 * (k : ℝ))) *
        parametricIntegral G plainBrownianStoppedKernel
          (fun i => coordinateMonomial (w i)) (piLebesgue 1 k) lam := by
  have h := spatialIntegral_eq_scaled_parametricIntegral_of_kernel_scaling
    G hG (fun z => realBrownianResolventDensity 1 (z 0)) plainBrownianStoppedKernel
    w p hp 2 lam hlam (fun z => by
      simpa using plainBrownianStoppedKernel_scaling hlam z)
  simpa only [sub_eq_add_neg, neg_add] using h

/-- Unit-cutoff identification of the Brownian kernel. -/
theorem plainBrownianStoppedKernel_one_eq :
    plainBrownianStoppedKernel 1 = fun z => realBrownianResolventDensity 1 (z 0) := by
  funext z
  exact brownianStoppedKernel_one (z 0)

/-- Unit-cutoff derivative identification with the exact factor two. -/
theorem plainBrownianStoppedKernelSlope_one_eq :
    plainBrownianStoppedKernelSlope 1 =
      fun z => 2 * realGammaTwoGaussianDensity (z 0) := by
  funext z
  exact brownianStoppedKernelSlope_one (z 0)

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

/-- The plain stopped Brownian kernel has its literal cutoff derivative at every
positive cutoff. -/
theorem hasDerivAt_plainBrownianStoppedKernel {t : ℝ} (ht : 0 < t) (z : Fin 1 → ℝ) :
    HasDerivAt (fun u => plainBrownianStoppedKernel u z)
      (plainBrownianStoppedKernelSlope t z) t := by
  exact hasDerivAt_brownianStoppedKernel t ht (z 0)

/-- Differentiation of the complete spatial tree integral at cutoff one.  The
pointwise kernel derivative is needed only on the positive cutoff neighbourhood,
not at nonpositive totalized parameters. -/
theorem hasDerivAt_parametricIntegral_plainBrownian {k : ℕ}
    {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree) (w : Fin k → Fin 1 → ℕ) :
    HasDerivAt (parametricIntegral G plainBrownianStoppedKernel
      (fun i => coordinateMonomial (w i)) (piLebesgue 1 k))
      (∑ e ∈ orderedEdges G, ∫ x, parametricReplacedIntegrand G
        plainBrownianStoppedKernel plainBrownianStoppedKernelSlope
        (fun i => coordinateMonomial (w i)) e 1 x ∂piLebesgue 1 k) 1 := by
  classical
  have hF_meas : ∀ᶠ t in 𝓝 (1 : ℝ), AEStronglyMeasurable
      (parametricIntegrand G plainBrownianStoppedKernel
        (fun i => coordinateMonomial (w i)) t) (piLebesgue 1 k) := by
    filter_upwards [] with t
    exact (measurable_parametricIntegrand_plainBrownian G w t).aestronglyMeasurable
  have hR_int : ∀ e ∈ orderedEdges G,
      Integrable (parametricReplacedIntegrand G plainBrownianStoppedKernel
        plainBrownianStoppedKernelSlope (fun i => coordinateMonomial (w i)) e 1)
        (piLebesgue 1 k) := fun _e he =>
    integrable_parametricReplacedIntegrand_plainBrownian_one hG w he
  have hR_meas : AEStronglyMeasurable
      (fun x => ∑ e ∈ orderedEdges G, parametricReplacedIntegrand G
        plainBrownianStoppedKernel plainBrownianStoppedKernelSlope
        (fun i => coordinateMonomial (w i)) e 1 x) (piLebesgue 1 k) := by
    simpa only [Finset.sum_apply] using
      (integrable_finsetSum (μ := piLebesgue 1 k) (orderedEdges G) hR_int).aestronglyMeasurable
  have hdiff : ∀ᵐ x ∂piLebesgue 1 k, ∀ t ∈ brownianCutoffNhd,
      HasDerivAt (fun u => parametricIntegrand G plainBrownianStoppedKernel
        (fun i => coordinateMonomial (w i)) u x)
        (∑ e ∈ orderedEdges G, parametricReplacedIntegrand G
          plainBrownianStoppedKernel plainBrownianStoppedKernelSlope
          (fun i => coordinateMonomial (w i)) e t x) t := by
    exact ae_of_all _ fun x t ht =>
      hasDerivAt_parametricIntegrand G plainBrownianStoppedKernel
        plainBrownianStoppedKernelSlope (fun i => coordinateMonomial (w i)) t x
        (fun z => hasDerivAt_plainBrownianStoppedKernel
          (lt_trans (by norm_num) ht.1) z)
  have hbound : ∀ᵐ x ∂piLebesgue 1 k, ∀ t ∈ brownianCutoffNhd,
      ‖∑ e ∈ orderedEdges G, parametricReplacedIntegrand G
        plainBrownianStoppedKernel plainBrownianStoppedKernelSlope
        (fun i => coordinateMonomial (w i)) e t x‖ ≤ brownianDominantProd G w x := by
    exact ae_of_all _ fun x t ht =>
      norm_sum_parametricReplacedIntegrand_plainBrownian_le G w ht x
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => parametricIntegrand G plainBrownianStoppedKernel
      (fun i => coordinateMonomial (w i)) t x)
    (F' := fun t x => ∑ e ∈ orderedEdges G, parametricReplacedIntegrand G
      plainBrownianStoppedKernel plainBrownianStoppedKernelSlope
      (fun i => coordinateMonomial (w i)) e t x)
    brownianCutoffNhd_mem_nhds hF_meas
    (integrable_parametricIntegrand_plainBrownian_one hG w) hR_meas hbound
    (integrable_brownianDominantProd hG w) hdiff).2
  have hsum := MeasureTheory.integral_finsetSum (μ := piLebesgue 1 k)
    (orderedEdges G) hR_int
  rw [hsum] at h
  exact h

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

/-- **One-dimensional Brownian I.5.38 recurrence.**  Every finite ordered tree and
every finite family of coordinate monomials is included.  The replacement is the
explicit Gamma(2,1)-timed stopped heat density, proved below to be the real
self-convolution of the unit stopped Brownian kernel. -/
theorem brownian_tree_recurrence_gammaTwo {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) (hG : G.IsTree)
    (w : Fin k → Fin 1 → ℕ) (p : ℕ) (hp : ∑ i, monomialDegree (w i) = p) :
    ((p : ℝ) + 2 * (k : ℝ)) *
        spatialIntegral G (fun z => realBrownianResolventDensity 1 (z 0))
          (fun i => coordinateMonomial (w i)) (piLebesgue 1 k) =
      2 * ∑ e ∈ orderedEdges G,
        replacedIntegral G (fun z => realBrownianResolventDensity 1 (z 0))
          (fun z => realGammaTwoGaussianDensity (z 0))
          (fun i => coordinateMonomial (w i)) (piLebesgue 1 k) e := by
  classical
  have hderiv := hasDerivAt_parametricIntegral_plainBrownian hG w
  have hedge (e : Fin (k + 1) × Fin (k + 1)) :
      (∫ x, parametricReplacedIntegrand G plainBrownianStoppedKernel
        plainBrownianStoppedKernelSlope (fun i => coordinateMonomial (w i)) e 1 x
        ∂piLebesgue 1 k) =
      2 * replacedIntegral G (fun z => realBrownianResolventDensity 1 (z 0))
        (fun z => realGammaTwoGaussianDensity (z 0))
        (fun i => coordinateMonomial (w i)) (piLebesgue 1 k) e :=
    parametricReplacedIntegral_one_eq G plainBrownianStoppedKernel
      plainBrownianStoppedKernelSlope (fun z => realBrownianResolventDensity 1 (z 0))
      (fun z => realGammaTwoGaussianDensity (z 0)) (fun i => coordinateMonomial (w i))
      (piLebesgue 1 k) e 2 plainBrownianStoppedKernel_one_eq
      plainBrownianStoppedKernelSlope_one_eq
  have hsum : (∑ e ∈ orderedEdges G,
      ∫ x, parametricReplacedIntegrand G plainBrownianStoppedKernel
        plainBrownianStoppedKernelSlope (fun i => coordinateMonomial (w i)) e 1 x
        ∂piLebesgue 1 k) =
      2 * ∑ e ∈ orderedEdges G,
        replacedIntegral G (fun z => realBrownianResolventDensity 1 (z 0))
          (fun z => realGammaTwoGaussianDensity (z 0))
          (fun i => coordinateMonomial (w i)) (piLebesgue 1 k) e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _he => hedge e
  rw [hsum] at hderiv
  have hone' := parametricIntegral_one_eq_spatialIntegral G plainBrownianStoppedKernel
    (fun z => realBrownianResolventDensity 1 (z 0))
    (fun i => coordinateMonomial (w i)) (piLebesgue 1 k)
    plainBrownianStoppedKernel_one_eq
  have hscale : ∀ lam : ℝ, 0 < lam →
      spatialIntegral G (fun z => realBrownianResolventDensity 1 (z 0))
          (fun i => coordinateMonomial (w i)) (piLebesgue 1 k) =
        lam ^ (-((p : ℝ) + 2 * (k : ℝ))) *
          parametricIntegral G plainBrownianStoppedKernel
            (fun i => coordinateMonomial (w i)) (piLebesgue 1 k) lam := by
    intro lam hlam
    exact spatialIntegral_plainBrownian_scaling G hG w p hp hlam
  rw [← hone'] at hscale
  rw [← hone']
  exact recurrence_of_scaled_constant
    (parametricIntegral G plainBrownianStoppedKernel
      (fun i => coordinateMonomial (w i)) (piLebesgue 1 k)) _ _ hderiv hscale

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

/-- The Gamma(2,1)-timed heat density is the real self-convolution of the
unit-rate stopped Brownian resolvent density. -/
theorem realBrownianResolventDensity_self_conv (x : ℝ) :
    conv volume (realBrownianResolventDensity 1) (realBrownianResolventDensity 1) x =
      realGammaTwoGaussianDensity x := by
  let κ : ℝ → ℝ := realBrownianResolventDensity 1
  let ρ : ℝ → ℝ≥0∞ := gaussianTimeMixtureDensity (brownianResolventTime 1)
  have hκ0 : ∀ y, 0 ≤ κ y := fun y => realBrownianResolventDensity_nonneg y
  have hκm : Measurable κ := measurable_realBrownianResolventDensity 1
  have hof (y : ℝ) : ENNReal.ofReal (κ y) = ρ y :=
    ofReal_realBrownianResolventDensity (by norm_num) y
  have hmeas : AEMeasurable
      (fun y => ENNReal.ofReal (κ (x - y) * κ y)) volume := by
    exact ((hκm.comp (measurable_const.sub measurable_id)).mul hκm).ennreal_ofReal.aemeasurable
  have hfin : ∀ᵐ y ∂volume, ENNReal.ofReal (κ (x - y) * κ y) < ∞ :=
    ae_of_all _ fun _y => ENNReal.ofReal_lt_top
  unfold conv
  calc
    (∫ y, realBrownianResolventDensity 1 (x - y) *
        realBrownianResolventDensity 1 y ∂volume) =
        ∫ y, (ENNReal.ofReal (κ (x - y) * κ y)).toReal ∂volume := by
      apply integral_congr_ae
      exact ae_of_all _ fun y =>
        (ENNReal.toReal_ofReal (mul_nonneg (hκ0 _) (hκ0 _))).symm
    _ = (∫⁻ y, ENNReal.ofReal (κ (x - y) * κ y) ∂volume).toReal :=
      integral_toReal hmeas hfin
    _ = (MeasureTheory.lconvolution ρ ρ volume x).toReal := by
      congr 1
      rw [lconvolution_def]
      apply lintegral_congr
      intro y
      rw [ENNReal.ofReal_mul (hκ0 _), hof, hof]
      rw [show x - y = -y + x by ring, mul_comm]
    _ = realGammaTwoGaussianDensity x := by
      exact (realGammaTwoGaussianDensity_eq_toReal_lconvolution x).symm

/-- Evaluation of the unique coordinate preserves one-dimensional Lebesgue measure. -/
theorem measurePreserving_plainCoord :
    MeasurePreserving (fun z : Fin 1 → ℝ => z 0) volume volume := by
  have hfun : (fun x : Fin 1 → ℝ => x 0) =
      ⇑(MeasurableEquiv.funUnique (Fin 1) ℝ) := by
    funext x
    rw [MeasurableEquiv.funUnique_apply]
    rfl
  refine ⟨by fun_prop, ?_⟩
  change Measure.map (fun x : Fin 1 → ℝ => x 0) volume = volume
  rw [hfun]
  exact (volume_preserving_funUnique (Fin 1) ℝ).map_eq

/-- The literal `TreeRecurrence.conv` on the production one-coordinate carrier
is therefore also the Gamma(2,1)-timed kernel. -/
theorem plainBrownianResolventDensity_self_conv (z : Fin 1 → ℝ) :
    conv volume (fun y : Fin 1 → ℝ => realBrownianResolventDensity 1 (y 0))
      (fun y : Fin 1 → ℝ => realBrownianResolventDensity 1 (y 0)) z =
      realGammaTwoGaussianDensity (z 0) := by
  let g : ℝ → ℝ := fun u => realBrownianResolventDensity 1 (z 0 - u) *
    realBrownianResolventDensity 1 u
  have hgm : Measurable g := by
    exact ((measurable_realBrownianResolventDensity 1).comp
      (measurable_const.sub measurable_id)).mul (measurable_realBrownianResolventDensity 1)
  unfold conv
  calc
    (∫ y : Fin 1 → ℝ, realBrownianResolventDensity 1 ((z - y) 0) *
        realBrownianResolventDensity 1 (y 0) ∂volume) = ∫ y : Fin 1 → ℝ, g (y 0) := by
      rfl
    _ = ∫ u : ℝ, g u ∂volume := by
      rw [← measurePreserving_plainCoord.map_eq, integral_map]
      · exact Measurable.aemeasurable (by fun_prop)
      · rw [measurePreserving_plainCoord.map_eq]
        exact hgm.aestronglyMeasurable
    _ = realGammaTwoGaussianDensity (z 0) := realBrownianResolventDensity_self_conv (z 0)

/-- The replacement in the source's (I.5.38), as a function equality on the
actual production carrier. -/
theorem plainBrownianStoppedKernelSlope_one_eq_conv :
    plainBrownianStoppedKernelSlope 1 = fun z =>
      2 * conv volume (fun y : Fin 1 → ℝ => realBrownianResolventDensity 1 (y 0))
        (fun y : Fin 1 → ℝ => realBrownianResolventDensity 1 (y 0)) z := by
  funext z
  rw [plainBrownianResolventDensity_self_conv]
  exact congrFun plainBrownianStoppedKernelSlope_one_eq z

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

/-- **Source-shaped one-dimensional Brownian case of Proposition I.5.30,
display (I.5.38).**  The kernel and its replacement are the actual stopped heat
density and its real self-convolution.  There are no scaling, differentiability,
integrability, dominant, or recurrence assumptions in the statement. -/
theorem brownian_tree_recurrence {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) (hG : G.IsTree)
    (w : Fin k → Fin 1 → ℕ) (p : ℕ) (hp : ∑ i, monomialDegree (w i) = p) :
    ((p : ℝ) + 2 * (k : ℝ)) *
        spatialIntegral G (fun z => realBrownianResolventDensity 1 (z 0))
          (fun i => coordinateMonomial (w i)) (piLebesgue 1 k) =
      2 * ∑ e ∈ orderedEdges G,
        replacedIntegral G (fun z => realBrownianResolventDensity 1 (z 0))
          (conv volume (fun z : Fin 1 → ℝ => realBrownianResolventDensity 1 (z 0))
            (fun z : Fin 1 → ℝ => realBrownianResolventDensity 1 (z 0)))
          (fun i => coordinateMonomial (w i)) (piLebesgue 1 k) e := by
  simpa only [← plainBrownianResolventDensity_self_conv] using
    brownian_tree_recurrence_gammaTwo G hG w p hp

end PercLib.CriticalLRP.LevyAnalysis

end
