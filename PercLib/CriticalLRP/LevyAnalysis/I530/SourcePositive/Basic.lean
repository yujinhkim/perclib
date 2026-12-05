/-
Integrated from member packet `smx9hs04l/m3` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I535.Source
public import PercLib.CriticalLRP.LevyAnalysis.I530.StableTreeRecurrence.Basic

/-!
# Positive-cutoff analysis for the arbitrary-source stable stopped law

This module works with the literal `sourceModelPiOne` on the Euclidean Fourier
carrier.  The cutoff is the source radius, not a Euclidean or ellipsoidal
substitute.  The first results establish its coercive support bound, finite
second moment, and exponential integrability used for genuine stopped-law
Laplace differentiation.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology Pointwise BigOperators RealInnerProductSpace

namespace PercLib.CriticalLRP.LevyAnalysis.I530.SourcePositive

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis

variable (M : SourceModelData) [Nonempty (Fin M.d)]

/-- The literal source cutoff measure is supported inside its source-radius
unit ball.  In particular the ambient carrier is only a coordinate carrier;
no Euclidean-ball cutoff has been inserted. -/
theorem ae_sourceModelPiOne_radius_lt_one :
    ∀ᵐ x ∂(sourceModelPiOne M), sourceModelRadius M x < 1 := by
  change ∀ᵐ x ∂(volume.withDensity
    (sourceNormPiOneDensity (sourceModelRadius M) M.α)),
    sourceModelRadius M x < 1
  rw [ae_withDensity_iff
    (measurable_sourceNormPiOneDensity (sourceModelRadius_continuous M) M.α)]
  filter_upwards with x
  intro hx
  by_contra hlt
  have hx1 : 1 ≤ sourceModelRadius M x := le_of_not_gt hlt
  apply hx
  unfold sourceNormPiOneDensity
  have hs : ∀ s : ℝ, ¬ (sourceModelRadius M x < s ∧ s ≤ 1) := by
    intro s hs
    exact (not_lt_of_ge hx1) (lt_of_lt_of_le hs.1 hs.2)
  simp [hs]

/-- A compact ambient-norm bound on the support of the source cutoff measure. -/
theorem exists_sourceModelPiOne_norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂(sourceModelPiOne M), ‖x‖ ≤ C := by
  obtain ⟨m, hm, hmle⟩ := exists_pos_mul_norm_le_sourceRadius
    (sourceModelRadius_zero M) (sourceModelRadius_continuous M)
    (fun _ hx => sourceModelRadius_pos M hx) (sourceModelRadius_hom M)
  refine ⟨m⁻¹, inv_pos.mpr hm, ?_⟩
  filter_upwards [ae_sourceModelPiOne_radius_lt_one M] with x hx
  have hmx : m * ‖x‖ < 1 := lt_of_le_of_lt (hmle x) hx
  have hn : ‖x‖ ≤ 1 / m := (le_div_iff₀ hm).2 (by simpa [mul_comm] using hmx.le)
  simpa [div_eq_inv_mul, mul_comm] using hn

/-- The source cutoff measure has no atom at zero. -/
theorem ae_sourceModelPiOne_ne_zero :
    ∀ᵐ x ∂(sourceModelPiOne M), x ≠ 0 := by
  exact (sourceNormPiOne_absolutelyContinuous volume (sourceModelRadius M) M.α).ae_le
    (ae_ne_zero volume)

/-- The source cutoff measure has a finite Euclidean second moment.  This is
the source-norm layer-cake identity, not an assumption about the stopped law. -/
theorem integrable_norm_sq_sourceModelPiOne (hα2 : M.α < 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin M.d) => ‖x‖ ^ 2)
      (sourceModelPiOne M) := by
  have hnonneg : 0 ≤ᵐ[sourceModelPiOne M]
      (fun x : EuclideanSpace ℝ (Fin M.d) => ‖x‖ ^ 2) :=
    ae_of_all _ fun _ => sq_nonneg _
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hnonneg).2 ?_⟩
  change (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2)
    ∂(sourceNormPiOne (sourceModelRadius M) M.α volume)) < ∞
  rw [lintegral_sourceNormPiOne_of_hom volume
    (sourceModelRadius_continuous M) (sourceModelRadius_hom M)
    (sourceModelRadius_nonneg M) (by fun_prop) M.hα hα2 (fun c hc x => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow,
        ← Real.rpow_natCast]
      norm_num)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr
    (lintegral_sourceNormBall_norm_sq_ne_top volume
      (sourceModelRadius_zero M) (sourceModelRadius_continuous M)
      (fun _ hx => sourceModelRadius_pos M hx) (sourceModelRadius_hom M)))


namespace CompactSupport

open PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- A Lévy measure with bounded support and finite second moment has all
local `cosh` moments. -/
theorem integrable_cosh_sub_one (Pi : Measure E) {C : ℝ}
    (hsupp : ∀ᵐ x ∂Pi, ‖x‖ ≤ C)
    (hnorm : Integrable (fun x : E => ‖x‖ ^ 2) Pi) (u : E) :
    Integrable (fun x : E => Real.cosh (inner ℝ x u) - 1) Pi := by
  refine Integrable.mono'
    (hnorm.const_mul (‖u‖ ^ 2 * Real.exp (C * ‖u‖))) (by fun_prop) ?_
  filter_upwards [hsupp] with x hx
  have hinner : |inner ℝ x u| ≤ C * ‖u‖ := by
    calc
      |inner ℝ x u| ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm x u
      _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg u)
  have hsq : (inner ℝ x u) ^ 2 ≤ ‖x‖ ^ 2 * ‖u‖ ^ 2 := by
    have h := abs_real_inner_le_norm x u
    nlinarith [abs_nonneg (inner ℝ x u), norm_nonneg x, norm_nonneg u,
      sq_abs (inner ℝ x u)]
  have hnn : (0 : ℝ) ≤ Real.cosh (inner ℝ x u) - 1 := cosh_sub_one_nonneg' _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc
    Real.cosh (inner ℝ x u) - 1 ≤
        (inner ℝ x u) ^ 2 * Real.exp |inner ℝ x u| :=
      cosh_sub_one_le_sq_mul_exp _
    _ ≤ (‖x‖ ^ 2 * ‖u‖ ^ 2) * Real.exp (C * ‖u‖) :=
      mul_le_mul hsq (Real.exp_le_exp.mpr hinner) (Real.exp_pos _).le (by positivity)
    _ = ‖u‖ ^ 2 * Real.exp (C * ‖u‖) * ‖x‖ ^ 2 := by ring

/-- Continuity along rays of the `cosh` exponent for a compactly supported
Lévy measure. -/
theorem tendsto_integral_cosh_line (Pi : Measure E) {C : ℝ}
    (hsupp : ∀ᵐ x ∂Pi, ‖x‖ ≤ C)
    (hnorm : Integrable (fun x : E => ‖x‖ ^ 2) Pi) (u : E) :
    Tendsto (fun s : ℝ => ∫ x, (Real.cosh (s * inner ℝ x u) - 1) ∂Pi)
      (𝓝 1) (𝓝 (∫ x, (Real.cosh (inner ℝ x u) - 1) ∂Pi)) := by
  have hEq : (fun x : E => Real.cosh (inner ℝ x u) - 1) =
      fun x => Real.cosh (1 * inner ℝ x u) - 1 := by
    funext x
    rw [one_mul]
  rw [hEq]
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun x : E =>
      (4 * ‖u‖ ^ 2 * Real.exp (2 * C * ‖u‖)) * ‖x‖ ^ 2) ?_ ?_ ?_ ?_
  · filter_upwards with s
    exact (by fun_prop : AEStronglyMeasurable
      (fun x : E => Real.cosh (s * inner ℝ x u) - 1) Pi)
  · filter_upwards [Metric.ball_mem_nhds (1 : ℝ) one_pos] with s hs
    have hs2 : |s| ≤ 2 := by
      have h1 : |s - 1| < 1 := by simpa [Real.dist_eq] using hs
      rw [abs_lt] at h1
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2]
    filter_upwards [hsupp] with x hx
    have hinner : |inner ℝ x u| ≤ C * ‖u‖ := by
      calc
        |inner ℝ x u| ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm x u
        _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg u)
    have ht : |s * inner ℝ x u| ≤ 2 * (C * ‖u‖) := by
      rw [abs_mul]
      exact mul_le_mul hs2 hinner (abs_nonneg _) (by positivity)
    have h1 : Real.cosh (s * inner ℝ x u) - 1 ≤
        (s * inner ℝ x u) ^ 2 * Real.exp |s * inner ℝ x u| :=
      cosh_sub_one_le_sq_mul_exp _
    have h2 : Real.exp |s * inner ℝ x u| ≤ Real.exp (2 * C * ‖u‖) := by
      apply Real.exp_le_exp.mpr
      simpa only [mul_assoc] using ht
    have hinner_sq : (inner ℝ x u) ^ 2 ≤ ‖x‖ ^ 2 * ‖u‖ ^ 2 := by
      have h := abs_real_inner_le_norm x u
      have hsq : (inner ℝ x u) ^ 2 ≤ ‖x‖ ^ 2 * ‖u‖ ^ 2 := by
        calc
          (inner ℝ x u) ^ 2 = |inner ℝ x u| ^ 2 := (sq_abs _).symm
          _ ≤ (‖x‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
          _ = ‖x‖ ^ 2 * ‖u‖ ^ 2 := by ring
      exact hsq
    have hs' : s ^ 2 ≤ 4 := by nlinarith [abs_nonneg s, sq_abs s]
    have h3 : (s * inner ℝ x u) ^ 2 ≤
        4 * ‖x‖ ^ 2 * ‖u‖ ^ 2 := by
      rw [mul_pow]
      have hc : 0 ≤ ‖x‖ ^ 2 * ‖u‖ ^ 2 := by positivity
      calc
        s ^ 2 * (inner ℝ x u) ^ 2 ≤ s ^ 2 * (‖x‖ ^ 2 * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hinner_sq (sq_nonneg s)
        _ ≤ 4 * (‖x‖ ^ 2 * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hs' hc
        _ = 4 * ‖x‖ ^ 2 * ‖u‖ ^ 2 := by ring
    have hnn : (0 : ℝ) ≤ Real.cosh (s * inner ℝ x u) - 1 :=
      cosh_sub_one_nonneg' _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc
      Real.cosh (s * inner ℝ x u) - 1 ≤
          (s * inner ℝ x u) ^ 2 * Real.exp |s * inner ℝ x u| := h1
      _ ≤ (4 * ‖x‖ ^ 2 * ‖u‖ ^ 2) * Real.exp (2 * C * ‖u‖) :=
        mul_le_mul h3 h2 (Real.exp_pos _).le (by positivity)
      _ = (4 * ‖u‖ ^ 2 * Real.exp (2 * C * ‖u‖)) * ‖x‖ ^ 2 := by ring
  · exact hnorm.const_mul _
  · filter_upwards with x
    exact (by fun_prop : Continuous fun s : ℝ =>
      Real.cosh (s * inner ℝ x u) - 1).tendsto 1

/-- The `cosh` exponent is its ordinary integral whenever the latter is
integrable. -/
theorem levyCoshPsi_eq_integral (Pi : Measure E) (u : E)
    (h : Integrable (fun x : E => Real.cosh (inner ℝ x u) - 1) Pi) :
    levyCoshPsi Pi u = ∫ x, (Real.cosh (inner ℝ x u) - 1) ∂Pi := by
  rw [levyCoshPsi, levyCoshExp_eq_ofReal_integral _ _ h,
    ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => cosh_sub_one_nonneg' _


/-- The exponent of a truncation is the ordinary truncated integral. -/
theorem levyCoshPsi_truncSet_eq_integral (Pi : Measure E) (n : ℕ) (u : E)
    (h : Integrable (fun x : E => Real.cosh (inner ℝ x u) - 1) Pi) :
    levyCoshPsi (Pi.restrict (truncSet n)) u =
      ∫ x, (Real.cosh (inner ℝ x u) - 1) ∂(Pi.restrict (truncSet n)) :=
  levyCoshPsi_eq_integral _ _ h.integrableOn

/-- Truncation decreases the nonnegative `cosh` exponent. -/
theorem levyCoshPsi_truncSet_le (Pi : Measure E) (n : ℕ) (u : E)
    (h : Integrable (fun x : E => Real.cosh (inner ℝ x u) - 1) Pi) :
    levyCoshPsi (Pi.restrict (truncSet n)) u ≤ levyCoshPsi Pi u := by
  rw [levyCoshPsi_truncSet_eq_integral Pi n u h, levyCoshPsi_eq_integral Pi u h]
  exact integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ fun x => cosh_sub_one_nonneg' _) h

/-- The real `cosh` exponents of the standard finite truncations converge to
the exponent of the full non-atomic measure. -/
theorem tendsto_levyCoshPsi_truncSet (Pi : Measure E)
    (hzero : ∀ᵐ x ∂Pi, x ≠ 0)
    (h : ∀ u : E, Integrable (fun x : E => Real.cosh (inner ℝ x u) - 1) Pi)
    (u : E) :
    Tendsto (fun n => levyCoshPsi (Pi.restrict (truncSet n)) u) atTop
      (𝓝 (levyCoshPsi Pi u)) := by
  have hmem : ∀ᵐ x ∂Pi, x ∈ ⋃ n, truncSet (E := E) n := by
    rw [iUnion_truncSet]
    filter_upwards [hzero] with x hx
    simpa using hx
  have hrestrict : Pi.restrict (⋃ n, truncSet (E := E) n) = Pi :=
    Measure.restrict_eq_self_of_ae_mem hmem
  have hset := tendsto_setIntegral_of_monotone (μ := Pi)
    (f := fun x : E => Real.cosh (inner ℝ x u) - 1)
    (fun n => measurableSet_truncSet n) monotone_truncSet (h u).integrableOn
  rw [hrestrict] at hset
  have heq (n : ℕ) : levyCoshPsi (Pi.restrict (truncSet n)) u =
      ∫ x in truncSet n, (Real.cosh (inner ℝ x u) - 1) ∂Pi :=
    levyCoshPsi_truncSet_eq_integral Pi n u (h u)
  rw [show (fun n => levyCoshPsi (Pi.restrict (truncSet n)) u) =
      (fun n => ∫ x in truncSet n, (Real.cosh (inner ℝ x u) - 1) ∂Pi) from
    funext heq, levyCoshPsi_eq_integral Pi u (h u)]
  exact hset


/-- If a compactly supported exponent is below one, it remains below one at
some strictly larger scale on the same ray. -/
theorem exists_gt_one_levyCoshPsi (Pi : Measure E) {C : ℝ}
    (hsupp : ∀ᵐ x ∂Pi, ‖x‖ ≤ C)
    (hnorm : Integrable (fun x : E => ‖x‖ ^ 2) Pi) (u : E)
    (hu : levyCoshPsi Pi u < 1) :
    ∃ p : ℝ, 1 < p ∧ levyCoshPsi Pi (p • u) < 1 := by
  have hcosh : ∀ w : E, Integrable (fun x : E => Real.cosh (inner ℝ x w) - 1) Pi :=
    fun w => integrable_cosh_sub_one Pi hsupp hnorm w
  have hsmul (w : E) (s : ℝ) : levyCoshPsi Pi (s • w) =
      ∫ x, (Real.cosh (s * inner ℝ x w) - 1) ∂Pi := by
    rw [levyCoshPsi_eq_integral Pi (s • w) (hcosh (s • w))]
    congr 1
    funext x
    simp only [inner_smul_right]
  have htend : Tendsto (fun s : ℝ => levyCoshPsi Pi (s • u))
      (𝓝 1) (𝓝 (levyCoshPsi Pi u)) := by
    rw [show (fun s : ℝ => levyCoshPsi Pi (s • u)) =
        (fun s => ∫ x, (Real.cosh (s * inner ℝ x u) - 1) ∂Pi) from
      funext (hsmul u)]
    rw [levyCoshPsi_eq_integral Pi u (hcosh u)]
    exact tendsto_integral_cosh_line Pi hsupp hnorm u
  have hev : ∀ᶠ s : ℝ in 𝓝 1, levyCoshPsi Pi (s • u) < 1 :=
    htend.eventually (isOpen_Iio.mem_nhds hu)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨1 + ε / 2, by linarith, hball ?_⟩
  rw [Real.dist_eq,
    show (1 + ε / 2) - 1 = ε / 2 from by ring, abs_of_pos (by positivity)]
  linarith

end CompactSupport

end PercLib.CriticalLRP.LevyAnalysis.I530.SourcePositive
