/-
Integrated from member packet `smx9hs04l/m3` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I530.SourcePositive.Basic

/-!
# Stopped-law Laplace identity for compactly supported Lévy measures

The proof uses finite compound-geometric truncations and a uniform exponential
tail bound.  It does not identify the cutoff with a Euclidean ball.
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
open CompactSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Stopped-law Laplace identity for a compactly supported Lévy measure.**
If a probability law has the characteristic imaginary-frequency exponent of a
symmetric Lévy measure `Pi`, then on the positive `cosh` domain its genuine
real exponential moment is `(1 - levyCoshPsi Pi u)⁻¹`. -/
theorem integral_exp_of_charFun_levy_compactSupport (Pi : Measure E)
    (hPi : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Pi ≠ ∞)
    (hzero : ∀ᵐ x ∂Pi, x ≠ 0)
    (hsymm : Measure.map (fun x : E => -x) Pi = Pi) {C : ℝ}
    (hsupp : ∀ᵐ x ∂Pi, ‖x‖ ≤ C)
    (hnorm : Integrable (fun x : E => ‖x‖ ^ 2) Pi)
    (ν : ProbabilityMeasure E)
    (hν : ∀ u : E, charFun (ν : Measure E) u = ((1 + levyPsi Pi u : ℝ) : ℂ)⁻¹)
    (u : E) (hu : levyCoshPsi Pi u < 1) :
    ∫ x, Real.exp (inner ℝ x u) ∂(ν : Measure E) = (1 - levyCoshPsi Pi u)⁻¹ := by
  have hcosh : ∀ w : E, Integrable (fun x : E => Real.cosh (inner ℝ x w) - 1) Pi :=
    fun w => integrable_cosh_sub_one Pi hsupp hnorm w
  let rho : ℕ → Measure E := fun n => Pi.restrict (truncSet n)
  have hrhoFin (n : ℕ) : rho n Set.univ < ∞ := by
    dsimp [rho]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact lt_top_iff_ne_top.mpr (truncSet_ne_top Pi hPi n)
  let (n : ℕ) : IsFiniteMeasure (rho n) := ⟨hrhoFin n⟩
  have hrhoSymm (n : ℕ) : Measure.map (fun x : E => -x) (rho n) = rho n := by
    exact map_neg_restrict_of_invariant Pi hsymm (measurableSet_truncSet n)
      (truncSet_neg n)
  have hcoshN (n : ℕ) (w : E) :
      Integrable (fun x : E => Real.cosh (inner ℝ x w)) (rho n) := by
    have hadd := (hcosh w).integrableOn.add
      (integrable_const (1 : ℝ) (μ := rho n))
    exact hadd.congr (ae_of_all _ fun x => by dsimp [rho] at *; ring)
  have hpsi_int (n : ℕ) (w : E) : levyCoshPsi (rho n) w =
      ∫ x, (Real.cosh (inner ℝ x w) - 1) ∂(rho n) := by
    exact levyCoshPsi_truncSet_eq_integral Pi n w (hcosh w)
  have hpsi_le (n : ℕ) (w : E) : levyCoshPsi (rho n) w ≤ levyCoshPsi Pi w := by
    exact levyCoshPsi_truncSet_le Pi n w (hcosh w)
  have hpsi_tendsto (w : E) : Tendsto (fun n => levyCoshPsi (rho n) w) atTop
      (𝓝 (levyCoshPsi Pi w)) := by
    exact tendsto_levyCoshPsi_truncSet Pi hzero hcosh w
  let nu : ℕ → ProbabilityMeasure E := fun n =>
    ⟨expGeom (rho n), instIsProbabilityMeasureExpGeom (rho n)⟩
  have hnu_coe (n : ℕ) : (nu n : Measure E) = expGeom (rho n) := rfl
  have hweak0 : Tendsto nu atTop (𝓝 ν) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro w
    rw [hν w]
    have h1 (n : ℕ) : charFun ((nu n : Measure E)) w =
        ((1 + levyPsi (rho n) w : ℝ) : ℂ)⁻¹ := by
      exact charFun_expGeom (rho n) (hrhoSymm n) w
    simp_rw [h1]
    have ht : Tendsto (fun n => levyPsi (rho n) w) atTop (𝓝 (levyPsi Pi w)) := by
      simpa only [rho] using tendsto_levyPsi_trunc Pi hPi w
    have h2 : Tendsto (fun n => (1 + levyPsi (rho n) w : ℝ)) atTop
        (𝓝 (1 + levyPsi Pi w)) := tendsto_const_nhds.add ht
    have h3 : (1 + levyPsi Pi w : ℝ) ≠ 0 := by
      have := levyPsi_nonneg Pi w
      positivity
    have h4 := h2.inv₀ h3
    have h5 : Tendsto (fun n => (((1 + levyPsi (rho n) w : ℝ)⁻¹ : ℝ) : ℂ)) atTop
        (𝓝 (((1 + levyPsi Pi w : ℝ)⁻¹ : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto ((1 + levyPsi Pi w : ℝ)⁻¹)).comp h4
    simpa only [Complex.ofReal_inv] using h5
  set M : ℝ := (1 - levyCoshPsi (Pi) u)⁻¹ with hMdef
  obtain ⟨p, hp1, hppsi⟩ :=
    CompactSupport.exists_gt_one_levyCoshPsi Pi hsupp hnorm u hu
  set K : ℝ := (1 - levyCoshPsi (Pi) (p • u))⁻¹ with hK
  have hKden : 0 < 1 - levyCoshPsi (Pi) (p • u) := by linarith
  -- the exponent of each truncation is `< 1`
  have hψn : ∀ (n : ℕ) (w : E), levyCoshPsi (Pi) w < 1 →
      levyCoshPsi (rho n) w < 1 := fun n w hw =>
    lt_of_le_of_lt (hpsi_le n w) hw
  -- integrability of the exponential moments of the approximants
  have hIntExp : ∀ (n : ℕ) (w : E), levyCoshPsi (Pi) w < 1 →
      Integrable (fun x : E => Real.exp (inner ℝ x w)) (expGeom (rho n)) := by
    intro n w hw
    have : IsFiniteMeasure (rho n) := ⟨hrhoFin n⟩
    have hw' : ∫ x, (Real.cosh (inner ℝ x w) - 1) ∂(rho n) < 1 := by
      rw [← hpsi_int n w]
      exact hψn n w hw
    have hlin := lintegral_exp_expGeom (rho n) (hrhoSymm n) w
      (hcoshN n w) hw'
    refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Eventually.of_forall fun x => (Real.exp_pos _).le)).mp ?_
    rw [hlin]
    exact ENNReal.ofReal_ne_top
  -- the exact MGF of each approximant
  have hM : ∀ (n : ℕ) (w : E), levyCoshPsi (Pi) w < 1 →
      ∫ x, Real.exp (inner ℝ x w) ∂(expGeom (rho n))
        = (1 - levyCoshPsi (rho n) w)⁻¹ := by
    intro n w hw
    have : IsFiniteMeasure (rho n) := ⟨hrhoFin n⟩
    have hw' : ∫ x, (Real.cosh (inner ℝ x w) - 1) ∂(rho n) < 1 := by
      rw [← hpsi_int n w]
      exact hψn n w hw
    have h := integral_exp_expGeom (rho n) (hrhoSymm n) w
      (hcoshN n w) hw'
    rw [h, hpsi_int n w]
  -- the value at `p • u` is bounded
  have hMp : ∀ n, ∫ x, Real.exp (inner ℝ x (p • u)) ∂(expGeom (rho n)) ≤ K := by
    intro n
    rw [hM n (p • u) hppsi, hK]
    have h := hpsi_le n (p • u)
    simpa only [one_div] using one_div_le_one_div_of_le hKden (by linarith : (1 : ℝ)
      - levyCoshPsi (Pi) (p • u) ≤ 1 - levyCoshPsi (rho n) (p • u))
  -- the exponential tail bound
  have htail : ∀ (n : ℕ) (R : ℝ), 0 < R →
      ∫ x in {x : E | R < Real.exp (inner ℝ x u)}, Real.exp (inner ℝ x u)
        ∂(expGeom (rho n)) ≤ R ^ (-(p - 1)) * K := by
    intro n R hR
    have hint_u : Integrable (fun x : E => Real.exp (inner ℝ x u))
        (expGeom (rho n)) := hIntExp n u hu
    have hint_p : Integrable (fun x : E => Real.exp (inner ℝ x (p • u)))
        (expGeom (rho n)) := hIntExp n (p • u) hppsi
    have hmeas : MeasurableSet {x : E | R < Real.exp (inner ℝ x u)} :=
      measurableSet_lt measurable_const (by fun_prop)
    have hpoint : ∀ x ∈ {x : E | R < Real.exp (inner ℝ x u)},
        Real.exp (inner ℝ x u) ≤ R ^ (-(p - 1)) * Real.exp (inner ℝ x (p • u)) := by
      intro x hx
      have h1 : R ^ (p - 1) ≤ Real.exp (inner ℝ x u) ^ (p - 1) :=
        Real.rpow_le_rpow hR.le hx.le (by linarith)
      have h2 : Real.exp (inner ℝ x u) ^ (p - 1)
          = Real.exp ((p - 1) * (inner ℝ x u)) := by
        rw [← Real.exp_mul]
        ring_nf
      have h3 : Real.exp (inner ℝ x (p • u))
          = Real.exp ((p - 1) * (inner ℝ x u)) * Real.exp (inner ℝ x u) := by
        rw [inner_smul_right, show p * (inner ℝ x u)
          = (p - 1) * (inner ℝ x u) + (inner ℝ x u) from by ring, Real.exp_add]
      have h4 : R ^ (p - 1) * Real.exp (inner ℝ x u) ≤ Real.exp (inner ℝ x (p • u)) := by
        rw [h3]
        exact mul_le_mul_of_nonneg_right (h2 ▸ h1) (Real.exp_pos _).le
      have hRpow : (0 : ℝ) < R ^ (p - 1) := Real.rpow_pos_of_pos hR _
      calc Real.exp (inner ℝ x u)
          = (R ^ (p - 1))⁻¹ * (R ^ (p - 1) * Real.exp (inner ℝ x u)) := by field_simp
        _ ≤ (R ^ (p - 1))⁻¹ * Real.exp (inner ℝ x (p • u)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = R ^ (-(p - 1)) * Real.exp (inner ℝ x (p • u)) := by rw [Real.rpow_neg hR.le]
    calc ∫ x in {x : E | R < Real.exp (inner ℝ x u)}, Real.exp (inner ℝ x u)
          ∂(expGeom (rho n))
        = ∫ x, {x : E | R < Real.exp (inner ℝ x u)}.indicator
            (fun x => Real.exp (inner ℝ x u)) x ∂(expGeom (rho n)) :=
          (integral_indicator hmeas).symm
      _ ≤ R ^ (-(p - 1)) * K := by
          have hmono : ∫ x, {x : E | R < Real.exp (inner ℝ x u)}.indicator
              (fun x => Real.exp (inner ℝ x u)) x ∂(expGeom (rho n))
              ≤ R ^ (-(p - 1)) * ∫ x, Real.exp (inner ℝ x (p • u))
                ∂(expGeom (rho n)) := by
            rw [← integral_const_mul]
            refine integral_mono_ae (hint_u.indicator hmeas) (hint_p.const_mul _)
              (Eventually.of_forall fun x => ?_)
            by_cases hx : x ∈ {x : E | R < Real.exp (inner ℝ x u)}
            · rw [Set.indicator_of_mem hx]
              exact hpoint x hx
            · rw [Set.indicator_of_notMem hx]
              exact mul_nonneg (Real.rpow_nonneg hR.le _) (Real.exp_pos _).le
          calc _ ≤ R ^ (-(p - 1)) * ∫ x, Real.exp (inner ℝ x (p • u))
                ∂(expGeom (rho n)) := hmono
            _ ≤ R ^ (-(p - 1)) * K := by
                have h3 : (0:ℝ) ≤ R ^ (-(p - 1)) := Real.rpow_nonneg hR.le _
                nlinarith [hMp n]
  -- weak convergence
  have hweak : Tendsto (fun n => nu n) atTop (𝓝 ν) :=
    hweak0
  -- the bound on the truncated exponential
  have hbound : ∀ R : ℝ, 0 < R →
      |∫ x, min (Real.exp (inner ℝ x u)) R ∂(ν : Measure E) - M| ≤ R ^ (-(p - 1)) * K := by
    intro R hR
    have hbc : ∀ x y : E,
        dist (min (Real.exp (inner ℝ x u)) R) (min (Real.exp (inner ℝ y u)) R) ≤ R := by
      intro x y
      rw [Real.dist_eq, abs_le]
      constructor
      · have h1 : (0:ℝ) ≤ min (Real.exp (inner ℝ x u)) R := le_min (Real.exp_pos _).le hR.le
        have h2 : min (Real.exp (inner ℝ y u)) R ≤ R := min_le_right _ _
        linarith
      · have h1 : (0:ℝ) ≤ min (Real.exp (inner ℝ y u)) R := le_min (Real.exp_pos _).le hR.le
        have h2 : min (Real.exp (inner ℝ x u)) R ≤ R := min_le_right _ _
        linarith
    let gR : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun x => min (Real.exp (inner ℝ x u)) R, by fun_prop⟩ R hbc
    have hgR : ∀ x : E, (gR : E → ℝ) x = min (Real.exp (inner ℝ x u)) R := fun x => rfl
    have hlim1 : Tendsto (fun n => ∫ x, min (Real.exp (inner ℝ x u)) R
        ∂(expGeom (rho n))) atTop
        (𝓝 (∫ x, min (Real.exp (inner ℝ x u)) R ∂(ν : Measure E))) := by
      have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp hweak gR
      simpa only [hgR, hnu_coe] using h
    have hlim2 : Tendsto (fun n => (1 - levyCoshPsi (rho n) u)⁻¹) atTop (𝓝 M) := by
      have h1 := hpsi_tendsto u
      have h2 : Tendsto (fun n => 1 - levyCoshPsi (rho n) u) atTop
          (𝓝 (1 - levyCoshPsi (Pi) u)) := tendsto_const_nhds.sub h1
      have h3 : (1 - levyCoshPsi (Pi) u) ≠ 0 := by linarith
      have h4 := h2.inv₀ h3
      simpa only [hMdef] using h4
    have hstep : ∀ n, |∫ x, min (Real.exp (inner ℝ x u)) R ∂(expGeom (rho n))
        - (1 - levyCoshPsi (rho n) u)⁻¹| ≤ R ^ (-(p - 1)) * K := by
      intro n
      have : IsFiniteMeasure (rho n) := ⟨hrhoFin n⟩
      have hint_u : Integrable (fun x : E => Real.exp (inner ℝ x u))
          (expGeom (rho n)) := hIntExp n u hu
      have hmin_int : Integrable (fun x : E => min (Real.exp (inner ℝ x u)) R)
          (expGeom (rho n)) := by
        refine Integrable.of_bound (by fun_prop) R ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · have := le_min (Real.exp_pos (inner ℝ x u)).le hR.le
          linarith
        · exact min_le_right _ _
      have h1 : ∫ x, min (Real.exp (inner ℝ x u)) R ∂(expGeom (rho n))
          ≤ (1 - levyCoshPsi (rho n) u)⁻¹ := by
        rw [← hM n u hu]
        exact integral_mono_ae hmin_int hint_u
          (Eventually.of_forall fun x => min_le_left _ _)
      have h2 : (1 - levyCoshPsi (rho n) u)⁻¹
          - ∫ x, min (Real.exp (inner ℝ x u)) R ∂(expGeom (rho n))
          ≤ R ^ (-(p - 1)) * K := by
        have hMeq : (1 - levyCoshPsi (rho n) u)⁻¹
            = ∫ x, Real.exp (inner ℝ x u) ∂(expGeom (rho n)) := (hM n u hu).symm
        have hmeasR : MeasurableSet {x : E | R < Real.exp (inner ℝ x u)} :=
          measurableSet_lt measurable_const (by fun_prop)
        rw [hMeq, ← integral_sub hint_u hmin_int]
        calc ∫ x, (Real.exp (inner ℝ x u) - min (Real.exp (inner ℝ x u)) R)
              ∂(expGeom (rho n))
            ≤ ∫ x, {x : E | R < Real.exp (inner ℝ x u)}.indicator
                (fun x => Real.exp (inner ℝ x u)) x ∂(expGeom (rho n)) := by
              refine integral_mono_ae (hint_u.sub hmin_int) (hint_u.indicator hmeasR)
                (Eventually.of_forall fun x => ?_)
              by_cases hx : x ∈ {x : E | R < Real.exp (inner ℝ x u)}
              · simp only [Set.indicator_of_mem hx,
                  min_eq_right (le_of_lt (show R < Real.exp (inner ℝ x u) from hx))]
                linarith
              · simp only [Set.indicator_of_notMem hx,
                  min_eq_left (le_of_not_gt (show ¬ R < Real.exp (inner ℝ x u) from hx))]
                simp
          _ = ∫ x in {x : E | R < Real.exp (inner ℝ x u)}, Real.exp (inner ℝ x u)
                ∂(expGeom (rho n)) := integral_indicator hmeasR
          _ ≤ R ^ (-(p - 1)) * K := htail n R hR
      rw [abs_sub_le_iff]
      exact ⟨by linarith, by linarith⟩
    exact le_of_tendsto_of_tendsto ((hlim1.sub hlim2).abs) tendsto_const_nhds
      (Eventually.of_forall hstep)
  -- squeeze: the truncated exponentials converge to `M`
  have hmain : Tendsto (fun n : ℕ => ∫ x, min (Real.exp (inner ℝ x u)) ((n : ℝ) + 1)
      ∂(ν : Measure E)) atTop (𝓝 M) := by
    have hdelta : Tendsto (fun n : ℕ =>
        |∫ x, min (Real.exp (inner ℝ x u)) ((n : ℝ) + 1) ∂(ν : Measure E) - M|)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun n => abs_nonneg _) (fun n => hbound _ (by positivity)) ?_
      have h2 : Tendsto (fun x : ℝ => x ^ (-(p - 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
        tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
      have h4 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-(p - 1)) * K) atTop (𝓝 (0 * K)) :=
        (h2.comp h3).mul_const K
      simpa using h4
    have hsub : Tendsto (fun n : ℕ =>
        ∫ x, min (Real.exp (inner ℝ x u)) ((n : ℝ) + 1) ∂(ν : Measure E) - M)
        atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [Real.norm_eq_abs, sub_zero] using hdelta
    have hfin := hsub.add_const M
    simpa using hfin
  -- monotone convergence: identify the Bochner integral
  have hofreal : Tendsto (fun n : ℕ =>
      ENNReal.ofReal (∫ x, min (Real.exp (inner ℝ x u)) ((n : ℝ) + 1)
        ∂(ν : Measure E))) atTop (𝓝 (ENNReal.ofReal M)) := ENNReal.tendsto_ofReal hmain
  have hminabs : ∀ n : ℕ,
      Integrable (fun x : E => min (Real.exp (inner ℝ x u)) ((n : ℝ) + 1)) (ν : Measure E) := by
    intro n
    refine Integrable.of_bound (by fun_prop) ((n : ℝ) + 1) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have := le_min (Real.exp_pos (inner ℝ x u)).le (by positivity : (0:ℝ) ≤ (n : ℝ) + 1)
      linarith
    · exact min_le_right _ _
  have heq : ∀ n : ℕ,
      ENNReal.ofReal (∫ x, min (Real.exp (inner ℝ x u)) ((n : ℝ) + 1) ∂(ν : Measure E))
      = ∫⁻ x, ENNReal.ofReal (min (Real.exp (inner ℝ x u)) ((n : ℝ) + 1))
        ∂(ν : Measure E) := by
    intro n
    rw [ofReal_integral_eq_lintegral_ofReal (hminabs n)]
    exact Eventually.of_forall fun x =>
      le_min (Real.exp_pos _).le (by positivity : (0:ℝ) ≤ (n : ℝ) + 1)
  simp only [heq] at hofreal
  have hmct : Tendsto (fun n : ℕ =>
      ∫⁻ x, ENNReal.ofReal (min (Real.exp (inner ℝ x u)) ((n : ℝ) + 1))
        ∂(ν : Measure E)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (Real.exp (inner ℝ x u)) ∂(ν : Measure E))) := by
    have hmono : Monotone (fun n : ℕ =>
        ∫⁻ x, ENNReal.ofReal (min (Real.exp (inner ℝ x u)) ((n : ℝ) + 1))
          ∂(ν : Measure E)) := by
      intro m n hmn
      refine lintegral_mono fun x => ?_
      refine ENNReal.ofReal_le_ofReal (min_le_min le_rfl ?_)
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
    have hsup : (⨆ n : ℕ,
        ∫⁻ x, ENNReal.ofReal (min (Real.exp (inner ℝ x u)) ((n : ℝ) + 1))
          ∂(ν : Measure E))
        = ∫⁻ x, ENNReal.ofReal (Real.exp (inner ℝ x u)) ∂(ν : Measure E) := by
      have hli : ∫⁻ x, (⨆ n : ℕ,
            ENNReal.ofReal (min (Real.exp (inner ℝ x u)) ((n : ℝ) + 1))) ∂(ν : Measure E)
          = ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (min (Real.exp (inner ℝ x u)) ((n : ℝ) + 1))
            ∂(ν : Measure E) :=
        lintegral_iSup
          (f := fun n x => ENNReal.ofReal (min (Real.exp (inner ℝ x u)) ((n : ℝ) + 1)))
          (fun n => by fun_prop)
          (fun m n hmn x => by
            refine ENNReal.ofReal_le_ofReal (min_le_min le_rfl ?_)
            have : (m : ℝ) ≤ n := by exact_mod_cast hmn
            linarith)
      rw [← hli]
      congr 1
      funext x
      refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (Real.exp (inner ℝ x u))
      calc ENNReal.ofReal (Real.exp (inner ℝ x u))
          = ENNReal.ofReal (min (Real.exp (inner ℝ x u)) ((n : ℝ) + 1)) := by
            rw [min_eq_left (by linarith)]
        _ ≤ ⨆ m : ℕ, ENNReal.ofReal (min (Real.exp (inner ℝ x u)) ((m : ℝ) + 1)) :=
            le_iSup (fun m : ℕ => ENNReal.ofReal (min (Real.exp (inner ℝ x u)) ((m : ℝ) + 1))) n
    have h := tendsto_atTop_iSup hmono
    rwa [hsup] at h
  have hkey : ENNReal.ofReal M = ∫⁻ x, ENNReal.ofReal (Real.exp (inner ℝ x u))
      ∂(ν : Measure E) := tendsto_nhds_unique hofreal hmct
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => (Real.exp_pos _).le) (by fun_prop), ← hkey,
    ENNReal.toReal_ofReal]
  have hpos : (0:ℝ) < 1 - levyCoshPsi (Pi) u := by linarith
  rw [hMdef]
  exact le_of_lt (inv_pos.mpr hpos)


/-- The literal stable source law satisfies the stopped-law Laplace identity
on the positive arbitrary-source `cosh` domain. -/
theorem integral_exp_sourceStableDisplacementLaw (M : SourceModelData)
    (hα2 : M.α < 2) [Nonempty (Fin M.d)]
    (u : EuclideanSpace ℝ (Fin M.d))
    (hu : levyCoshPsi (sourceModelPiOne M) u < 1) :
    ∫ x, Real.exp (inner ℝ x u) ∂(sourceStableDisplacementLaw M hα2 :
      Measure (EuclideanSpace ℝ (Fin M.d))) =
        (1 - levyCoshPsi (sourceModelPiOne M) u)⁻¹ := by
  obtain ⟨C, _, hsupp⟩ := exists_sourceModelPiOne_norm_bound M
  exact integral_exp_of_charFun_levy_compactSupport (sourceModelPiOne M)
    (sourceModelPiOne_levyMeasure M hα2) (ae_sourceModelPiOne_ne_zero M)
    (sourceModelPiOne_symm M) hsupp (integrable_norm_sq_sourceModelPiOne M hα2)
    (sourceStableDisplacementLaw M hα2) (charFun_sourceStableDisplacementLaw M hα2) u hu

/-- The same identity for the real arbitrary-source displacement density,
integrated against Lebesgue measure. -/
theorem integral_exp_sourceStableDisplacementDensity (M : SourceModelData)
    (hα2 : M.α < 2) [Nonempty (Fin M.d)]
    (u : EuclideanSpace ℝ (Fin M.d))
    (hu : levyCoshPsi (sourceModelPiOne M) u < 1) :
    ∫ x, (sourceDisplacementDensity (SourceDisplacementRegime.stable hα2) x).toReal *
      Real.exp (inner ℝ x u) =
        (1 - levyCoshPsi (sourceModelPiOne M) u)⁻¹ := by
  rw [← integral_exp_sourceStableDisplacementLaw M hα2 u hu]
  have htop : ∀ᵐ x, sourceDisplacementDensity
      (SourceDisplacementRegime.stable hα2) x < ∞ :=
    Measure.rnDeriv_lt_top _ _
  have hmeasure := withDensity_sourceDisplacementDensity
    (R := SourceDisplacementRegime.stable hα2)
  change volume.withDensity
      (sourceDisplacementDensity (SourceDisplacementRegime.stable hα2)) =
    (sourceStableDisplacementLaw M hα2 : Measure (EuclideanSpace ℝ (Fin M.d))) at hmeasure
  rw [← hmeasure]
  symm
  simpa only [smul_eq_mul] using
    (integral_withDensity_eq_integral_toReal_smul
      (measurable_sourceDisplacementDensity (R := SourceDisplacementRegime.stable hα2))
      htop (fun x : EuclideanSpace ℝ (Fin M.d) => Real.exp (inner ℝ x u)))

end PercLib.CriticalLRP.LevyAnalysis.I530.SourcePositive
