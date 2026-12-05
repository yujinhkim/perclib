/-
Integrated from `.ultramath/smx9el7t1/m7/CriticalDimensionMomentFactor/Main.lean` after
independent strict coordinator compilation at base
02feb43807cc159ad3ae2fb37bae8b8dfab7a480; these are reviewed I.1.15 components.
-/
/-
Construction and verification of the cutoff-moment factor in Theorem I.1.15.
The bound uses the actual ordinary atlas moment inequality; it is not an extra
hypothesis on the regularly varying quotient.
-/
module

public import PercLib.CriticalLRP.Analysis.CriticalDimension.MomentFactor.Defs
public import PercLib.CriticalLRP.Analysis.UniformConvergence

/-!
# The bounded slowly varying factor and the cutoff moment asymptotics
-/

set_option linter.hashCommand false

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.TheoremI115

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.VolumeMoments.HigherMoments

/-- The normalized first-moment asymptotic makes every cutoff moment finite. -/
theorem moment_ne_top_of_firstMoment (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (p : ℕ) (r : ℝ) : M.cutMoment p r ≠ ⊤ :=
  cutMoment_ne_top_of_one M r (M.cutMoment_one_ne_top_of_asymptotic hP r) p

/-- The public bridge to the real shadow used in the imported proofs. -/
theorem mom_eq_toReal (M : SourceModelData) (p : ℕ) (r : ℝ) :
    SmxM7.mom M p r = (M.cutMoment p r).toReal := by
  rw [SmxM7.mom_eq_momOf]
  exact I420Case3.momOf_cutProb_eq_toReal_cutMoment M r p

/-- Strict positivity of the real first cutoff moment, at every radius. -/
theorem mom_one_pos_of_firstMoment (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) (r : ℝ) :
    0 < SmxM7.mom M 1 r :=
  SmxM7.mom_one_pos M r (M.cutMoment_one_ne_top_of_asymptotic hP r)

/-- Strict positivity of the real second cutoff moment, at every radius. -/
theorem mom_two_pos_of_firstMoment (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) (r : ℝ) :
    0 < SmxM7.mom M 2 r := by
  have h12 : SmxM7.mom M 1 r ≤ SmxM7.mom M 2 r :=
    ENNReal.toReal_mono (moment_ne_top_of_firstMoment M hP 2 r)
      (M.cutMoment_one_le_cutMoment_two r)
  exact (mom_one_pos_of_firstMoment M hP r).trans_le h12

/-- Positivity of the unmodified factor on the positive radius ray. -/
theorem rawFactor_pos_of_firstMoment (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    {r : ℝ} (hr : 0 < r) : 0 < rawFactor M r := by
  exact div_pos (div_pos (mom_two_pos_of_firstMoment M hP r)
    (mom_one_pos_of_firstMoment M hP r)) (Real.rpow_pos_of_pos hr _)

/-- Measurability of the actual normalized size-biased scale. -/
theorem rawFactor_measurable_of_firstMoment (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    Measurable (rawFactor M) := by
  have hm1 := M.measurable_cutMoment_toReal 1
    (M.cutMoment_one_ne_top_of_asymptotic hP)
  have hm2 := M.measurable_cutMoment_toReal 2
    (moment_ne_top_of_firstMoment M hP 2)
  exact (hm2.div hm1).div (by fun_prop)

/-- Early glue preserves global measurability. -/
theorem factor_measurable_of_firstMoment (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) (R : ℝ) :
    Measurable (factor M R) := by
  exact Measurable.ite measurableSet_Ici (rawFactor_measurable_of_firstMoment M hP)
    measurable_const

/-- The glued factor is strictly positive everywhere, not just eventually. -/
theorem factor_pos_of_firstMoment (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    {R : ℝ} (hR : 0 < R) (r : ℝ) : 0 < factor M R r := by
  by_cases hr : R ≤ r
  · simp only [factor, glueBefore, hr, ↓reduceIte]
    exact rawFactor_pos_of_firstMoment M hP (hR.trans_le hr)
  · simp only [factor, glueBefore, hr, ↓reduceIte]
    exact rawFactor_pos_of_firstMoment M hP hR

/-- On its regularization ray the glued factor is exactly the actual moment
ratio divided by `r^(2α)`. -/
theorem factor_eq_raw {M : SourceModelData} {R r : ℝ} (hr : R ≤ r) :
    factor M R r = rawFactor M r := by
  simp [factor, glueBefore, hr]

/-- In particular, the glued scale map agrees exactly with the actual
size-biased first-two-moment ratio on the regularization ray. -/
theorem scaleMap_factor_of_le {M : SourceModelData} {R r : ℝ}
    (hrR : R ≤ r) (hr : 0 < r) :
    scaleMap M.α (factor M R) r = SmxM7.meanRatio M r := by
  rw [scaleMap, factor_eq_raw hrR, rawFactor]
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne'

/-- The raw factor is slowly varying from the two accepted regular-variation
indices. -/
theorem rawFactor_slowlyVarying (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hRV2 : Analysis.RegularlyVaryingAtTop
      (fun r : ℝ => (M.cutMoment 2 r).toReal) (3 * M.α)) :
    Analysis.SlowlyVaryingAtTop (rawFactor M) := by
  have hβ : (M.betaCrit : ℝ) ≠ 0 :=
    (M.betaCrit_pos_of_firstMoment_asymptotic hP).ne'
  have hRV1 : Analysis.RegularlyVaryingAtTop (SmxM7.mom M 1) M.α := by
    have h := M.cutMassReal_regularlyVarying M.hα hβ hP
    change Analysis.RegularlyVaryingAtTop
      (fun r : ℝ => (M.cutMoment 1 r).toReal) M.α
    simpa only [SourceModelData.cutMassReal, M.cutMassAt_zero_eq_cutMoment] using h
  have hρ : Analysis.RegularlyVaryingAtTop (SmxM7.meanRatio M) (2 * M.α) := by
    have h := hRV2.mul hRV1.inv
    have hi : 3 * M.α + -M.α = 2 * M.α := by ring
    rw [hi] at h
    change Analysis.RegularlyVaryingAtTop
      (fun r : ℝ => (M.cutMoment 2 r).toReal / (M.cutMoment 1 r).toReal) (2 * M.α)
    simpa only [div_eq_mul_inv, SmxM7.mom] using h
  exact Analysis.slowlyVarying_div_rpow hρ

/-- Constant early glue does not change slow variation. -/
theorem factor_slowlyVarying {M : SourceModelData} {R : ℝ}
    (h : Analysis.SlowlyVaryingAtTop (rawFactor M)) :
    Analysis.SlowlyVaryingAtTop (factor M R) := by
  apply Analysis.RegularlyVaryingAtTop.congr' _ h
  filter_upwards [eventually_ge_atTop R] with r hr
  exact (factor_eq_raw hr).symm

/-! The ordinary atlas bound supplies the upper bound on the raw factor. -/

/-- If `R ≥ 1` and `E|K|(r) ≤ B r^α` for `r ≥ R`, then the raw factor is at
most `B²` on that ray. The coefficient `B` is arbitrary here; Proposition
I.4.2 supplies it later. -/
theorem rawFactor_abs_le_of_momentBound (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    {R B : ℝ} (hR : 1 ≤ R) (hB : 0 < B)
    (hbound : ∀ r : ℝ, R ≤ r → M.cutMassReal r ≤ B * r ^ M.α)
    {r : ℝ} (hr : R ≤ r) : |rawFactor M r| ≤ B ^ 2 := by
  have hrpos : 0 < r := zero_lt_one.trans_le (hR.trans hr)
  have hm1pos := mom_one_pos_of_firstMoment M hP r
  have hm1nonneg := hm1pos.le
  have hrpowpos : 0 < r ^ M.α := Real.rpow_pos_of_pos hrpos M.α
  have hr2powpos : 0 < r ^ (2 * M.α) := Real.rpow_pos_of_pos hrpos _
  have hm2le : SmxM7.mom M 2 r ≤ SmxM7.mom M 1 r ^ 3 := by
    simpa only [mom_eq_toReal, VolumeMoments.M_one, Nat.cast_one, one_mul] using
      M.cutMoment_two_toReal_le r (M.cutMoment_one_ne_top_of_asymptotic hP r)
  have hm1bound : SmxM7.mom M 1 r ≤ B * r ^ M.α := by
    rw [mom_eq_toReal]
    simpa only [SourceModelData.cutMassReal, M.cutMassAt_zero_eq_cutMoment] using hbound r hr
  have hratio : SmxM7.meanRatio M r ≤ SmxM7.mom M 1 r ^ 2 := by
    rw [SmxM7.meanRatio, div_le_iff₀ hm1pos]
    calc
      SmxM7.mom M 2 r ≤ SmxM7.mom M 1 r ^ 3 := hm2le
      _ = SmxM7.mom M 1 r ^ 2 * SmxM7.mom M 1 r := by ring
  rw [abs_of_pos (rawFactor_pos_of_firstMoment M hP hrpos)]
  calc
    rawFactor M r ≤ SmxM7.mom M 1 r ^ 2 / r ^ (2 * M.α) :=
      div_le_div_of_nonneg_right hratio hr2powpos.le
    _ = (SmxM7.mom M 1 r / r ^ M.α) ^ 2 := by
      have hrpow : r ^ (2 * M.α) = (r ^ M.α) ^ 2 := by
        rw [show 2 * M.α = M.α * 2 by ring, Real.rpow_mul hrpos.le]
        exact Real.rpow_natCast _ 2
      rw [hrpow]
      field_simp
    _ ≤ B ^ 2 := by
      apply (sq_le_sq₀ (div_nonneg hm1nonneg hrpowpos.le) hB.le).2
      exact (div_le_iff₀ hrpowpos).2 (by simpa [mul_comm] using hm1bound)

/-- The corresponding global bound after constant early glue. -/
theorem factor_bounded_of_momentBound (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    {R B : ℝ} (hR : 1 ≤ R) (hB : 0 < B)
    (hbound : ∀ r : ℝ, R ≤ r → M.cutMassReal r ≤ B * r ^ M.α) :
    BoundedFun (factor M R) := by
  refine ⟨B ^ 2, sq_pos_of_pos hB, fun r => ?_⟩
  by_cases hr : R ≤ r
  · rw [factor_eq_raw hr]
    exact rawFactor_abs_le_of_momentBound M hP hR hB hbound hr
  · have hraw := rawFactor_abs_le_of_momentBound M hP hR hB hbound le_rfl
    simpa only [factor, glueBefore, hr, ↓reduceIte] using hraw

/-- Positivity of the frozen real right-hand side for any globally positive
slowly varying factor. -/
theorem I116rhs_pos_of_pos (M : SourceModelData) {A : ℝ → ℝ}
    (hA : ∀ r : ℝ, 0 < A r) (hβ : 0 < (M.betaCrit : ℝ))
    (p : ℕ) {r : ℝ} (hr : 0 < r) : 0 < I116rhs M A p r := by
  have hM : (0 : ℝ) < ((VolumeMoments.M (p - 1) : ℕ) : ℝ) := by
    exact_mod_cast VolumeMoments.M_pos (p - 1)
  exact mul_pos (mul_pos (mul_pos hM (pow_pos (hA r) _))
    (div_pos M.hα hβ)) (Real.rpow_pos_of_pos hr _)

/-- The real all-order cutoff moment asymptotic, from the exact I.4.20
ratio and the normalized first-moment limit. -/
theorem real_moment_asymptotic (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (h420 : ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ =>
      SmxM7.mom M p r / mixedMoment p (SmxM7.mom M) r) atTop (𝓝 1))
    {R : ℝ} (hR : 0 < R) :
    ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => (M.cutMoment p r).toReal /
      I116rhs M (factor M R) p r) atTop (𝓝 1) := by
  have hβ : 0 < (M.betaCrit : ℝ) := M.betaCrit_pos_of_firstMoment_asymptotic hP
  have hc : 0 < M.α / (M.betaCrit : ℝ) := div_pos M.hα hβ
  have h1 : Tendsto (fun r : ℝ => SmxM7.mom M 1 r /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [mom_eq_toReal, M.cutMassAt_zero_eq_cutMoment] using hP
  have htarget : ∀ p : ℕ, 1 ≤ p → ∀ r : ℝ, R ≤ r → 0 < r →
      I116rhs M (factor M R) p r =
        dblFact (p - 1) * SmxM7.meanRatio M r ^ ((p : ℝ) - 1) *
          (M.α / (M.betaCrit : ℝ)) * r ^ M.α := by
    intro p hp r hrR hr
    have hx : ((p : ℝ) - 1) = ((p - 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_one, Nat.cast_sub hp]
    have hfac : factor M R r ^ (p - 1) =
        SmxM7.meanRatio M r ^ ((p : ℝ) - 1) /
          r ^ (2 * M.α * ((p : ℝ) - 1)) := by
      have hnat : factor M R r ^ (p - 1) =
          factor M R r ^ (((p - 1 : ℕ) : ℝ)) :=
        (Real.rpow_natCast _ _).symm
      rw [hnat, ← hx, factor_eq_raw hrR, rawFactor,
        Real.div_rpow (SmxM7.meanRatio_nonneg M r)
          (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
    have hrpow : r ^ ((2 * (p : ℝ) - 1) * M.α) =
        r ^ (2 * M.α * ((p : ℝ) - 1)) * r ^ M.α := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    rw [I116rhs, hfac, hrpow]
    have hq : r ^ (2 * M.α * ((p : ℝ) - 1)) ≠ 0 :=
      (Real.rpow_pos_of_pos hr _).ne'
    simp only [dblFact]
    field_simp
  intro p hp
  have hscaled : Tendsto (fun r : ℝ => mixedMoment p (SmxM7.mom M) r /
      I116rhs M (factor M R) p r) atTop (𝓝 1) := by
    apply h1.congr'
    filter_upwards [eventually_ge_atTop R, eventually_gt_atTop (0 : ℝ)] with r hrR hr
    rw [htarget p hp r hrR hr]
    have hm1 := mom_one_pos_of_firstMoment M hP r
    have hm2 := mom_two_pos_of_firstMoment M hP r
    have hρ : 0 < SmxM7.meanRatio M r :=
      momentRatio_pos (mom := SmxM7.mom M) hm1 hm2
    have hρpow : SmxM7.meanRatio M r ^ ((p : ℝ) - 1) ≠ 0 :=
      (Real.rpow_pos_of_pos hρ _).ne'
    have hd : dblFact (p - 1) ≠ 0 := dblFact_ne_zero _
    have hcp : (M.α / (M.betaCrit : ℝ)) * r ^ M.α ≠ 0 :=
      (mul_pos hc (Real.rpow_pos_of_pos hr _)).ne'
    simp only [mixedMoment, momentRatio, dblFact]
    change SmxM7.mom M 1 r / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α) =
      (((((VolumeMoments.M (p - 1) : ℕ) : ℝ) *
        SmxM7.meanRatio M r ^ ((p : ℝ) - 1) * SmxM7.mom M 1 r)) /
        ((((VolumeMoments.M (p - 1) : ℕ) : ℝ) *
          SmxM7.meanRatio M r ^ ((p : ℝ) - 1) *
          (M.α / (M.betaCrit : ℝ)) * r ^ M.α)))
    have hM : (((VolumeMoments.M (p - 1) : ℕ) : ℝ)) ≠ 0 := by
      exact_mod_cast (VolumeMoments.M_pos (p - 1)).ne'
    field_simp
  have hprod := (h420 p hp).mul hscaled
  rw [mul_one] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hD : mixedMoment p (SmxM7.mom M) r ≠ 0 :=
    (mixedMoment_pos (mom_one_pos_of_firstMoment M hP r)
      (mom_two_pos_of_firstMoment M hP r)).ne'
  have hI : I116rhs M (factor M R) p r ≠ 0 :=
    (I116rhs_pos_of_pos M (factor_pos_of_firstMoment M hP hR) hβ p hr).ne'
  rw [mom_eq_toReal]
  field_simp

end PercLib.CriticalLRP.TheoremI115

#print axioms PercLib.CriticalLRP.TheoremI115.real_moment_asymptotic
#print axioms PercLib.CriticalLRP.TheoremI115.rawFactor_slowlyVarying
#print axioms PercLib.CriticalLRP.TheoremI115.rawFactor_abs_le_of_momentBound
#print axioms PercLib.CriticalLRP.TheoremI115.factor_bounded_of_momentBound
