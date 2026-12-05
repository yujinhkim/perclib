module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.AE
public import PercLib.CriticalLRP.Analysis.AEHigherMoments.MomentPercolation
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420Case3.RatioInduction.Handoff
public import PercLib.CriticalLRP.Analysis.SecondMomentCase2.RegularVariation
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.FiniteMoments.Main
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420Case2.Comparator
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420Case3.MomentLogConvex.Main
public import PercLib.CriticalLRP.Analysis.Cutoff.FluxODE
public import PercLib.CriticalLRP.Analysis.Cutoff.PowerLawCase2.Main
public import PercLib.CriticalLRP.Analysis.Case3Hydro
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.SecondInduction.Main

/-! # Case 2 of Proposition I.4.20: the cutoff-window bridge

The production comparator bounds `jointMoment`; this module identifies that
quantity with the discrepancy in the marked mixed expectation and converts its
little-o estimate into the decorrelation ratios used by the second induction.
-/

/-!
# Higher-moment integrated Russo analysis: HigherConsumer.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology unitInterval
open scoped ENNReal NNReal Topology BigOperators Asymptotics

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

namespace PercLib.CriticalLRP.Orchestration

open PercLib.CriticalLRP
open PercLib.CriticalLRP.VolumeMoments.HigherMoments

/-- The mixed cluster-window moment at the canonical cutoff law is exactly the
Case-2 joint moment, including the source balls and the exponent convention. -/
theorem windowMoment_cutProb_eq_jointMoment (M : SourceModelData) (p : ℕ) (r : ℝ) :
    I420Case1.windowMoment (M.cutProb r) (0 : M.V) (p + 1)
        (BallAverage.ball_finite M r).toFinset =
      Analysis.I420Case2.jointMoment M p r := by
  simp only [I420Case1.windowMoment, Analysis.I420Case2.jointMoment,
    Analysis.I420Case2.interVol]
  rw [M.cutLaw_eq_edgeMeasure]
  apply lintegral_congr
  intro ω
  rw [(BallAverage.ball_finite M r).coe_toFinset]

/-- A two-sided discrepancy squeeze with a little-o error.  Unlike the Case-1
polynomial squeeze, this does not require power-law bounds on either side. -/
theorem ratio_tendsto_one_of_littleO {A P W : ℝ → ℝ}
    (hAP : ∀ᶠ r : ℝ in atTop, A r ≤ P r)
    (hdiff : ∀ᶠ r : ℝ in atTop, P r - A r ≤ W r)
    (hP : ∀ᶠ r : ℝ in atTop, 0 < P r)
    (hW : W =o[atTop] P) :
    Tendsto (fun r => A r / P r) atTop (𝓝 1) := by
  have hratio : Tendsto (fun r => W r / P r) atTop (𝓝 0) :=
    hW.tendsto_div_nhds_zero
  have hdiff0 : Tendsto (fun r => (P r - A r) / P r) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hratio ?_ ?_
    · filter_upwards [hAP, hP] with r hr hPr
      exact div_nonneg (sub_nonneg.mpr hr) hPr.le
    · filter_upwards [hdiff, hP] with r hr hPr
      exact div_le_div_of_nonneg_right hr hPr.le
  have hmain : Tendsto (fun r => (1 : ℝ) - (P r - A r) / P r) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℝ))).sub hdiff0
  refine hmain.congr' ?_
  filter_upwards [hP] with r hPr
  field_simp
  ring

/-- Transport a little-o estimate across an eventual lower bound on the target. -/
theorem isLittleO_of_target_ge {W N P : ℝ → ℝ}
    (hW0 : ∀ᶠ r : ℝ in atTop, 0 ≤ W r)
    (hN0 : ∀ᶠ r : ℝ in atTop, 0 ≤ N r)
    (hP0 : ∀ᶠ r : ℝ in atTop, 0 ≤ P r)
    (hW : W =o[atTop] N) (hNP : ∀ᶠ r : ℝ in atTop, N r ≤ P r) :
    W =o[atTop] P := by
  refine (Analysis.I420Case2.isLittleO_iff_eventually_le hW0 hP0).mpr ?_
  intro η hη
  have h := (Analysis.I420Case2.isLittleO_iff_eventually_le hW0 hN0).mp hW η hη
  filter_upwards [h, hNP] with r hr hle
  exact hr.trans (mul_le_mul_of_nonneg_left hle hη.le)

/-- The normalized Case-2 joint-moment error yields the actual decorrelation
ratio at each split.  Log-convexity, not an induction hypothesis, supplies the
lower comparison of every product of moments with the common bias target. -/
theorem case2_ratio_of_joint_littleO (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (p ℓ : ℕ) (hp : 3 ≤ p) (hℓ : ℓ < p)
    (hW : (fun r => (Analysis.I420Case2.jointMoment M p r).toReal) =o[atTop]
      (Analysis.I420Case2.normTarget M p
        (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) 1 r)
        (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) 2 r))) :
    Tendsto (fun r : ℝ => I420Case1.mixedExclR (M.cutProb r) (0 : M.V)
        (ℓ + 1) (p - ℓ) (BallAverage.ball_finite M r).toFinset /
      (((BallAverage.ball_finite M r).toFinset.card : ℝ) *
        (I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) (ℓ + 1) r *
          I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) (p - ℓ) r)))
      atTop (𝓝 1) := by
  let := Encodable.ofCountable (Sym2 M.V)
  let π : ℝ → Sym2 M.V → unitInterval := fun r => M.cutProb r
  let B : ℝ → Finset M.V := fun r => (BallAverage.ball_finite M r).toFinset
  let mom : ℕ → ℝ → ℝ := fun m r => I420Case3.momOf π (0 : M.V) m r
  let P : ℝ → ℝ := fun r => ((B r).card : ℝ) * (mom (ℓ + 1) r * mom (p - ℓ) r)
  let N : ℝ → ℝ := Analysis.I420Case2.normTarget M p (mom 1) (mom 2)
  let W : ℝ → ℝ := fun r => (Analysis.I420Case2.jointMoment M p r).toReal
  have hab : ℓ + 1 + (p - ℓ) = p + 1 := by omega
  have hfin : ∀ (m : ℕ), 1 ≤ m → ∀ (r : ℝ), 0 < r →
      I420Case1.powMomentAt (π r) m (0 : M.V) ≠ ⊤ := by
    intro m hm r hr
    rw [M.powMomentAt_cutProb_eq_cutMoment]
    exact M.allCutoffMomentsFinite_of_firstMoment_asymptotic hP r hr m hm
  have hhom : ∀ (r : ℝ) (y : M.V), y ∈ B r →
      I420Case1.powMomentAt (π r) (p - ℓ) y =
        I420Case1.powMomentAt (π r) (p - ℓ) (0 : M.V) := by
    intro r y _
    exact I420Case3.powMomentAt_cutProb_apply_eq_zero M r (p - ℓ) y
  have hNP : ∀ᶠ r : ℝ in atTop, N r ≤ P r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hbias := I420Case3.biasTarget_le_mul_momOf π (0 : M.V) hp
      (a := ℓ + 1) (b := p - ℓ) (by omega) (by omega) hab r
      (fun i hi _ => hfin i hi r hr)
    dsimp [N, P, mom, B]
    rw [Analysis.I420Case2.normTarget, Analysis.I420Case2.ballCard,
      Set.ncard_eq_toFinset_card (M.ball r) (BallAverage.ball_finite M r)]
    simpa only [I420Case3.biasTarget, mul_assoc] using
      mul_le_mul_of_nonneg_left hbias (by positivity)
  have hNpos : ∀ᶠ r : ℝ in atTop, 0 < N r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hrpos
    dsimp [N, mom]
    rw [Analysis.I420Case2.normTarget, Analysis.I420Case2.ballCard,
      Set.ncard_eq_toFinset_card (M.ball r) (BallAverage.ball_finite M r)]
    have h1 := M.momOf_pos_of_hP hP 1 r hrpos
    have h2 := M.momOf_pos_of_hP hP 2 r hrpos
    have hbR := I420Case3.ballCard_pos M hrpos
    change (0 : ℝ) < ((BallAverage.ball_finite M r).toFinset.card : ℝ) at hbR
    have hb : 0 < (BallAverage.ball_finite M r).toFinset.card := by exact_mod_cast hbR
    dsimp only [I420Case3.momOf] at h1 h2 ⊢
    exact mul_pos (mul_pos (by exact_mod_cast hb) (pow_pos (div_pos h2 h1) _))
      (pow_pos h1 _)
  have hP0 : ∀ᶠ r : ℝ in atTop, 0 < P r := by
    filter_upwards [hNP, hNpos] with r hr hNr
    exact hNr.trans_le hr
  have hWP : W =o[atTop] P :=
    isLittleO_of_target_ge (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      (hNpos.mono fun r hr => hr.le) (hP0.mono fun r hr => hr.le) hW hNP
  have hprod : ∀ᶠ r : ℝ in atTop,
      I420Case1.prodFactor (π r) (0 : M.V) (ℓ + 1) (p - ℓ) (B r) ≠ ⊤ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact I420Case3.prodFactor_ne_top (hfin (ℓ + 1) (by omega) r hr)
      (fun y hy => by rw [hhom r y hy]; exact hfin (p - ℓ) (by omega) r hr)
  have hwin : ∀ᶠ r : ℝ in atTop,
      I420Case1.windowMoment (π r) (0 : M.V) (p + 1) (B r) ≠ ⊤ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    apply I420Case1.windowMoment_ne_top
    rw [show p + 1 + 1 = p + 2 by omega]
    exact hfin (p + 2) (by omega) r hr
  have hAP : ∀ᶠ r : ℝ in atTop,
      I420Case1.mixedExclR (π r) (0 : M.V) (ℓ + 1) (p - ℓ) (B r) ≤ P r := by
    filter_upwards [hprod] with r hr
    have hle := I420Case1.mixedExcl_toReal_le_prodFactor_toReal
      (π := π r) (E1Sign.cutProb_lt_one M r) (Percolation.edgeExhaustion (E := Sym2 M.V))
      Percolation.edgeExhaustion_mono Percolation.edgeExhaustion_cover (0 : M.V)
      (ℓ + 1) (p - ℓ) (B r) hr
    have hval := I420Case1.prodFactor_toReal (π r) (0 : M.V)
      (ℓ + 1) (p - ℓ) (B r) (hhom r)
    dsimp [P]
    rwa [hval] at hle
  have hdiff : ∀ᶠ r : ℝ in atTop,
      P r - I420Case1.mixedExclR (π r) (0 : M.V) (ℓ + 1) (p - ℓ) (B r) ≤ W r := by
    filter_upwards [hprod, hwin] with r hpr hwr
    have hle := I420Case1.discrepancy_toReal (π := π r) (E1Sign.cutProb_lt_one M r)
      (Percolation.edgeExhaustion (E := Sym2 M.V)) Percolation.edgeExhaustion_mono
      Percolation.edgeExhaustion_cover (0 : M.V) (ℓ + 1) (p - ℓ) (B r) hpr (by
        rwa [hab])
    have hval := I420Case1.prodFactor_toReal (π r) (0 : M.V)
      (ℓ + 1) (p - ℓ) (B r) (hhom r)
    rw [hval, hab] at hle
    dsimp [P, W, π, B]
    rwa [windowMoment_cutProb_eq_jointMoment] at hle
  exact ratio_tendsto_one_of_littleO hAP hdiff hP0 hWP

/-- Every real cutoff moment is globally measurable from the first-moment
asymptotic and the ordinary tree bound. -/
theorem momOf_measurable_all_of_hP (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) (p : ℕ) :
    Measurable (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r) := by
  have h1 : ∀ r : ℝ, M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP
  have hp : ∀ r : ℝ, M.cutMoment p r ≠ ⊤ := fun r => cutMoment_ne_top_of_one M r (h1 r) p
  exact M.measurable_cutMoment_toReal p hp

/-- Lemma I.2.1's one-sided marked decorrelation bound at the actual cutoff
law, in the real-valued form consumed by the first induction. -/
theorem mixedExclR_le_prod_cutoff (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (p ℓ : ℕ) (r : ℝ) (hr : 0 < r) :
    I420Case1.mixedExclR (M.cutProb r) (0 : M.V) (ℓ + 1) (p - ℓ)
        (BallAverage.ball_finite M r).toFinset ≤
      ((BallAverage.ball_finite M r).toFinset.card : ℝ) *
        (I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) (ℓ + 1) r *
          I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) (p - ℓ) r) := by
  let := Encodable.ofCountable (Sym2 M.V)
  have hfin : ∀ m : ℕ, I420Case1.powMomentAt (M.cutProb r) m (0 : M.V) ≠ ⊤ := by
    intro m
    rw [M.powMomentAt_cutProb_eq_cutMoment]
    apply cutMoment_ne_top_of_one
    exact M.allCutoffMomentsFinite_of_firstMoment_asymptotic hP r hr 1 le_rfl
  have hhom : ∀ y ∈ (BallAverage.ball_finite M r).toFinset,
      I420Case1.powMomentAt (M.cutProb r) (p - ℓ) y =
        I420Case1.powMomentAt (M.cutProb r) (p - ℓ) (0 : M.V) := by
    intro y _
    exact I420Case3.powMomentAt_cutProb_apply_eq_zero M r (p - ℓ) y
  have htop : I420Case1.prodFactor (M.cutProb r) (0 : M.V) (ℓ + 1) (p - ℓ)
      (BallAverage.ball_finite M r).toFinset ≠ ⊤ :=
    I420Case3.prodFactor_ne_top (hfin _) (fun y hy => by rw [hhom y hy]; exact hfin _)
  have hle := I420Case1.mixedExcl_toReal_le_prodFactor_toReal
    (π := M.cutProb r) (E1Sign.cutProb_lt_one M r)
    (Percolation.edgeExhaustion (E := Sym2 M.V)) Percolation.edgeExhaustion_mono
    Percolation.edgeExhaustion_cover (0 : M.V) (ℓ + 1) (p - ℓ)
    (BallAverage.ball_finite M r).toFinset htop
  have hval := I420Case1.prodFactor_toReal (M.cutProb r) (0 : M.V)
    (ℓ + 1) (p - ℓ) (BallAverage.ball_finite M r).toFinset hhom
  rwa [hval] at hle

/-- The exact normalization `r β_c |K'(r)| |B_r| E_r|K| → α`. -/
theorem tendsto_higherMoment_normalization (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    Tendsto (fun r : ℝ => r * ((M.betaCrit : ℝ) * |deriv M.K r|) *
      ((BallAverage.ball_finite M r).toFinset.card : ℝ) *
        I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) 1 r)
      atTop (𝓝 M.α) := by
  obtain ⟨δ, hδ, hδlog⟩ := M.exists_error
  have hβ : (M.betaCrit : ℝ) ≠ 0 := (M.betaCrit_pos_of_firstMoment_asymptotic hP).ne'
  have hκ : 0 < M.α / (M.betaCrit : ℝ) :=
    div_pos M.hα (M.betaCrit_pos_of_firstMoment_asymptotic hP)
  have hscaled := hP.const_mul (M.α / (M.betaCrit : ℝ))
  have hM : Tendsto (fun r : ℝ =>
      I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) 1 r / r ^ M.α)
      atTop (𝓝 (M.α / (M.betaCrit : ℝ))) := by
    have heq : ∀ᶠ r : ℝ in atTop,
        (M.α / (M.betaCrit : ℝ)) *
            ((M.cutMassAt r 0).toReal /
              ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) =
          I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) 1 r / r ^ M.α := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [I420Case3.momOf_cutProb_eq_toReal_cutMoment,
        ← M.cutMassAt_zero_eq_cutMoment]
      have hrpow : r ^ M.α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
      field_simp [M.hα.ne']
    have hlim := hscaled.congr' heq
    simpa only [mul_one] using hlim
  have hN : Tendsto (fun r : ℝ =>
      |deriv M.K r| * ((M.ball r).ncard : ℝ) * r ^ (M.α + 1))
      atTop (𝓝 1) := by
    have h := PivotFlux.tendsto_oneSubE0 M δ hδ hδlog.2
    simpa only [VolumeMoments.oneSubE0] using h
  have hprod := (hN.mul hM).const_mul (M.betaCrit : ℝ)
  have hval : (M.betaCrit : ℝ) * (1 * (M.α / (M.betaCrit : ℝ))) = M.α := by
    field_simp
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [← Set.ncard_eq_toFinset_card (M.ball r) (BallAverage.ball_finite M r)]
  have hrpow : r ^ (M.α + 1) / r ^ M.α = r := by
    rw [← Real.rpow_sub hr]
    norm_num
  calc
    (M.betaCrit : ℝ) *
        ((|deriv M.K r| * ((M.ball r).ncard : ℝ) * r ^ (M.α + 1)) *
          (I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) 1 r / r ^ M.α)) =
        (M.betaCrit : ℝ) * |deriv M.K r| * ((M.ball r).ncard : ℝ) *
          I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) 1 r *
            (r ^ (M.α + 1) / r ^ M.α) := by ring
    _ = (M.betaCrit : ℝ) * |deriv M.K r| * ((M.ball r).ncard : ℝ) *
          I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) 1 r * r := by rw [hrpow]
    _ = r * ((M.betaCrit : ℝ) * |deriv M.K r|) * ((M.ball r).ncard : ℝ) *
          I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) 1 r := by ring

/-- The complete first induction (I.4.19) at the source cutoff family.  Its
only higher-order model input is the actual radius-derivative identity; the
marked upper bounds are proved from BK, not assumed. -/
theorem i419_all_of_derivative (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (h2 : Analysis.RegularlyVaryingAtTop
      (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) 2 r) (3 * M.α))
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hSm : ∀ p : ℕ, 3 ≤ p → Measurable (fun r =>
      ((M.betaCrit : ℝ) * |deriv M.K r|) *
        ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) *
          I420Case1.mixedExclR (M.cutProb r) (0 : M.V) (ℓ + 1) (p - ℓ)
            (BallAverage.ball_finite M r).toFinset))
    (hac : ∀ p : ℕ, 3 ≤ p → Analysis.AE.AbsolutelyContinuousOnTail
      (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r) r₀)
    (hderiv : ∀ p : ℕ, 3 ≤ p → ∀ᵐ r ∂(volume.restrict (Set.Ici r₀)),
      HasDerivAt (fun s => I420Case3.momOf (fun s => M.cutProb s) (0 : M.V) p s)
        (((M.betaCrit : ℝ) * |deriv M.K r|) *
          ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) *
            I420Case1.mixedExclR (M.cutProb r) (0 : M.V) (ℓ + 1) (p - ℓ)
              (BallAverage.ball_finite M r).toFinset) r) :
    ∀ p : ℕ, 1 ≤ p → ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop,
      I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r ≤
        (1 + ε) * mixedMoment p
          (fun m r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) m r) r := by
  let mom : ℕ → ℝ → ℝ := fun m r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) m r
  have hpm : ∀ p : ℕ, 3 ≤ p → Measurable (mom p) := fun p _ => momOf_measurable_all_of_hP M hP p
  have hβ : (M.betaCrit : ℝ) ≠ 0 := (M.betaCrit_pos_of_firstMoment_asymptotic hP).ne'
  have hmom : ∀ m r, 0 < r → 0 < mom m r := M.momOf_pos_of_hP hP
  have h1 : Analysis.RegularlyVaryingAtTop (mom 1) M.α :=
    M.momOf_one_regularlyVarying M.hα hβ hP
  have hmass : ∀ p : ℕ, 3 ≤ p → ∀ r : ℝ, 0 < r →
      I420Case1.mixedExclR (M.cutProb r) (0 : M.V) 1 p
          (BallAverage.ball_finite M r).toFinset =
        I420Case1.mixedExclR (M.cutProb r) (0 : M.V) p 1
          (BallAverage.ball_finite M r).toFinset := by
    intro p _ r _
    have hp1 : 1 ≤ p := by omega
    have hpred : p - (p - 1) = 1 := by omega
    have h := I420Case3.mixedExclR_cutProb_swap M r 1 p
      (BallAverage.ball_finite M r).toFinset
    simpa only [Nat.sub_add_cancel hp1, hpred, zero_add, Nat.sub_zero] using h
  change ∀ p : ℕ, 1 ≤ p → ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop,
    mom p r ≤ (1 + ε) * mixedMoment p mom r
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp1
    by_cases hp3 : 3 ≤ p
    · let A : ℕ → ℝ → ℝ := fun ℓ r => I420Case1.mixedExclR (M.cutProb r) (0 : M.V)
        (ℓ + 1) (p - ℓ) (BallAverage.ball_finite M r).toFinset
      let Bcard : ℝ → ℝ := fun r => ((BallAverage.ball_finite M r).toFinset.card : ℝ)
      let c : ℝ → ℝ := fun r => (M.betaCrit : ℝ) * |deriv M.K r|
      have hnorm := tendsto_higherMoment_normalization M hP
      have hmain : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop,
          mom p r ≤ (1 + ε) * mixedMoment p mom r := by
        apply moment_upper_bound_of_percolation_ae (p := p) hp3 M.hα hmom (hpm p hp3)
          (M.momOf_measurable_one_two hP).1 (M.momOf_measurable_one_two hP).2 h1 h2 hr₀
          (hac p hp3) (hSm p hp3) (hderiv p hp3) (c := c) (Bcard := Bcard) (A := A)
        · intro r hr
          exact Nat.cast_nonneg _
        · intro r _
          exact mul_nonneg (M.betaCrit_pos_of_firstMoment_asymptotic hP).le (abs_nonneg _)
        · intro r hr
          have h := hmass p hp3 r hr
          have hp1' : 1 ≤ p := by omega
          have hpred : p - (p - 1) = 1 := by omega
          simpa only [A, Nat.sub_add_cancel hp1', hpred, zero_add, Nat.sub_zero] using h
        · intro r hr
          exact mixedExclR_le_prod_cutoff M hP p 0 r hr
        · intro r hr ℓ hℓ1 hℓ2
          exact mixedExclR_le_prod_cutoff M hP p ℓ r hr
        · intro δ hδ
          have key : ∀ m ∈ Finset.range p, ∀ᶠ r : ℝ in atTop,
              (2 ≤ m → m ≤ p - 1 → mom m r ≤
                (1 + δ) * dblFact (m - 1) * momentRatio mom r ^ ((m : ℝ) - 1) * mom 1 r) := by
            intro m hm
            by_cases hm2 : 2 ≤ m
            · have hmp : m < p := Finset.mem_range.mp hm
              have h := ih m hmp (by omega) δ hδ
              filter_upwards [h] with r hr _ _
              simpa only [mixedMoment, momentRatio, mul_assoc] using hr
            · exact Eventually.of_forall fun _ h => (hm2 h).elim
          filter_upwards [(Filter.eventually_all_finset (Finset.range p)).mpr key] with r hr
          intro m hm2 hmle
          exact hr m (Finset.mem_range.mpr (by omega)) hm2 hmle
        · intro δ hδ
          have hlt : ∀ᶠ r : ℝ in atTop,
              r * c r * Bcard r * mom 1 r < (1 + δ) * M.α := by
            apply (tendsto_order.1 hnorm).2
            nlinarith [M.hα]
          filter_upwards [hlt] with r hr
          dsimp [c, Bcard] at hr ⊢
          nlinarith
      exact hmain
    · have hp : p = 1 ∨ p = 2 := by omega
      rcases hp with rfl | rfl
      · intro ε hε
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        rw [SecondInduction.mixedMoment_one]
        nlinarith [hmom 1 r hr]
      · intro ε hε
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        rw [SecondInduction.mixedMoment_two (hmom 1 r hr).ne']
        nlinarith [hmom 2 r hr]

/-- The Cauchy--Schwarz/tightness upper bound with the actual universal
constant from Corollary I.2.5 retained. -/
theorem jointMoment_toReal_le_const (M : SourceModelData) (p : ℕ) (r : ℝ)
    (C C₁ : ℝ) (m₁ m₂ : ℝ → ℝ)
    (hX : 0 ≤ C * (m₂ r / m₁ r) ^ (2 * p + 1) * m₁ r)
    (hC₁ : 0 ≤ C₁) (hY : 0 ≤ (M.Mr r : ℝ) * m₁ r)
    (hI : M.cutMoment (2 * p + 2) r ≤
      ENNReal.ofReal (C * (m₂ r / m₁ r) ^ (2 * p + 1) * m₁ r))
    (hT : Analysis.I420Case2.interSecond M r ≤
      ENNReal.ofReal (C₁ * (M.Mr r : ℝ) * m₁ r)) :
    (Analysis.I420Case2.jointMoment M p r).toReal ≤
      Real.sqrt C₁ * Analysis.I420Case2.jointUpper M p C m₁ m₂ r := by
  have hY' : 0 ≤ C₁ * (M.Mr r : ℝ) * m₁ r := by
    simpa only [mul_assoc] using mul_nonneg hC₁ hY
  have h1 : (M.cutMoment (2 * p + 2) r) ^ (1 / 2 : ℝ) ≤
      (ENNReal.ofReal (C * (m₂ r / m₁ r) ^ (2 * p + 1) * m₁ r)) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow hI (by norm_num)
  have h2 : (Analysis.I420Case2.interSecond M r) ^ (1 / 2 : ℝ) ≤
      (ENNReal.ofReal (C₁ * (M.Mr r : ℝ) * m₁ r)) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow hT (by norm_num)
  have hbound := (Analysis.I420Case2.jointMoment_le_cs M p r).trans
    (mul_le_mul h1 h2 (by positivity) (by positivity))
  have hfin : (ENNReal.ofReal (C * (m₂ r / m₁ r) ^ (2 * p + 1) * m₁ r)) ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal (C₁ * (M.Mr r : ℝ) * m₁ r)) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne
  have hreal := ENNReal.toReal_mono hfin hbound
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hreal
  rw [ENNReal.toReal_ofReal hX, ENNReal.toReal_ofReal hY'] at hreal
  rw [Analysis.I420Case2.jointUpper, Analysis.I420Case2.i419Factor,
    Analysis.I420Case2.tightFactor]
  calc
    (Analysis.I420Case2.jointMoment M p r).toReal ≤
        Real.sqrt (C * (m₂ r / m₁ r) ^ (2 * p + 1) * m₁ r) *
          Real.sqrt (C₁ * (M.Mr r : ℝ) * m₁ r) := by
            simpa only [Real.sqrt_eq_rpow] using hreal
    _ = Real.sqrt C₁ * (Real.sqrt (C * (m₂ r / m₁ r) ^ (2 * p + 1) * m₁ r) *
          Real.sqrt ((M.Mr r : ℝ) * m₁ r)) := by
      rw [show C₁ * (M.Mr r : ℝ) * m₁ r = C₁ * ((M.Mr r : ℝ) * m₁ r) by ring,
        Real.sqrt_mul hC₁]
      ring

/-- Case 2's joint-moment error is little-o of the printed normalized target.
All asymptotic inputs are explicit; universal tightness enters with its genuine
positive constant rather than an unjustified constant one. -/
theorem case2_jointMoment_isLittleO (M : SourceModelData) (p : ℕ) (hp : 1 ≤ p)
    (m₁ m₂ : ℝ → ℝ) (C C₁ γ A A' c : ℝ)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M)
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hγ : 0 ≤ γ) (hA : 0 < A) (hA' : 0 < A') (hc : 0 < c)
    (hI : ∀ᶠ r : ℝ in atTop, M.cutMoment (2 * p + 2) r ≤
      ENNReal.ofReal (C * (m₂ r / m₁ r) ^ (2 * p + 1) * m₁ r))
    (hT : ∀ᶠ r : ℝ in atTop, Analysis.I420Case2.interSecond M r ≤
      ENNReal.ofReal (C₁ * (M.Mr r : ℝ) * m₁ r))
    (hdrive : ∀ᶠ r : ℝ in atTop, m₂ r / m₁ r ≤ γ * m₁ r ^ 2)
    (hdrive0 : ∀ᶠ r : ℝ in atTop, 0 ≤ m₂ r / m₁ r)
    (hm₁hi : ∀ᶠ r : ℝ in atTop, m₁ r ≤ A * r ^ M.α)
    (hm₁lo : ∀ᶠ r : ℝ in atTop, A' * r ^ M.α ≤ m₁ r)
    (hm₁pos : ∀ᶠ r : ℝ in atTop, 0 < m₁ r)
    (hball : ∀ᶠ r : ℝ in atTop, c * r ^ (M.d : ℝ) ≤ Analysis.I420Case2.ballCard M r) :
    (fun r => (Analysis.I420Case2.jointMoment M p r).toReal) =o[atTop]
      Analysis.I420Case2.normTarget M p m₁ m₂ := by
  have htarget0 : ∀ᶠ r : ℝ in atTop, 0 ≤ Analysis.I420Case2.normTarget M p m₁ m₂ r := by
    filter_upwards [hdrive0, hm₁pos, hball, eventually_gt_atTop (0 : ℝ)] with r hd0 hm hb hr
    rw [Analysis.I420Case2.normTarget]
    have hb0 : 0 ≤ Analysis.I420Case2.ballCard M r :=
      le_trans (by positivity : 0 ≤ c * r ^ (M.d : ℝ)) hb
    exact mul_nonneg (mul_nonneg hb0 (pow_nonneg hd0 _)) (sq_nonneg _)
  refine (Analysis.I420Case2.isLittleO_iff_eventually_le
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) htarget0).mpr ?_
  intro η hη
  let δ : ℝ := η / (Real.sqrt C₁ + 1)
  have hδ : 0 < δ := div_pos hη (by positivity)
  have hδle : Real.sqrt C₁ * δ ≤ η := by
    dsimp [δ]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (Real.sqrt_nonneg C₁) hη.le]
  have hupper := Analysis.I420Case2.jointUpper_eventually_le M p hp m₁ m₂ C γ A A' c
    hH hd hC hγ hA hA' hc hdrive hdrive0 hm₁hi hm₁lo hm₁pos hball δ hδ
  filter_upwards [hI, hT, hdrive0, hm₁pos, hupper] with r hIr hTr hd0 hm hup
  have hreal := jointMoment_toReal_le_const M p r C C₁ m₁ m₂
    (by positivity : 0 ≤ C * (m₂ r / m₁ r) ^ (2 * p + 1) * m₁ r)
    hC₁ (by positivity) hIr hTr
  have hN : 0 ≤ Analysis.I420Case2.normTarget M p m₁ m₂ r := by
    rw [Analysis.I420Case2.normTarget]
    exact mul_nonneg (mul_nonneg (by
      unfold Analysis.I420Case2.ballCard
      positivity) (pow_nonneg hd0 _)) (sq_nonneg _)
  refine hreal.trans ?_
  calc
    Real.sqrt C₁ * Analysis.I420Case2.jointUpper M p C m₁ m₂ r ≤
        Real.sqrt C₁ * (δ * Analysis.I420Case2.normTarget M p m₁ m₂ r) :=
      mul_le_mul_of_nonneg_left hup (Real.sqrt_nonneg _)
    _ = (Real.sqrt C₁ * δ) * Analysis.I420Case2.normTarget M p m₁ m₂ r := by ring
    _ ≤ η * Analysis.I420Case2.normTarget M p m₁ m₂ r :=
      mul_le_mul_of_nonneg_right hδle hN

/-- Case 2 decorrelation at every split, with universal tightness and the
first induction at order `2p+2` both discharged. -/
theorem case2_decorrelation_cutoff_source (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (h2 : Analysis.RegularlyVaryingAtTop
      (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) 2 r) (3 * M.α))
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hSm : ∀ p : ℕ, 3 ≤ p → Measurable (fun r =>
      ((M.betaCrit : ℝ) * |deriv M.K r|) *
        ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) *
          I420Case1.mixedExclR (M.cutProb r) (0 : M.V) (ℓ + 1) (p - ℓ)
            (BallAverage.ball_finite M r).toFinset))
    (hac : ∀ p : ℕ, 3 ≤ p → Analysis.AE.AbsolutelyContinuousOnTail
      (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r) r₀)
    (hderiv : ∀ p : ℕ, 3 ≤ p → ∀ᵐ r ∂(volume.restrict (Set.Ici r₀)),
      HasDerivAt (fun s => I420Case3.momOf (fun s => M.cutProb s) (0 : M.V) p s)
        (((M.betaCrit : ℝ) * |deriv M.K r|) *
          ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) *
            I420Case1.mixedExclR (M.cutProb r) (0 : M.V) (ℓ + 1) (p - ℓ)
              (BallAverage.ball_finite M r).toFinset) r)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M)
    (p ℓ : ℕ) (hp : 3 ≤ p) (hℓ : ℓ < p) :
    Tendsto (fun r : ℝ => I420Case1.mixedExclR (M.cutProb r) (0 : M.V)
        (ℓ + 1) (p - ℓ) (BallAverage.ball_finite M r).toFinset /
      (((BallAverage.ball_finite M r).toFinset.card : ℝ) *
        (I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) (ℓ + 1) r *
          I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) (p - ℓ) r)))
      atTop (𝓝 1) := by
  let mom : ℕ → ℝ → ℝ := fun m r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) m r
  let q : ℕ := 2 * p + 2
  let C : ℝ := 2 * dblFact (q - 1)
  let C₁ : ℝ := Tightness.momentConst 1 1
  let κ : ℝ := M.α / (M.betaCrit : ℝ)
  have hκ : 0 < κ := div_pos M.hα (M.betaCrit_pos_of_firstMoment_asymptotic hP)
  have hq : 3 ≤ q := by dsimp [q]; omega
  have hI0 := i419_all_of_derivative M hP h2 hr₀ hSm hac hderiv q (by omega) 1 zero_lt_one
  have hI : ∀ᶠ r : ℝ in atTop, M.cutMoment (2 * p + 2) r ≤
      ENNReal.ofReal (C * (mom 2 r / mom 1 r) ^ (2 * p + 1) * mom 1 r) := by
    filter_upwards [hI0, eventually_gt_atTop (0 : ℝ)] with r hr hrpos
    have htop : M.cutMoment (2 * p + 2) r ≠ ⊤ :=
      M.allCutoffMomentsFinite_of_firstMoment_asymptotic hP r hrpos (2 * p + 2) (by omega)
    have hnn : 0 ≤ C * (mom 2 r / mom 1 r) ^ (2 * p + 1) * mom 1 r := by
      have h1 : 0 < mom 1 r := M.momOf_pos_of_hP hP 1 r hrpos
      have h2' : 0 < mom 2 r := M.momOf_pos_of_hP hP 2 r hrpos
      have hC : 0 ≤ C := mul_nonneg (by norm_num) (dblFact_pos _).le
      positivity
    apply (ENNReal.le_ofReal_iff_toReal_le htop hnn).2
    rw [← I420Case3.momOf_cutProb_eq_toReal_cutMoment]
    have hq1 : 1 ≤ q := by omega
    have hpow : (mom 2 r / mom 1 r) ^ ((q : ℝ) - 1) =
        (mom 2 r / mom 1 r) ^ (q - 1) := by
      rw [← Real.rpow_natCast (mom 2 r / mom 1 r) (q - 1), Nat.cast_sub hq1, Nat.cast_one]
    change mom q r ≤ C * (mom 2 r / mom 1 r) ^ (2 * p + 1) * mom 1 r
    have hqe : q - 1 = 2 * p + 1 := by dsimp [q]
    rw [← hqe, ← hpow]
    simpa only [mixedMoment, momentRatio, C, one_add_one_eq_two, mul_assoc] using hr
  have h2fin : ∀ᶠ r : ℝ in atTop, M.cutMoment 2 r ≠ ⊤ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact M.allCutoffMomentsFinite_of_firstMoment_asymptotic hP r hr 2 (by omega)
  have hT0 := CaseTwo.tightInterSecond_momentConst M h2fin
  have hC₁ : 0 < C₁ := hT0.1
  have hT : ∀ᶠ r : ℝ in atTop, Analysis.I420Case2.interSecond M r ≤
      ENNReal.ofReal (C₁ * (M.Mr r : ℝ) * mom 1 r) := by
    simpa only [C₁, mom, I420Case3.momOf_cutProb_eq_toReal_cutMoment] using hT0.2
  have hdrive : ∀ᶠ r : ℝ in atTop, mom 2 r / mom 1 r ≤ 1 * mom 1 r ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have h1top : M.cutMoment 1 r ≠ ⊤ :=
      M.allCutoffMomentsFinite_of_firstMoment_asymptotic hP r hr 1 le_rfl
    have htree := cutMoment_le_dfactorial M r (q := 2) (by norm_num)
    have htop : (VolumeMoments.M (2 - 1) : ℝ≥0∞) * M.cutMoment 1 r ^ (2 * 2 - 1) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top h1top)
    have hreal := ENNReal.toReal_mono htop htree
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at hreal
    norm_num [VolumeMoments.M] at hreal
    have h1pos : 0 < (M.cutMoment 1 r).toReal := by
      have := M.momOf_pos_of_hP hP 1 r hr
      simpa only [I420Case3.momOf_cutProb_eq_toReal_cutMoment] using this
    change (M.cutMoment 2 r).toReal / (M.cutMoment 1 r).toReal ≤
      1 * (M.cutMoment 1 r).toReal ^ 2
    rw [div_le_iff₀ h1pos]
    nlinarith
  have hdrive0 : ∀ᶠ r : ℝ in atTop, 0 ≤ mom 2 r / mom 1 r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact div_nonneg (M.momOf_pos_of_hP hP 2 r hr).le (M.momOf_pos_of_hP hP 1 r hr).le
  have hm₁pos : ∀ᶠ r : ℝ in atTop, 0 < mom 1 r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact M.momOf_pos_of_hP hP 1 r hr
  have hm₁hi : ∀ᶠ r : ℝ in atTop, mom 1 r ≤ (2 * κ) * r ^ M.α := by
    have h := (tendsto_order.1 hP).2 2 (by norm_num)
    filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with r hr hrpos
    have hden : 0 < κ * r ^ M.α := mul_pos hκ (Real.rpow_pos_of_pos hrpos _)
    dsimp [κ] at hden hr ⊢
    rw [div_lt_iff₀ hden] at hr
    dsimp [mom]
    rw [I420Case3.momOf_cutProb_eq_toReal_cutMoment, ← M.cutMassAt_zero_eq_cutMoment]
    convert hr.le using 1
    ring
  have hm₁lo : ∀ᶠ r : ℝ in atTop, (κ / 2) * r ^ M.α ≤ mom 1 r := by
    have h := (tendsto_order.1 hP).1 (1 / 2 : ℝ) (by norm_num)
    filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with r hr hrpos
    have hden : 0 < κ * r ^ M.α := mul_pos hκ (Real.rpow_pos_of_pos hrpos _)
    dsimp [κ] at hden hr ⊢
    rw [lt_div_iff₀ hden] at hr
    dsimp [mom]
    rw [I420Case3.momOf_cutProb_eq_toReal_cutMoment, ← M.cutMassAt_zero_eq_cutMoment]
    convert hr.le using 1
    ring
  have hball : ∀ᶠ r : ℝ in atTop,
      (1 / 2 : ℝ) * r ^ (M.d : ℝ) ≤ Analysis.I420Case2.ballCard M r := by
    simpa only [Real.rpow_natCast] using
      (Analysis.I420Case2.ballCard_eventually_ge M (c := (1 : ℝ) / 2) (by norm_num))
  have hW := case2_jointMoment_isLittleO M p (by omega) (mom 1) (mom 2)
    C C₁ 1 (2 * κ) (κ / 2) (1 / 2) hd hH
    (mul_nonneg (by norm_num) (dblFact_pos _).le) hC₁.le
    (by norm_num) (by positivity) (by positivity) (by norm_num) hI hT hdrive hdrive0
    hm₁hi hm₁lo hm₁pos hball
  exact case2_ratio_of_joint_littleO M hP p ℓ hp hℓ hW

/-- The second-induction step with interval absolute continuity and an a.e.
radius derivative, never an attained-corner assertion. -/
theorem moment_asymptotic_of_decorrelation_ae {p : ℕ} (hp : 3 ≤ p) {α : ℝ}
    (hα : 0 < α) {mom : ℕ → ℝ → ℝ} {A : ℕ → ℝ → ℝ} {Bcard c : ℝ → ℝ}
    (hmom : ∀ m r, 0 < r → 0 < mom m r)
    (hpm : Measurable (mom p))
    (hmommeas1 : Measurable (mom 1)) (hmommeas2 : Measurable (mom 2))
    (h1 : Analysis.RegularlyVaryingAtTop (mom 1) α)
    (h2 : Analysis.RegularlyVaryingAtTop (mom 2) (3 * α))
    (hB : ∀ r, 0 < r → 0 < Bcard r)
    (hmass : ∀ r, 0 < r → A (p - 1) r = A 0 r)
    {r₀ : ℝ}
    (hSm : Measurable (fun r => c r *
      ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) * A ℓ r))
    (hac : Analysis.AE.AbsolutelyContinuousOnTail (fun r => mom p r) r₀)
    (hderivId : ∀ᵐ r ∂(volume.restrict (Set.Ici r₀)), HasDerivAt (fun s => mom p s)
      (c r * ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) * A ℓ r) r)
    (hAend : Tendsto (fun r => A 0 r / (Bcard r * (mom 1 r * mom p r))) atTop (𝓝 1))
    (hAmid : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ p - 2 →
      Tendsto (fun r => A ℓ r / (Bcard r * (mom (ℓ + 1) r * mom (p - ℓ) r))) atTop (𝓝 1))
    (hIH : ∀ m, 2 ≤ m → m ≤ p - 1 →
      Tendsto (fun r => mom m r / mixedMoment m mom r) atTop (𝓝 1))
    (hc : Tendsto (fun r => r * c r * Bcard r * mom 1 r) atTop (𝓝 α)) :
    Tendsto (fun r => mom p r / mixedMoment p mom r) atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop (mom p) ((2 * (p : ℝ) - 1) * α) := by
  obtain ⟨D⟩ := drivingTerm_RVPosData hp hα hmom hmommeas1 hmommeas2 h1 h2
  have hlin : 0 < ((p : ℝ) + 1) * α := by positivity
  have hlt : ((p : ℝ) + 1) * α < (2 * (p : ℝ) - 1) * α := by
    have := drivingIndex_sub_linearIndex p α
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    nlinarith
  have hhpos : ∀ x, 0 < x → 0 < drivingTerm p α mom x :=
    fun x hx => drivingTerm_pos hp hα (hmom 1 x hx) (hmom 2 x hx)
  have hfpos : ∀ x, 0 < x → 0 < mom p x := fun x hx => hmom p x hx
  have hasym := SecondInduction.derivative_ratio_tendsto hp hα hmom hB hmass hAend hAmid hIH hc
  refine ⟨?_, Analysis.AEDriving.lemma_I_4_21_regularlyVarying_of_ae
    D hlin hlt hhpos hfpos hpm hSm hac hderivId hasym⟩
  have hbase := Analysis.AEDriving.lemma_I_4_21_tendsto_of_ae
    D hlin hlt hhpos hfpos hpm hSm hac hderivId hasym
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hba : (2 * (p : ℝ) - 1) * α - ((p : ℝ) + 1) * α = ((p : ℝ) - 2) * α :=
    drivingIndex_sub_linearIndex p α
  have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  rw [hba, drivingTerm_eq_smul]
  field_simp

/-- The second induction with the source's higher-order range: no derivative or
decorrelation assertion is manufactured at `p=0`. -/
theorem secondInduction_all_of_three {α : ℝ} (hα : 0 < α)
    (mom : ℕ → ℝ → ℝ) (A : ℕ → ℕ → ℝ → ℝ)
    (Bcard : ℕ → ℝ → ℝ) (c : ℕ → ℝ → ℝ)
    (hmom : ∀ m r, 0 < r → 0 < mom m r)
    (hmommeas1 : Measurable (mom 1)) (hmommeas2 : Measurable (mom 2))
    (h1 : Analysis.RegularlyVaryingAtTop (mom 1) α)
    (h2 : Analysis.RegularlyVaryingAtTop (mom 2) (3 * α))
    (hB : ∀ p, 3 ≤ p → ∀ r, 0 < r → 0 < Bcard p r)
    (hmass : ∀ p, 3 ≤ p → ∀ r, 0 < r → A p (p - 1) r = A p 0 r)
    (hpm : ∀ p, 3 ≤ p → Measurable (mom p))
    {r₀ : ℝ}
    (hSm : ∀ p, 3 ≤ p → Measurable (fun r => c p r *
      ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) * A p ℓ r))
    (hac : ∀ p, 3 ≤ p → Analysis.AE.AbsolutelyContinuousOnTail (fun r => mom p r) r₀)
    (hderivId : ∀ p, 3 ≤ p → ∀ᵐ r ∂(volume.restrict (Set.Ici r₀)),
      HasDerivAt (fun s => mom p s)
        (c p r * ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) * A p ℓ r) r)
    (hAend : ∀ p, 3 ≤ p → Tendsto (fun r =>
      A p 0 r / (Bcard p r * (mom 1 r * mom p r))) atTop (𝓝 1))
    (hAmid : ∀ p, 3 ≤ p → ∀ ℓ, 1 ≤ ℓ → ℓ ≤ p - 2 →
      Tendsto (fun r => A p ℓ r /
        (Bcard p r * (mom (ℓ + 1) r * mom (p - ℓ) r))) atTop (𝓝 1))
    (hc : ∀ p, 3 ≤ p → Tendsto (fun r =>
      r * c p r * Bcard p r * mom 1 r) atTop (𝓝 α)) :
    ∀ p, 1 ≤ p →
      Tendsto (fun r => mom p r / mixedMoment p mom r) atTop (𝓝 1) ∧
        Analysis.RegularlyVaryingAtTop (mom p) ((2 * (p : ℝ) - 1) * α) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp1
    rcases lt_or_ge p 3 with hlt | hge
    · have hp : p = 1 ∨ p = 2 := by omega
      rcases hp with rfl | rfl
      · refine ⟨?_, ?_⟩
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
          rw [SecondInduction.mixedMoment_one, div_self]
          exact (hmom 1 r hr).ne'
        · have hidx : (2 * ((1 : ℕ) : ℝ) - 1) * α = α := by norm_num
          rwa [hidx]
      · refine ⟨?_, ?_⟩
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
          rw [SecondInduction.mixedMoment_two (hmom 1 r hr).ne', div_self]
          exact (hmom 2 r hr).ne'
        · have hidx : (2 * ((2 : ℕ) : ℝ) - 1) * α = 3 * α := by norm_num
          rwa [hidx]
    · have hIH : ∀ m, 2 ≤ m → m ≤ p - 1 →
          Tendsto (fun r => mom m r / mixedMoment m mom r) atTop (𝓝 1) := by
        intro m hm2 hm3
        exact (ih m (by omega) (by omega)).1
      exact moment_asymptotic_of_decorrelation_ae (p := p) hge hα
        hmom (hpm p hge) hmommeas1 hmommeas2 h1 h2 (hB p hge) (hmass p hge)
        (hSm p hge) (hac p hge) (hderivId p hge)
        (hAend p hge) (hAmid p hge) hIH (hc p hge)

/-- All higher-moment asymptotics in Case 2, conditional on the actual exact
radius derivative and the second-moment RV supplied by Proposition I.4.15. -/
theorem case2_moment_asymptotic_all_of_derivative (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (h2 : Analysis.RegularlyVaryingAtTop
      (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) 2 r) (3 * M.α))
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hSm : ∀ p : ℕ, 3 ≤ p → Measurable (fun r =>
      ((M.betaCrit : ℝ) * |deriv M.K r|) *
        ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) *
          I420Case1.mixedExclR (M.cutProb r) (0 : M.V) (ℓ + 1) (p - ℓ)
            (BallAverage.ball_finite M r).toFinset))
    (hac : ∀ p : ℕ, 3 ≤ p → Analysis.AE.AbsolutelyContinuousOnTail
      (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r) r₀)
    (hderiv : ∀ p : ℕ, 3 ≤ p → ∀ᵐ r ∂(volume.restrict (Set.Ici r₀)),
      HasDerivAt (fun s => I420Case3.momOf (fun s => M.cutProb s) (0 : M.V) p s)
        (((M.betaCrit : ℝ) * |deriv M.K r|) *
          ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) *
            I420Case1.mixedExclR (M.cutProb r) (0 : M.V) (ℓ + 1) (p - ℓ)
              (BallAverage.ball_finite M r).toFinset) r)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r /
        mixedMoment p (fun m r =>
          I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) m r) r)
        atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop
        (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r)
        ((2 * (p : ℝ) - 1) * M.α) := by
  have hpm : ∀ p : ℕ, 3 ≤ p → Measurable
      (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r) :=
    fun p _ => momOf_measurable_all_of_hP M hP p
  have hβ : (M.betaCrit : ℝ) ≠ 0 := (M.betaCrit_pos_of_firstMoment_asymptotic hP).ne'
  have hmass : ∀ p : ℕ, 3 ≤ p → ∀ r : ℝ, 0 < r →
      I420Case1.mixedExclR (M.cutProb r) (0 : M.V) ((p - 1) + 1)
          (p - (p - 1)) (BallAverage.ball_finite M r).toFinset =
        I420Case1.mixedExclR (M.cutProb r) (0 : M.V) (0 + 1) (p - 0)
          (BallAverage.ball_finite M r).toFinset := by
    intro p hp r _
    have hp1 : 1 ≤ p := by omega
    have hpred : p - (p - 1) = 1 := by omega
    simp only [Nat.sub_add_cancel hp1, hpred, zero_add, Nat.sub_zero]
    exact (I420Case3.mixedExclR_cutProb_swap M r 1 p _).symm
  refine secondInduction_all_of_three
    (mom := fun m r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) m r)
    (A := fun p ℓ r => I420Case1.mixedExclR (M.cutProb r) (0 : M.V)
      (ℓ + 1) (p - ℓ) (BallAverage.ball_finite M r).toFinset)
    (Bcard := fun _ r => ((BallAverage.ball_finite M r).toFinset.card : ℝ))
    (c := fun _ r => (M.betaCrit : ℝ) * |deriv M.K r|)
    M.hα (M.momOf_pos_of_hP hP)
    (M.momOf_measurable_one_two hP).1 (M.momOf_measurable_one_two hP).2
    (M.momOf_one_regularlyVarying M.hα hβ hP) h2
    (fun _ _ r hr => I420Case3.ballCard_pos M hr) hmass hpm (r₀ := r₀) hSm hac hderiv ?_ ?_ ?_
  · intro p hp
    exact case2_decorrelation_cutoff_source M hP h2 hr₀ hSm hac hderiv hd hH p 0 hp (by omega)
  · intro p hp ℓ hℓ1 hℓ2
    exact case2_decorrelation_cutoff_source M hP h2 hr₀ hSm hac hderiv hd hH p ℓ hp (by omega)
  · intro p hp
    exact tendsto_higherMoment_normalization M hP

#print axioms windowMoment_cutProb_eq_jointMoment
#print axioms ratio_tendsto_one_of_littleO
#print axioms isLittleO_of_target_ge
#print axioms case2_ratio_of_joint_littleO
#print axioms mixedExclR_le_prod_cutoff
#print axioms momOf_measurable_all_of_hP
#print axioms moment_asymptotic_of_decorrelation_ae
#print axioms jointMoment_toReal_le_const
#print axioms case2_jointMoment_isLittleO
#print axioms tendsto_higherMoment_normalization
#print axioms i419_all_of_derivative
#print axioms case2_decorrelation_cutoff_source
#print axioms secondInduction_all_of_three
#print axioms case2_moment_asymptotic_all_of_derivative

end PercLib.CriticalLRP.Orchestration

/-! # Canonical Case-2 source instantiation -/

namespace PercLib.CriticalLRP.Orchestration

open PercLib.CriticalLRP
open PercLib.CriticalLRP.VolumeMoments.HigherMoments

/-- Canonical HD(2) Case-2 packet for all higher moments.  The first-moment
asymptotic and Hydro are produced from the accepted source inputs.  The
second-moment RV, measurability of the marked derivative, and the higher-moment
AC/a.e. derivative remain explicit rather than being inferred from HD(2). -/
theorem sourceModelWitness_case2HD_moment_asymptotic_all_of_ae
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hdim : (d : ℝ) = 3 * α)
    (hsub : (Witness.sourceModelWitness d hd α hα).SubcriticalFiniteMean)
    (htop : (Witness.sourceModelWitness d hd α hα).uncutMean
      (Witness.sourceModelWitness d hd α hα).betaCrit = ⊤)
    (hcase : (Witness.sourceModelWitness d hd α hα).Case2HD) :
    let M := Witness.sourceModelWitness d hd α hα
    Analysis.RegularlyVaryingAtTop
      (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) 2 r) (3 * M.α) →
      (∀ p : ℕ, 3 ≤ p → Measurable (fun r =>
        ((M.betaCrit : ℝ) * |deriv M.K r|) *
          ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) *
            I420Case1.mixedExclR (M.cutProb r) (0 : M.V) (ℓ + 1) (p - ℓ)
              (BallAverage.ball_finite M r).toFinset)) →
      (∀ p : ℕ, 3 ≤ p → Analysis.AE.AbsolutelyContinuousOnTail
        (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r) r₀) →
      (∀ p : ℕ, 3 ≤ p → ∀ᵐ r ∂(volume.restrict (Set.Ici r₀)),
        HasDerivAt (fun s => I420Case3.momOf (fun s => M.cutProb s) (0 : M.V) p s)
          (((M.betaCrit : ℝ) * |deriv M.K r|) *
            ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) *
              I420Case1.mixedExclR (M.cutProb r) (0 : M.V) (ℓ + 1) (p - ℓ)
                (BallAverage.ball_finite M r).toFinset) r) →
      ∀ p : ℕ, 1 ≤ p →
        Tendsto (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r /
          mixedMoment p (fun m r =>
            I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) m r) r)
          atTop (𝓝 1) ∧
        Analysis.RegularlyVaryingAtTop
          (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r)
          ((2 * (p : ℝ) - 1) * M.α) := by
  let M := Witness.sourceModelWitness d hd α hα
  have hP := PowerLawI42.sourceModelWitness_first_moment_asymptotic_of_case2HD_sharpness
    d hd α hα hr₀ hsub htop hcase
  have hα2 : 2 < M.α := by
    have hd6 : (6 : ℝ) < (M.d : ℝ) := by exact_mod_cast hcase.1
    change (M.d : ℝ) = 3 * M.α at hdim
    linarith
  have hH : Hydro M := by
    obtain ⟨C, hC, hbound⟩ := hcase.2
    exact M5.hydro_of_case2 M hcase.1 hα2 C hC hbound
  exact fun h2 hSm hac hderiv =>
    case2_moment_asymptotic_all_of_derivative M hP h2 hr₀ hSm hac hderiv hdim hH

#print axioms sourceModelWitness_case2HD_moment_asymptotic_all_of_ae

end PercLib.CriticalLRP.Orchestration
