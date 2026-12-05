/-
Source: Hutchcroft, arXiv:2508.18807v1, Lemma I.4.10, displays (I.4.9)–(I.4.10).

Model-side components at `Orchestration.SourceModelData`.  No scalar bootstrap
hypothesis is used here.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase2.Source.Defs
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420Case2.Assembly
public import PercLib.CriticalLRP.MomentMonotonicity.ReducedCoefficients.Main

/-!
# Hutchcroft Lemma I.4.10: supporting analysis in Model.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology Asymptotics

namespace PercLib.CriticalLRP.LemmaI410Model

open Orchestration

/-- The first-moment source numerator `E[|K|² |K∩B_r|]` is precisely the
`p = 1` joint moment of the general Case-2 API. -/
theorem connMass_eq_jointMoment_one (M : SourceModelData) (r : ℝ) :
    E1Sign.connMass M r = Analysis.I420Case2.jointMoment M 1 r := by
  rw [E1Sign.connMass]
  simp only [Analysis.I420Case2.jointMoment, Analysis.I420Case2.interVol]
  refine lintegral_congr fun ω => ?_
  have hinter : ∑ y ∈ E1Sign.ballF M r,
      (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y =
        clusterVolIn ω (0 : M.V) (M.ball r) := by
    rw [clusterVolIn_eq_tsum]
    rw [tsum_eq_sum (s := E1Sign.ballF M r) ?_]
    · refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y ∈ M.ball r := (E1Sign.mem_ballF M).mp hy
      by_cases hyK : y ∈ cluster ω (0 : M.V)
      · rw [Set.indicator_of_mem hyK (fun (_ : M.V) => (1 : ℝ≥0∞)),
          Set.indicator_of_mem (Set.mem_inter hyK hy') (fun (_ : M.V) => (1 : ℝ≥0∞))]
      · have h : y ∉ cluster ω (0 : M.V) ∩ M.ball r := fun hh => hyK hh.1
        rw [Set.indicator_of_notMem hyK (fun (_ : M.V) => (1 : ℝ≥0∞)),
          Set.indicator_of_notMem h (fun (_ : M.V) => (1 : ℝ≥0∞))]
    · intro y hy
      have hy' : y ∉ cluster ω (0 : M.V) ∩ M.ball r :=
        fun h => hy ((E1Sign.mem_ballF M).mpr h.2)
      exact Set.indicator_of_notMem hy' (fun (_ : M.V) => (1 : ℝ≥0∞))
  rw [← hinter]

/-- The ordinary fourth tree-moment bound at the actual source cutoff law,
for every normalized model (no `ℓ∞`-representative hypothesis). -/
theorem cutMoment_four_le (M : SourceModelData) (r : ℝ) :
    M.cutMoment 4 r ≤ 15 * (M.cutMoment 1 r) ^ 7 := by
  have hq : ∀ x y g : M.V, M.cutProb r s(x + g, y + g) = M.cutProb r s(x, y) := by
    intro x y g
    simpa only [Sym2.map_mk] using E1Sign.cutProb_shift_invariant M r g s(x, y)
  have h := TreeExpansion.FivePoint.fourth_moment_all_k_le (M.cutProb r) hq 0 (by norm_num)
  rw [SourceModelData.cutMoment, SourceModelData.cutMoment, E1Sign.cutLaw_eq]
  simp_rw [clusterVol, ← Percolation.cardFun_eq_encard]
  simpa using h

/-- Cauchy–Schwarz for the actual first-moment source numerator. -/
theorem connMass_le_cs (M : SourceModelData) (r : ℝ) :
    E1Sign.connMass M r ≤ (M.cutMoment 4 r) ^ (1 / 2 : ℝ)
      * (Analysis.I420Case2.interSecond M r) ^ (1 / 2 : ℝ) := by
  rw [connMass_eq_jointMoment_one M r]
  have h := Analysis.I420Case2.jointMoment_le_cs M 1 r
  simpa using h

/-- Strict-subcritical mean finiteness supplies every positive-radius critical
cutoff mean, using the source cutoff's strict intensity reduction. -/
theorem cutMoment_one_ne_top_of_sharpness (M : SourceModelData)
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean) {r : ℝ} (hr : 0 < r) :
    M.cutMoment 1 r ≠ ⊤ := by
  obtain ⟨t0, ht0, hlat⟩ := M.exists_lattice_spacing
  have hlt : M.betaCrit * M.cutCoeffNN t0 r < M.betaCrit := by
    calc
      M.betaCrit * M.cutCoeffNN t0 r < M.betaCrit * 1 :=
        mul_lt_mul_of_pos_left (M.cutCoeffNN_lt_one ht0 hr) hβc
      _ = M.betaCrit := mul_one M.betaCrit
  rw [← M.cutMassAt_zero_eq_cutMoment, ← M.cutMassAtBeta_betaCrit]
  exact ne_top_of_le_ne_top (hsub _ hlt)
    (M.cutMassAtBeta_le_uncutMean_coeff ht0 hlat hr M.betaCrit)

/-- The real form of (I.4.9), with the universal-tightness constant retained.
The proof uses only sharpness for finiteness, the tree fourth-moment bound,
Cauchy–Schwarz, and Corollary I.2.5 at the actual cutoff law. -/
theorem connMass_toReal_le (M : SourceModelData)
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean) {r : ℝ} (hr : 0 < r) :
    (E1Sign.connMass M r).toReal ≤
      Real.sqrt (15 * Tightness.momentConst 1 1) * (M.cutMoment 1 r).toReal ^ 4
        * Real.sqrt (M.Mr r : ℝ) := by
  have h1 : M.cutMoment 1 r ≠ ⊤ := cutMoment_one_ne_top_of_sharpness M hβc hsub hr
  have hC : 0 < Tightness.momentConst 1 1 := by
    rw [Tightness.momentConst]
    positivity
  have h4rhs : 15 * (M.cutMoment 1 r) ^ 7 ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top h1)
  have h4 : M.cutMoment 4 r ≠ ⊤ := ne_top_of_le_ne_top h4rhs (cutMoment_four_le M r)
  have h4real : (M.cutMoment 4 r).toReal ≤ 15 * (M.cutMoment 1 r).toReal ^ 7 := by
    have h := ENNReal.toReal_mono h4rhs (cutMoment_four_le M r)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] using h
  have hI := CaseTwo.interSecond_le_edian M r hr.le
  rw [← CaseTwo.Mr_eq_edianMaxVol] at hI
  have hIrhs : ENNReal.ofReal (Tightness.momentConst 1 1)
      * ENNReal.ofReal (M.Mr r : ℝ) * M.cutMoment 1 r ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h1
  have hIreal : (Analysis.I420Case2.interSecond M r).toReal ≤
      Tightness.momentConst 1 1 * (M.Mr r : ℝ) * (M.cutMoment 1 r).toReal := by
    have h := ENNReal.toReal_mono hIrhs hI
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal,
      ENNReal.toReal_ofReal] at h
    · exact h
    · positivity
    · rw [Tightness.momentConst]
      positivity
  have hIfin : Analysis.I420Case2.interSecond M r ≠ ⊤ :=
    ne_top_of_le_ne_top hIrhs hI
  have hcsrhs : (M.cutMoment 4 r) ^ (1 / 2 : ℝ)
      * (Analysis.I420Case2.interSecond M r) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h4)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hIfin)
  have hcs := ENNReal.toReal_mono hcsrhs (connMass_le_cs M r)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hcs
  have hmono : (M.cutMoment 4 r).toReal ^ (1 / 2 : ℝ)
      * (Analysis.I420Case2.interSecond M r).toReal ^ (1 / 2 : ℝ) ≤
        (15 * (M.cutMoment 1 r).toReal ^ 7) ^ (1 / 2 : ℝ) *
          (Tightness.momentConst 1 1 * (M.Mr r : ℝ) *
            (M.cutMoment 1 r).toReal) ^ (1 / 2 : ℝ) := by
    apply mul_le_mul
    · exact Real.rpow_le_rpow (by positivity) h4real (by norm_num)
    · exact Real.rpow_le_rpow (by positivity) hIreal (by norm_num)
    · positivity
    · positivity
  have hbound := hcs.trans hmono
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hbound
  refine hbound.trans (le_of_eq ?_)
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 15 * (M.cutMoment 1 r).toReal ^ 7)]
  have hfactor : 15 * (M.cutMoment 1 r).toReal ^ 7 *
      (Tightness.momentConst 1 1 * (M.Mr r : ℝ) * (M.cutMoment 1 r).toReal) =
        (15 * Tightness.momentConst 1 1) * ((M.cutMoment 1 r).toReal ^ 4) ^ 2
          * (M.Mr r : ℝ) := by ring
  rw [hfactor, Real.sqrt_mul (by positivity : 0 ≤
      (15 * Tightness.momentConst 1 1) * ((M.cutMoment 1 r).toReal ^ 4) ^ 2),
    Real.sqrt_mul (by positivity : 0 ≤ 15 * Tightness.momentConst 1 1),
    Real.sqrt_sq (by positivity : 0 ≤ (M.cutMoment 1 r).toReal ^ 4)]

/-- At `d = 3α`, the hydrodynamic condition and Lemma I.4.6 combine into
`(√(M_r)/r^α) · (r^d/|B_r|) → 0 · 1 = 0`. -/
theorem tendsto_marginal_driver (M : SourceModelData)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    Tendsto (fun r : ℝ => Real.sqrt (M.Mr r : ℝ) / r ^ M.α
      * (r ^ (M.d : ℝ) / ((M.ball r).ncard : ℝ))) atTop (𝓝 0) := by
  have hexp : ((M.d : ℝ) + M.α) / 2 = 2 * M.α := by rw [hd]; ring
  rw [Hydro, hexp] at hH
  have hsqrt0 := Real.continuous_sqrt.continuousAt.tendsto.comp hH
  rw [Real.sqrt_zero] at hsqrt0
  have hsqrt : Tendsto (fun r : ℝ => Real.sqrt ((M.Mr r : ℝ) / r ^ (2 * M.α)))
      atTop (𝓝 0) := hsqrt0.congr' (Eventually.of_forall fun r => rfl)
  have hevent : (fun r : ℝ => Real.sqrt ((M.Mr r : ℝ) / r ^ (2 * M.α))) =ᶠ[atTop]
      fun r => Real.sqrt (M.Mr r : ℝ) / r ^ M.α := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [Real.sqrt_div (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
    congr 1
    ring
  have hfirst : Tendsto (fun r : ℝ => Real.sqrt (M.Mr r : ℝ) / r ^ M.α)
      atTop (𝓝 0) := hsqrt.congr' hevent
  have hne : ∀ᶠ r : ℝ in atTop, ((M.ball r).ncard : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact_mod_cast (M.ball_ncard_pos r hr).ne'
  have hsecond0 : Tendsto ((fun r : ℝ => r ^ (M.d : ℝ)) /
      (fun r : ℝ => ((M.ball r).ncard : ℝ))) atTop (𝓝 1) := by
    simpa only [Real.rpow_natCast] using
      (Asymptotics.isEquivalent_iff_tendsto_one hne).mp M.ball_count.symm
  have hsecond : Tendsto (fun r : ℝ => r ^ (M.d : ℝ) / ((M.ball r).ncard : ℝ))
      atTop (𝓝 1) := hsecond0.congr' (Eventually.of_forall fun r => rfl)
  simpa using hfirst.mul hsecond

/-- **Final model stage of Lemma I.4.10.**  If the critical cutoff first
moment has the usual eventual upper bound `M₁ ≤ A r^α`, then `d = 3α` and
(Hydro) imply `𝓔₁,r → 0` at the actual source model.  Subcritical sharpness is
used only to make the cutoff moments finite; the upper bound is not inferred
from zero percolation. -/
theorem tendsto_cutE1_of_critical_bound (M : SourceModelData)
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M)
    {A R : ℝ} (_hA : 0 < A) (_hR : 1 ≤ R)
    (hbound : ∀ r, R ≤ r → (M.cutMoment 1 r).toReal ≤ A * r ^ M.α) :
    Tendsto (PivotFlux.cutE1 M) atTop (𝓝 0) := by
  let K : ℝ := Real.sqrt (15 * Tightness.momentConst 1 1)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hD : Tendsto (fun r : ℝ => K * A ^ 2 *
      (Real.sqrt (M.Mr r : ℝ) / r ^ M.α *
        (r ^ (M.d : ℝ) / ((M.ball r).ncard : ℝ)))) atTop (𝓝 0) := by
    simpa using (tendsto_marginal_driver M hd hH).const_mul (K * A ^ 2)
  unfold PivotFlux.cutE1
  apply squeeze_zero' ?_ ?_ hD
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have h1 := cutMoment_one_ne_top_of_sharpness M hβc hsub hr
    exact E1Sign.cE1_nonneg M r (E1Sign.cutMoment_two_ne_top_of_one M r h1)
  · filter_upwards [eventually_ge_atTop R, eventually_ge_atTop (1 : ℝ)] with r hrR hr1
    have hr0 : 0 < r := by linarith
    have h1 := cutMoment_one_ne_top_of_sharpness M hβc hsub hr0
    have h2 := E1Sign.cutMoment_two_ne_top_of_one M r h1
    have hb : 0 < ((M.ball r).ncard : ℝ) := by exact_mod_cast M.ball_ncard_pos r hr0.le
    have hm1 : 0 < (M.cutMoment 1 r).toReal := by
      have h := M.one_le_cutMoment_one_toReal r h1
      linarith
    rw [M.cutMoment_one_eq_cutMassAt] at hm1
    have hmain := (E1Sign.cE1_mem_Icc M r hr0.le h2).2
    have hconn := connMass_toReal_le M hβc hsub hr0
    rw [M.cutMoment_one_eq_cutMassAt] at hconn
    have hden : 0 < ((M.ball r).ncard : ℝ) * (M.cutMassAt r 0).toReal ^ 2 := by positivity
    have hmid : (E1Sign.connMass M r).toReal /
        (((M.ball r).ncard : ℝ) * (M.cutMassAt r 0).toReal ^ 2) ≤
          (K * (M.cutMassAt r 0).toReal ^ 4 * Real.sqrt (M.Mr r : ℝ)) /
            (((M.ball r).ncard : ℝ) * (M.cutMassAt r 0).toReal ^ 2) :=
      div_le_div_of_nonneg_right hconn hden.le
    have hup : (M.cutMassAt r 0).toReal ≤ A * r ^ M.α := by
      rw [← M.cutMoment_one_eq_cutMassAt]
      exact hbound r hrR
    have hsq : (M.cutMassAt r 0).toReal ^ 2 ≤ (A * r ^ M.α) ^ 2 :=
      pow_le_pow_left₀ hm1.le hup 2
    have hnum : K * (M.cutMassAt r 0).toReal ^ 2 * Real.sqrt (M.Mr r : ℝ) ≤
        K * (A * r ^ M.α) ^ 2 * Real.sqrt (M.Mr r : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hK) (Real.sqrt_nonneg _)
    have hexp : r ^ (M.d : ℝ) = r ^ (2 * M.α) * r ^ M.α := by
      rw [hd, ← Real.rpow_add hr0]
      congr 1
      ring
    have hrsq : (r ^ M.α) ^ 2 = r ^ (2 * M.α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
      congr 1
      ring
    calc
      VolumeMoments.cE1 (M.cutMassAt r 0).toReal (E1Sign.pairMass M r).toReal
          (E1Sign.connMass M r).toReal ((M.ball r).ncard : ℝ)
        ≤ (E1Sign.connMass M r).toReal /
            (((M.ball r).ncard : ℝ) * (M.cutMassAt r 0).toReal ^ 2) := hmain
      _ ≤ (K * (M.cutMassAt r 0).toReal ^ 4 * Real.sqrt (M.Mr r : ℝ)) /
            (((M.ball r).ncard : ℝ) * (M.cutMassAt r 0).toReal ^ 2) := hmid
      _ = K * (M.cutMassAt r 0).toReal ^ 2 * Real.sqrt (M.Mr r : ℝ) /
            ((M.ball r).ncard : ℝ) := by field_simp
      _ ≤ K * (A * r ^ M.α) ^ 2 * Real.sqrt (M.Mr r : ℝ) /
            ((M.ball r).ncard : ℝ) := div_le_div_of_nonneg_right hnum hb.le
      _ = K * A ^ 2 * (Real.sqrt (M.Mr r : ℝ) / r ^ M.α *
          (r ^ (M.d : ℝ) / ((M.ball r).ncard : ℝ))) := by
          rw [hexp, ← hrsq]
          field_simp

end PercLib.CriticalLRP.LemmaI410Model
