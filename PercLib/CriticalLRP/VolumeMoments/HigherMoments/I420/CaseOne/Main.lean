/-
Case 1 (`d > 3α`) of Proposition I.4.20 (higher-moment asymptotics),
arXiv:2508.18807v1, on the actual source model data.

Source: Proposition I.4.20.  In Case 1 (`d > 3α`) the paper proves, for every
`p ≥ 1`,
`E_{β_c,r}|K|^p ∼ (2p-3)!! (E|K|²/E|K|)^{p-1} E|K|` and hence regular variation
of index `(2p-1)α`.  The inputs are Proposition I.4.2 (Case 1) and Proposition
I.4.15 (Case 1), the exact derivative identity of Lemma I.4.1, Lemma I.2.1
(BK/Harris--FKG mass transport), and the ordinary tree-graph bound.  None of the
Case-2/Case-3 hypotheses (hydrodynamic condition, triangle condition, uncut
critical tail) is used.

`case1_moment_asymptotic_all_of_derivative` carries the exact derivative
identity and its integrability explicitly; `case1_moment_asymptotic_all_of_source`
discharges them from the accepted arbitrary-`p` integrated Russo core
(`HigherMomentRusso.exists_momOf_regularity_tail`, `ac_and_ae_cutMomentReal`).
-/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420.CaseOne.Decorrelation
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.Corner

/-!
Case 1 (`d > 3α`) of Proposition I.4.20 on the actual source model: the full
all-`p` moment asymptotics and regular variation of index `(2p-1)α`.
-/

set_option linter.hashCommand false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP

namespace CaseOne

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.VolumeMoments.HigherMoments

variable {M : SourceModelData}

/-- **Case 1 of Proposition I.4.20, second induction step.**  Given the exact
derivative identity of Lemma I.4.1 for every `p ≥ 3`, its absolute continuity and
a.e. validity on a tail, the Case-1 decorrelation (I.4.20), the first-moment
asymptotic `E|K| ∼ (α/β_c) r^α`, the second-moment asymptotic `E|K|² ∼ A r^{3α}`
and `d > 3α`, every moment satisfies
`E|K|^p ∼ (2p-3)!! (E|K|²/E|K|)^{p-1} E|K|` and is regularly varying of index
`(2p-1)α`. -/
theorem case1_moment_asymptotic_all_of_derivative (M : SourceModelData) {A : ℝ} (hA : 0 < A)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (h2 : Tendsto (fun r : ℝ => M.case1Mom 2 r / (A * r ^ (3 * M.α))) atTop (𝓝 1))
    {r₀ : ℝ} (_hr₀ : 0 < r₀) (h3α : 3 * M.α < (M.d : ℝ))
    (hSm : ∀ p : ℕ, 3 ≤ p → Measurable (fun r =>
      ((M.betaCrit : ℝ) * |deriv M.K r|) *
        ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) * M.case1Mixed p ℓ r))
    (hac : ∀ p : ℕ, 3 ≤ p → Analysis.AE.AbsolutelyContinuousOnTail
      (fun r => M.case1Mom p r) r₀)
    (hderiv : ∀ p : ℕ, 3 ≤ p → ∀ᵐ r ∂(volume.restrict (Set.Ici r₀)),
      HasDerivAt (fun s => M.case1Mom p s)
        (((M.betaCrit : ℝ) * |deriv M.K r|) *
          ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) * M.case1Mixed p ℓ r) r) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => M.case1Mom p r /
        mixedMoment p (fun m r => M.case1Mom m r) r) atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop (fun r => M.case1Mom p r)
        ((2 * (p : ℝ) - 1) * M.α) := by
  have hβ : (M.betaCrit : ℝ) ≠ 0 := M.betaCrit_coe_ne_zero_of_hP hP
  have h2RV : Analysis.RegularlyVaryingAtTop (fun r => M.case1Mom 2 r) (3 * M.α) :=
    Analysis.regularlyVaryingAtTop_of_tendsto_div hA.ne' h2
  refine secondInduction_all_of_three
    (mom := fun m r => M.case1Mom m r)
    (A := fun p ℓ r => M.case1Mixed p ℓ r)
    (Bcard := fun _ r => ((M.case1BallF r).card : ℝ))
    (c := fun _ r => (M.betaCrit : ℝ) * |deriv M.K r|)
    M.hα (M.momOf_pos_of_hP hP) (M.momOf_measurable_one_two hP).1
    (M.momOf_measurable_one_two hP).2 (M.momOf_one_regularlyVarying M.hα hβ hP) h2RV
    (fun _ _ r hr => I420Case3.ballCard_pos M hr) ?_ ?_ (r₀ := r₀) ?_ ?_ ?_ ?_ ?_ ?_
  · -- mass transport `A_{p-1} = A_0`
    intro p hp r _
    have hp1 : 1 ≤ p := by omega
    have hpred : p - (p - 1) = 1 := by omega
    change M.case1Mixed p (p - 1) r = M.case1Mixed p 0 r
    simp only [SourceModelData.case1Mixed, Nat.sub_add_cancel hp1, hpred, zero_add,
      Nat.sub_zero]
    exact (I420Case3.mixedExclR_cutProb_swap M r 1 p _).symm
  · -- measurability of the moment family
    intro p hp
    exact Orchestration.momOf_measurable_all_of_hP M hP p
  · -- measurability of the exact derivative
    intro p hp
    simpa only [SourceModelData.case1Mixed] using hSm p hp
  · -- absolute continuity on the tail
    intro p hp
    exact hac p hp
  · -- the a.e. derivative identity
    intro p hp
    simpa only [SourceModelData.case1Mixed] using hderiv p hp
  · -- endpoint decorrelation `ℓ = 0`
    intro p hp
    have h := case1_decorrelation_source (M := M) hP hA h2 h3α (p := p) (ℓ := 0) hp (by omega)
    simpa only [SourceModelData.case1Mixed, SourceModelData.case1Prod, Nat.sub_zero]
      using h
  · -- middle decorrelation `1 ≤ ℓ ≤ p - 2`
    intro p hp ℓ hℓ1 hℓ2
    have h := case1_decorrelation_source (M := M) hP hA h2 h3α (p := p) (ℓ := ℓ) hp (by omega)
    simpa only [SourceModelData.case1Mixed, SourceModelData.case1Prod] using h
  · -- the first-moment normalization `r β_c |K'(r)| |B_r| E|K| → α`
    intro p hp
    exact tendsto_higherMoment_normalization M hP

/-- **Case 1 of Proposition I.4.20 on the paper's own Case-1 hypotheses.**

The only retained inputs are the Case-1 first-moment asymptotic (Proposition
I.4.2), the Case-1 second-moment asymptotic `E_{β_c,r}|K|² ∼ A r^{3α}`
(Proposition I.4.15) and `d > 3α`.  The exact higher-moment derivative identity
(Lemma I.4.1) and its absolute continuity / a.e. validity are discharged from
the integrated Russo core. -/
theorem case1_moment_asymptotic_all_of_source (M : SourceModelData) {A : ℝ} (hA : 0 < A)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (h2 : Tendsto (fun r : ℝ => M.case1Mom 2 r / (A * r ^ (3 * M.α))) atTop (𝓝 1))
    (h3α : 3 * M.α < (M.d : ℝ)) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => M.case1Mom p r /
        mixedMoment p (fun m r => M.case1Mom m r) r) atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop (fun r => M.case1Mom p r)
        ((2 * (p : ℝ) - 1) * M.α) := by
  let := Encodable.ofCountable (Sym2 M.V)
  obtain ⟨R, hR⟩ := Orchestration.Smwyvlg99M1.exists_coeffRHS_bound_of_deriv_decay M
  have hR1 : R ≤ max R 1 := le_max_left _ _
  have hr₀ : (0 : ℝ) < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine case1_moment_asymptotic_all_of_derivative M hA hP h2 hr₀ h3α ?_ ?_ ?_
  · -- measurability of the exact derivative, from the integrated Russo core
    intro p hp3
    obtain ⟨Q, _hQpos, hQ⟩ := HigherMomentRusso.exists_momOf_regularity_tail M p (by omega)
      (HigherMomentRusso.cutMoment_add_two_ne_top_of_firstMoment_asymptotic M p hP)
      Percolation.edgeExhaustion Percolation.edgeExhaustion_mono Percolation.edgeExhaustion_cover
    have hmarked := (hQ (max Q (max R 1)) (le_max_left _ _) (by positivity)).1
    have hfun : (fun r => ((M.betaCrit : ℝ) * |deriv M.K r|) *
        ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) * M.case1Mixed p ℓ r)
        = HigherMomentRusso.markedDeriv M p := by
      funext r
      rw [HigherMomentRusso.markedDeriv, HigherMomentRusso.excludedSumReal]
      rfl
    rw [hfun]
    exact hmarked
  · -- absolute continuity on the tail
    intro p hp3 R' hR'
    obtain ⟨C, hC0, hC⟩ := hR (max R 1) R' hR1 hr₀ hR'
    have h := (HigherMomentRusso.ac_and_ae_cutMomentReal M p (by omega) hr₀ hR'
      Percolation.edgeExhaustion Percolation.edgeExhaustion_mono Percolation.edgeExhaustion_cover
      (HigherMomentRusso.cutMoment_add_two_ne_top_of_firstMoment_asymptotic M p hP (R' + 1)
        (by linarith)) hC0 hC).1
    simpa only [I420Case3.momOf_cutProb_eq_toReal_cutMoment, SourceModelData.cutMomentReal,
      SourceModelData.case1Mom] using h
  · -- the a.e. derivative identity
    intro p hp3
    have hall : ∀ n : ℕ, ∀ᵐ t ∂volume, t ∈ Set.Ioo (max R 1) (max R 1 + n) →
        HasDerivAt (fun r => M.case1Mom p r)
          (((M.betaCrit : ℝ) * |deriv M.K t|) *
            ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) * M.case1Mixed p ℓ t) t := by
      intro n
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      have hn : max R 1 ≤ max R 1 + (n : ℝ) := by linarith
      obtain ⟨C, hC0, hC⟩ := hR (max R 1) (max R 1 + n) hR1 hr₀ hn
      have hae := (HigherMomentRusso.ac_and_ae_cutMomentReal M p (by omega) hr₀ hn
        Percolation.edgeExhaustion Percolation.edgeExhaustion_mono Percolation.edgeExhaustion_cover
        (HigherMomentRusso.cutMoment_add_two_ne_top_of_firstMoment_asymptotic M p hP
          (max R 1 + n + 1) (by positivity)) hC0 hC).2
      filter_upwards [hae] with t ht hmem
      have hpos : 0 < t := lt_trans hr₀ hmem.1
      have hft : M.cutMoment (p + 2) t ≠ ⊤ :=
        HigherMomentRusso.cutMoment_add_two_ne_top_of_firstMoment_asymptotic M p hP t hpos
      have hbase := ht hmem
      have hderivEq : HigherMomentRusso.rhsScalar M p t
          = ((M.betaCrit : ℝ) * |deriv M.K t|) *
            ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) * M.case1Mixed p ℓ t := by
        rw [← HigherMomentRusso.markedDeriv_eq_rhsScalar M p hpos hft,
          HigherMomentRusso.markedDeriv, HigherMomentRusso.excludedSumReal]
        rfl
      have hfun : (fun r => M.cutMomentReal p r) = fun r => M.case1Mom p r := by
        funext r
        rw [SourceModelData.cutMomentReal, ← SourceModelData.case1Mom_eq_toReal_cutMoment]
      rw [hfun, hderivEq] at hbase
      exact hbase
    rw [ae_restrict_iff' measurableSet_Ici]
    have hne : ∀ᵐ t : ℝ, t ≠ max R 1 := by
      rw [ae_iff]
      simp
    filter_upwards [MeasureTheory.ae_all_iff.mpr hall, hne] with t ht htr hmem
    have hlt : max R 1 < t := lt_of_le_of_ne hmem (Ne.symm htr)
    obtain ⟨n, hn⟩ := exists_nat_gt (t - max R 1)
    exact ht n ⟨hlt, by linarith⟩

/-- **Case 1 of Proposition I.4.20 from the Case-1 hypotheses of Propositions
I.4.2 and I.4.15.**  The second-moment asymptotic of Proposition I.4.15 in Case
1 (`tendsto_div_two_of_caseOne_source`, whose only non-structural extra input is
the log-integrability of the normalised first-moment error `H_r`) supplies the
constant `A > 0`; no other input is added. -/
theorem case1_moment_asymptotic_all_of_hypotheses (M : SourceModelData)
    (h3α : 3 * M.α < (M.d : ℝ))
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hHlog : Analysis.LogarithmicallyIntegrable M.p2H) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => M.case1Mom p r /
        mixedMoment p (fun m r => M.case1Mom m r) r) atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop (fun r => M.case1Mom p r)
        ((2 * (p : ℝ) - 1) * M.α) := by
  obtain ⟨A, hA, hlim⟩ := CaseOne.tendsto_div_two_of_caseOne_source M M.hα h3α hP hHlog
  have h2 : Tendsto (fun r : ℝ => M.case1Mom 2 r / (A * r ^ (3 * M.α))) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun r : ℝ => (M.case1Mom 2 r / r ^ (3 * M.α)) / A)
        atTop (𝓝 (A / A)) := hlim.div_const A
    rw [div_self hA.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrpow : r ^ (3 * M.α) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
    have hA0 : A ≠ 0 := hA.ne'
    rw [M.case1Mom_eq_toReal_cutMoment]
    field_simp
  exact case1_moment_asymptotic_all_of_source M hA hP h2 h3α

/-- **The paper's display of Proposition I.4.20 in Case 1**, with `(2p-3)!!`
written as `VolumeMoments.M (p-1)` and the ratio `E|K|²/E|K|` explicit:
`E_{β_c,r}|K|^p ∼ (2p-3)!! (E|K|²/E|K|)^{p-1} E|K|`. -/
theorem case1_moment_asymptotic_I420_display (M : SourceModelData) {A : ℝ} (hA : 0 < A)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (h2 : Tendsto (fun r : ℝ => M.case1Mom 2 r / (A * r ^ (3 * M.α))) atTop (𝓝 1))
    (h3α : 3 * M.α < (M.d : ℝ)) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => M.case1Mom p r /
        ((VolumeMoments.M (p - 1) : ℝ) *
          ((M.case1Mom 2 r / M.case1Mom 1 r) ^ ((p : ℝ) - 1) * M.case1Mom 1 r)))
        atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop (fun r => M.case1Mom p r)
        ((2 * (p : ℝ) - 1) * M.α) := by
  intro p hp
  obtain ⟨h1, h2'⟩ := case1_moment_asymptotic_all_of_source M hA hP h2 h3α p hp
  refine ⟨?_, h2'⟩
  refine h1.congr' ?_
  filter_upwards with r
  simp only [VolumeMoments.HigherMoments.mixedMoment, VolumeMoments.HigherMoments.momentRatio,
    VolumeMoments.HigherMoments.dblFact, VolumeMoments.M]
  ring

/-- **Proposition I.4.20 in Case 1 (`d > 3α`), on the paper's own hypothesis set.**

The retained inputs are exactly the paper's:

* `h3α : 3α < d` — the Case-1 condition of Proposition I.4.2;
* `hP` — the first assertion of Proposition I.4.2 in Case 1,
  `E_{β_c,r}|K| ∼ (α/β_c) r^α`;
* `hHlog` — the second assertion of Proposition I.4.2 in Case 1,
  `∫^∞ |H_r| dr/r < ∞` for `H_r = (β_c/α) r^{-α} E_{β_c,r}|K| − 1`
  (the `p2H` of the model).

The conclusion is the paper's display for every `p ≥ 1`, together with regular
variation of index `(2p−1)α`.  Proposition I.4.15 in Case 1 (the two-sided
second-moment asymptotic, needed for the lower order bounds) is *derived* here
by `CaseOne.tendsto_div_two_of_caseOne_source`; the exact derivative identity of
Lemma I.4.1, its absolute continuity and a.e. validity are discharged by the
integrated Russo core. -/
theorem propositionI420_caseOne (M : SourceModelData)
    (h3α : 3 * M.α < (M.d : ℝ))
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hHlog : Analysis.LogarithmicallyIntegrable M.p2H) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => M.case1Mom p r /
        ((VolumeMoments.M (p - 1) : ℝ) *
          ((M.case1Mom 2 r / M.case1Mom 1 r) ^ ((p : ℝ) - 1) * M.case1Mom 1 r)))
        atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop (fun r => M.case1Mom p r)
        ((2 * (p : ℝ) - 1) * M.α) := by
  obtain ⟨A, hA, hlim⟩ := CaseOne.tendsto_div_two_of_caseOne_source M M.hα h3α hP hHlog
  have h2 : Tendsto (fun r : ℝ => M.case1Mom 2 r / (A * r ^ (3 * M.α))) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun r : ℝ => (M.case1Mom 2 r / r ^ (3 * M.α)) / A)
        atTop (𝓝 (A / A)) := hlim.div_const A
    rw [div_self hA.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrpow : r ^ (3 * M.α) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
    have hA0 : A ≠ 0 := hA.ne'
    rw [M.case1Mom_eq_toReal_cutMoment]
    field_simp
  exact case1_moment_asymptotic_I420_display M hA hP h2 h3α

#print axioms case1_moment_asymptotic_all_of_derivative
#print axioms case1_moment_asymptotic_all_of_source
#print axioms case1_moment_asymptotic_all_of_hypotheses
#print axioms case1_moment_asymptotic_I420_display
#print axioms propositionI420_caseOne

end CaseOne

end PercLib.CriticalLRP
