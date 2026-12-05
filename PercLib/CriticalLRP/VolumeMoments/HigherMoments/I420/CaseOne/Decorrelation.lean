/-
Case 1 (`d > 3α`) of Proposition I.4.20: the decorrelation estimate (I.4.20).

Source: Hutchcroft, arXiv:2508.18807v1, proof of Proposition I.4.20, Case 1.
The excluded mixed marked expectation satisfies
`0 ≤ |B_r| E|K|^{ℓ+1} E|K|^{p-ℓ} − A_ℓ(r) ≤ E[|K|^{p+1} #(K ∩ B_r)] ≤ E|K|^{p+2}`,
and on Case 1 the last term is `⪯ r^{(2p+3)α}` while the product factor is
`≍ r^{d+2pα}`, with `d + 2pα > (2p+3)α` because `d > 3α`.

The two probabilistic halves are the proved BK/Harris--FKG bounds of
`I420Case1`; the order bounds are `Case1.Order`; the squeeze is real analysis.
-/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420.CaseOne.Order

/-!
The Case-1 decorrelation estimate (I.4.20) of Proposition I.4.20 at the
actual cutoff law.
-/

set_option linter.hashCommand false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP

namespace CaseOne

open PercLib.CriticalLRP.Orchestration

variable {M : SourceModelData}

/-- **The Case-1 squeeze, eventual form.**  If eventually `A ≤ P`,
`P − A ≤ W`, `W ≤ C r^γ` and `c r^δ ≤ P` with `γ < δ`, then `A/P → 1`. -/
theorem ratio_tendsto_one_of_eventually_window {A P W : ℝ → ℝ} {γ δ C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hγδ : γ < δ)
    (hAP : ∀ᶠ r : ℝ in atTop, A r ≤ P r)
    (hdiff : ∀ᶠ r : ℝ in atTop, P r - A r ≤ W r)
    (hW : ∀ᶠ r : ℝ in atTop, W r ≤ C * r ^ γ)
    (hP : ∀ᶠ r : ℝ in atTop, c * r ^ δ ≤ P r) :
    Tendsto (fun r => A r / P r) atTop (𝓝 1) := by
  have hpos : ∀ᶠ r : ℝ in atTop, 0 < P r := by
    filter_upwards [hP, eventually_gt_atTop (0 : ℝ)] with r hp hr
    exact lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hr δ)) hp
  have hupper : ∀ᶠ r : ℝ in atTop, (P r - A r) / P r ≤ (C / c) * r ^ (γ - δ) := by
    filter_upwards [hdiff, hW, hP, hpos, eventually_gt_atTop (0 : ℝ)] with r hd hw hp hPr hr
    have hPr' : 0 < P r := hPr
    have hstep1 : (P r - A r) / P r ≤ W r / P r :=
      div_le_div_of_nonneg_right hd hPr'.le
    have hcd : 0 < c * r ^ δ := mul_pos hc (Real.rpow_pos_of_pos hr δ)
    have hstep2 : W r / P r ≤ (C * r ^ γ) / (c * r ^ δ) :=
      div_le_div₀ (mul_nonneg hC (Real.rpow_nonneg (le_of_lt hr) γ)) hw hcd hp
    have hstep3 : (C * r ^ γ) / (c * r ^ δ) = (C / c) * r ^ (γ - δ) := by
      rw [Real.rpow_sub hr, div_mul_div_comm]
    rw [hstep3] at hstep2
    exact le_trans hstep1 hstep2
  have hlim : Tendsto (fun r : ℝ => (C / c) * r ^ (γ - δ)) atTop (𝓝 0) := by
    have hy : 0 < δ - γ := by linarith
    have h := (tendsto_rpow_neg_atTop hy).const_mul (C / c)
    have hfun : (fun r : ℝ => (C / c) * r ^ (-(δ - γ))) = fun r : ℝ => (C / c) * r ^ (γ - δ) := by
      funext r
      rw [neg_sub]
    rw [hfun] at h
    simpa using h
  have hlow : Tendsto (fun r : ℝ => 1 - (C / c) * r ^ (γ - δ)) atTop (𝓝 1) := by
    have h1c : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using h1c.sub hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hupper, hpos] with r hu hPr
    have hPr' : 0 < P r := hPr
    have hkey : 1 - (P r - A r) / P r = A r / P r := by
      field_simp
      ring
    linarith [hu, hkey.le, hkey.ge]
  · filter_upwards [hAP, hpos] with r ha hPr
    exact (div_le_one hPr).mpr ha

/-- The source ball's cardinality grows at least like `(1/2) r^d` (Lemma I.4.6). -/
theorem eventually_case1BallF_card_ge :
    ∀ᶠ r : ℝ in atTop, (1 / 2 : ℝ) * r ^ M.d ≤ ((M.case1BallF r).card : ℝ) := by
  have h := Analysis.I420Case2.ballCard_eventually_ge M (c := (1 / 2)) (by norm_num)
  filter_upwards [h] with r hr
  have hcard : ((M.case1BallF r).card : ℝ) = ((M.ball r).ncard : ℝ) := by
    rw [SourceModelData.case1BallF]
    exact_mod_cast E1Sign.card_ballF M r
  have hbc : Analysis.I420Case2.ballCard M r = ((M.ball r).ncard : ℝ) := rfl
  rw [hcard, ← hbc]
  exact hr

/-- **Case 1 of Proposition I.4.20, decorrelation (I.4.20).**

For `3 ≤ p` and `ℓ < p`, the excluded mixed marked expectation is asymptotic to
its product factor: `A_ℓ(r) / (|B_r| E|K|^{ℓ+1} E|K|^{p-ℓ}) → 1`.

The probabilistic inputs are exactly the proved BK and Harris--FKG halves of
Lemma I.2.1 at the actual cutoff law; the order inputs are `E|K| ≍ r^α`,
`E|K|² ≍ r^{3α}` (Propositions I.4.2 and I.4.15 in Case 1) and the ordinary
tree-graph bound. -/
theorem case1_decorrelation_source
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    {A : ℝ} (hA : 0 < A)
    (h2 : Tendsto (fun r : ℝ => M.case1Mom 2 r / (A * r ^ (3 * M.α))) atTop (𝓝 1))
    (h3α : 3 * M.α < (M.d : ℝ)) {p ℓ : ℕ} (hp : 3 ≤ p) (hℓ : ℓ < p) :
    Tendsto (fun r => M.case1Mixed p ℓ r / M.case1Prod p ℓ r) atTop (𝓝 1) := by
  let := Encodable.ofCountable (Sym2 M.V)
  have h1 : ∀ r : ℝ, M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP
  have hfin : ∀ (m : ℕ) (r : ℝ), I420Case1.powMomentAt (M.cutProb r) m (0 : M.V) ≠ ⊤ := by
    intro m r
    rw [M.powMomentAt_cutProb_eq_cutMoment]
    exact cutMoment_ne_top_of_one M r (h1 r) m
  have hhom : ∀ (r : ℝ) (y : M.V), y ∈ M.case1BallF r →
      I420Case1.powMomentAt (M.cutProb r) (p - ℓ) y =
        I420Case1.powMomentAt (M.cutProb r) (p - ℓ) (0 : M.V) :=
    fun r y _ => I420Case3.powMomentAt_cutProb_apply_eq_zero M r (p - ℓ) y
  have hab : ℓ + 1 + (p - ℓ) = p + 1 := by omega
  have hab' : ℓ + 1 + (p - ℓ) + 1 = p + 2 := by omega
  have hprodval : ∀ r : ℝ,
      (I420Case1.prodFactor (M.cutProb r) (0 : M.V) (ℓ + 1) (p - ℓ) (M.case1BallF r)).toReal
        = M.case1Prod p ℓ r := by
    intro r
    rw [I420Case1.prodFactor_toReal (M.cutProb r) (0 : M.V) (ℓ + 1) (p - ℓ)
      (M.case1BallF r) (hhom r)]
    simp only [SourceModelData.case1Prod, SourceModelData.case1Mom, I420Case3.momOf]
  have htopall : ∀ r : ℝ,
      I420Case1.prodFactor (M.cutProb r) (0 : M.V) (ℓ + 1) (p - ℓ) (M.case1BallF r) ≠ ⊤ := by
    intro r
    exact I420Case3.prodFactor_ne_top (hfin (ℓ + 1) r) (fun y hy => by
      rw [hhom r y hy]; exact hfin (p - ℓ) r)
  have hwintop : ∀ r : ℝ,
      I420Case1.windowMoment (M.cutProb r) (0 : M.V) (p + 1) (M.case1BallF r) ≠ ⊤ := by
    intro r
    apply I420Case1.windowMoment_ne_top
    rw [show p + 1 + 1 = p + 2 by omega]
    exact hfin (p + 2) r
  have hAP : ∀ᶠ r : ℝ in atTop, M.case1Mixed p ℓ r ≤ M.case1Prod p ℓ r := by
    filter_upwards with r
    have hle := I420Case1.mixedExcl_toReal_le_prodFactor_toReal
      (π := M.cutProb r) (E1Sign.cutProb_lt_one M r)
      (Percolation.edgeExhaustion (E := Sym2 M.V)) Percolation.edgeExhaustion_mono
      Percolation.edgeExhaustion_cover (0 : M.V) (ℓ + 1) (p - ℓ) (M.case1BallF r)
      (htopall r)
    rwa [hprodval r] at hle
  have hdiff : ∀ᶠ r : ℝ in atTop, M.case1Prod p ℓ r - M.case1Mixed p ℓ r ≤
      (I420Case1.windowMoment (M.cutProb r) (0 : M.V) (p + 1) (M.case1BallF r)).toReal := by
    filter_upwards with r
    have hdisc := I420Case1.discrepancy_toReal (π := M.cutProb r) (E1Sign.cutProb_lt_one M r)
      (Percolation.edgeExhaustion (E := Sym2 M.V)) Percolation.edgeExhaustion_mono
      Percolation.edgeExhaustion_cover (0 : M.V) (ℓ + 1) (p - ℓ) (M.case1BallF r)
      (htopall r) (by rw [hab]; exact hwintop r)
    simpa only [hprodval r, hab, SourceModelData.case1Mixed, I420Case1.mixedExclR] using hdisc
  obtain ⟨Cw, hCwpos, hCw⟩ := exists_eventually_case1Mom_le (M := M) hP (m := p + 2) (by omega)
  have hW : ∀ᶠ r : ℝ in atTop,
      (I420Case1.windowMoment (M.cutProb r) (0 : M.V) (p + 1) (M.case1BallF r)).toReal
        ≤ Cw * r ^ ((2 * (p : ℝ) + 3) * M.α) := by
    filter_upwards [hCw] with r hr
    have hle : I420Case1.windowMoment (M.cutProb r) (0 : M.V) (p + 1) (M.case1BallF r)
        ≤ I420Case1.powMomentAt (M.cutProb r) (p + 2) (0 : M.V) := by
      have h := I420Case1.windowMoment_le_powMoment (M.cutProb r) (0 : M.V) (p + 1)
        (M.case1BallF r)
      rwa [show p + 1 + 1 = p + 2 by omega] at h
    have hmono := ENNReal.toReal_mono (hfin (p + 2) r) hle
    have hval : (I420Case1.powMomentAt (M.cutProb r) (p + 2) (0 : M.V)).toReal
        = M.case1Mom (p + 2) r := rfl
    rw [hval] at hmono
    have hexp2 : ((2 * ((p + 2 : ℕ) : ℝ) - 1) * M.α) = ((2 * (p : ℝ) + 3) * M.α) := by
      push_cast
      ring
    rw [hexp2] at hr
    exact le_trans hmono hr
  obtain ⟨cm1, hcm1pos, hcm1⟩ := exists_eventually_case1Mom_ge (M := M) hP hA h2
    (m := ℓ + 1) (by omega)
  obtain ⟨cm2, hcm2pos, hcm2⟩ := exists_eventually_case1Mom_ge (M := M) hP hA h2
    (m := p - ℓ) (by omega)
  have hexp : 2 * ((ℓ : ℝ) + 1) - 1 + (2 * ((p - ℓ : ℕ) : ℝ) - 1) = 2 * (p : ℝ) := by
    have hℓp : (ℓ : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt hℓ
    have hcast : ((p - ℓ : ℕ) : ℝ) = (p : ℝ) - ℓ := by
      rw [Nat.cast_sub (le_of_lt hℓ)]
    rw [hcast]
    ring
  have hPbound : ∀ᶠ r : ℝ in atTop,
      (1 / 2 * cm1 * cm2) * r ^ ((M.d : ℝ) + 2 * (p : ℝ) * M.α) ≤ M.case1Prod p ℓ r := by
    filter_upwards [hcm1, hcm2, eventually_case1BallF_card_ge (M := M),
      eventually_gt_atTop (0 : ℝ)] with r hge1 hge2 hball hr
    have e1 : ((2 * ((ℓ + 1 : ℕ) : ℝ) - 1) * M.α) = ((2 * ((ℓ : ℝ) + 1) - 1) * M.α) := by
      push_cast
      ring
    have e2 : ((2 * ((p - ℓ : ℕ) : ℝ) - 1) * M.α) = ((2 * ((p : ℝ) - ℓ) - 1) * M.α) := by
      rw [Nat.cast_sub (le_of_lt hℓ)]
    have hge1' : cm1 * r ^ ((2 * ((ℓ : ℝ) + 1) - 1) * M.α) ≤ M.case1Mom (ℓ + 1) r := by
      simpa only [e1] using hge1
    have hge2' : cm2 * r ^ ((2 * ((p : ℝ) - ℓ) - 1) * M.α) ≤ M.case1Mom (p - ℓ) r := by
      simpa only [e2] using hge2
    have hmom1nn : (0 : ℝ) ≤ M.case1Mom (ℓ + 1) r := by
      rw [M.case1Mom_eq_toReal_cutMoment]; exact ENNReal.toReal_nonneg
    have hmom2nn : (0 : ℝ) ≤ M.case1Mom (p - ℓ) r := by
      rw [M.case1Mom_eq_toReal_cutMoment]; exact ENNReal.toReal_nonneg
    have hb1 : (0 : ℝ) ≤ cm1 * r ^ ((2 * ((ℓ : ℝ) + 1) - 1) * M.α) := by positivity
    have hb2 : (0 : ℝ) ≤ cm2 * r ^ ((2 * ((p : ℝ) - ℓ) - 1) * M.α) := by positivity
    have hballr : (1 / 2 : ℝ) * r ^ (M.d : ℝ) ≤ ((M.case1BallF r).card : ℝ) := by
      have h' : r ^ (M.d : ℝ) = r ^ M.d := Real.rpow_natCast r M.d
      rw [h']
      exact hball
    have hstep1 : (1 / 2 : ℝ) * r ^ (M.d : ℝ) * (cm1 * r ^ ((2 * ((ℓ : ℝ) + 1) - 1) * M.α))
        ≤ ((M.case1BallF r).card : ℝ) * M.case1Mom (ℓ + 1) r :=
      mul_le_mul hballr hge1' hb1 (by positivity)
    have hstep2 : (1 / 2 : ℝ) * r ^ (M.d : ℝ) * (cm1 * r ^ ((2 * ((ℓ : ℝ) + 1) - 1) * M.α))
          * (cm2 * r ^ ((2 * ((p : ℝ) - ℓ) - 1) * M.α))
        ≤ ((M.case1BallF r).card : ℝ) * M.case1Mom (ℓ + 1) r * M.case1Mom (p - ℓ) r :=
      mul_le_mul hstep1 hge2' hb2 (by positivity)
    have hstep0 : (1 / 2 * cm1 * cm2) * r ^ ((M.d : ℝ) + 2 * (p : ℝ) * M.α)
        = (1 / 2 : ℝ) * r ^ (M.d : ℝ) * (cm1 * r ^ ((2 * ((ℓ : ℝ) + 1) - 1) * M.α))
            * (cm2 * r ^ ((2 * ((p : ℝ) - ℓ) - 1) * M.α)) := by
      have hs1 : r ^ ((M.d : ℝ) + (2 * ((ℓ : ℝ) + 1) - 1) * M.α)
          = r ^ (M.d : ℝ) * r ^ ((2 * ((ℓ : ℝ) + 1) - 1) * M.α) :=
        Real.rpow_add hr _ _
      have hs2 : r ^ ((M.d : ℝ) + (2 * ((ℓ : ℝ) + 1) - 1) * M.α
            + (2 * ((p : ℝ) - ℓ) - 1) * M.α)
          = r ^ ((M.d : ℝ) + (2 * ((ℓ : ℝ) + 1) - 1) * M.α)
            * r ^ ((2 * ((p : ℝ) - ℓ) - 1) * M.α) :=
        Real.rpow_add hr _ _
      have hexpfull : (M.d : ℝ) + (2 * ((ℓ : ℝ) + 1) - 1) * M.α
            + (2 * ((p : ℝ) - ℓ) - 1) * M.α = (M.d : ℝ) + 2 * (p : ℝ) * M.α := by
        have hab2 : 2 * ((ℓ : ℝ) + 1) - 1 + (2 * ((p : ℝ) - ℓ) - 1) = 2 * (p : ℝ) := by ring
        nlinarith [hab2]
      calc (1 / 2 * cm1 * cm2) * r ^ ((M.d : ℝ) + 2 * (p : ℝ) * M.α)
          = (1 / 2 * cm1 * cm2) * r ^ ((M.d : ℝ) + (2 * ((ℓ : ℝ) + 1) - 1) * M.α
              + (2 * ((p : ℝ) - ℓ) - 1) * M.α) := by
            rw [hexpfull]
        _ = (1 / 2 * cm1 * cm2) * (r ^ (M.d : ℝ) * r ^ ((2 * ((ℓ : ℝ) + 1) - 1) * M.α)
              * r ^ ((2 * ((p : ℝ) - ℓ) - 1) * M.α)) := by
            rw [hs2, hs1]
        _ = (1 / 2 : ℝ) * r ^ (M.d : ℝ) * (cm1 * r ^ ((2 * ((ℓ : ℝ) + 1) - 1) * M.α))
              * (cm2 * r ^ ((2 * ((p : ℝ) - ℓ) - 1) * M.α)) := by
            ring
    rw [hstep0]
    calc (1 / 2 : ℝ) * r ^ (M.d : ℝ) * (cm1 * r ^ ((2 * ((ℓ : ℝ) + 1) - 1) * M.α))
          * (cm2 * r ^ ((2 * ((p : ℝ) - ℓ) - 1) * M.α))
        ≤ ((M.case1BallF r).card : ℝ) * M.case1Mom (ℓ + 1) r * M.case1Mom (p - ℓ) r := hstep2
      _ = M.case1Prod p ℓ r := by
          simp only [SourceModelData.case1Prod]
          ring
  exact ratio_tendsto_one_of_eventually_window hCwpos.le
    (by positivity : (0 : ℝ) < 1 / 2 * cm1 * cm2)
    (by nlinarith : (2 * (p : ℝ) + 3) * M.α < (M.d : ℝ) + 2 * (p : ℝ) * M.α)
    hAP hdiff hW hPbound

end CaseOne

end PercLib.CriticalLRP
