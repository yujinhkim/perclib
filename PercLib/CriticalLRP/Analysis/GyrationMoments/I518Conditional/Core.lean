module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I518Conditional.Defs

/-!
# Finite coefficient and normalized-error assembly

The main analytic lemma is a finite convex-combination argument. Coefficient
errors are allowed to differ at every trinomial index, but each tends to zero;
the restored residual is normalized by the actual source right-hand side. The
argument never cancels an infinite expectation and does not require any
lower-moment asymptotic.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators Topology

namespace PercLib.CriticalLRP.I518.ConditionalAssembly

open PercLib.CriticalLRP Orchestration I518.SourceModelData

private theorem abs_weight_mul_le {A D e : ℝ} (hA : 0 ≤ A) (hAD : A ≤ D)
    (hD : 0 < D) : |A / D * e| ≤ |e| := by
  have hw0 : 0 ≤ A / D := div_nonneg hA hD.le
  have hw1 : A / D ≤ 1 := (div_le_one hD).2 hAD
  rw [abs_mul, abs_of_nonneg hw0]
  simpa using mul_le_mul_of_nonneg_right hw1 (abs_nonneg e)

/-- **Finite coefficient/error ratio assembly.** Let `D` be the sum of a
nonnegative main term and the displayed two-level finite family. If each term
is restored with its own multiplicative error tending to zero, and the signed
residual normalized by `D` tends to zero, then the restored sum is asymptotic
to `D`. No uniformity in `p` is needed: `p` is fixed, as in the source. -/
theorem tendsto_ratio_one_of_finite_restoration (p : ℕ)
    (B D A0 E : ℝ → ℝ) (A e : ℕ → ℕ → ℝ → ℝ) (e0 : ℝ → ℝ)
    (hdecomp : ∀ᶠ r : ℝ in atTop, B r = A0 r * (1 + e0 r) +
      (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
        A a b r * (1 + e a b r)) + E r)
    (hden : ∀ᶠ r : ℝ in atTop, D r = A0 r +
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a), A a b r)
    (hA0 : ∀ᶠ r : ℝ in atTop, 0 ≤ A0 r)
    (hA : ∀ᶠ r : ℝ in atTop, ∀ a b, 0 ≤ A a b r)
    (hD : ∀ᶠ r : ℝ in atTop, 0 < D r)
    (he0 : Tendsto e0 atTop (𝓝 0))
    (he : ∀ a b, Tendsto (e a b) atTop (𝓝 0))
    (hE : Tendsto (fun r => E r / D r) atTop (𝓝 0)) :
    Tendsto (fun r => B r / D r) atTop (𝓝 1) := by
  have he0abs : Tendsto (fun r => |e0 r|) atTop (𝓝 0) := by
    simpa using he0.abs
  have heabs (a b : ℕ) : Tendsto (fun r => |e a b r|) atTop (𝓝 0) := by
    simpa using (he a b).abs
  have hinner (a : ℕ) : Tendsto (fun r : ℝ =>
      ∑ b ∈ Finset.range (p + 1 - a), |e a b r|) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.range (p + 1 - a))
      (f := fun b r => |e a b r|) (a := fun _ => (0 : ℝ))
      (fun b hb => heabs a b)
    simpa using h
  have hsum : Tendsto (fun r : ℝ =>
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a), |e a b r|)
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.range (p + 1))
      (f := fun a r => ∑ b ∈ Finset.range (p + 1 - a), |e a b r|)
      (a := fun _ => (0 : ℝ)) (fun a ha => hinner a)
    simpa using h
  have hEabs : Tendsto (fun r => |E r / D r|) atTop (𝓝 0) := by
    simpa using hE.abs
  have hg : Tendsto (fun r : ℝ => |e0 r| +
      (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a), |e a b r|) +
      |E r / D r|) atTop (𝓝 0) := by
    simpa using (he0abs.add hsum).add hEabs
  have hnonneg : ∀ᶠ r : ℝ in atTop, 0 ≤ |B r / D r - 1| :=
    Filter.Eventually.of_forall (fun r => abs_nonneg _)
  have hbound : ∀ᶠ r : ℝ in atTop, |B r / D r - 1| ≤ |e0 r| +
      (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a), |e a b r|) +
      |E r / D r| := by
    filter_upwards [hdecomp, hden, hA0, hA, hD] with r hbr hdr hA0r hAr hDr
    have hsum_nonneg : 0 ≤
        ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a), A a b r := by
      exact Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => hAr a b
    have hA0D : A0 r ≤ D r := by rw [hdr]; linarith
    have htermD (a : ℕ) (ha : a ∈ Finset.range (p + 1)) (b : ℕ)
        (hb : b ∈ Finset.range (p + 1 - a)) : A a b r ≤ D r := by
      have hab : A a b r ≤ ∑ b' ∈ Finset.range (p + 1 - a), A a b' r := by
        exact Finset.single_le_sum (s := Finset.range (p + 1 - a))
          (f := fun b' => A a b' r) (fun b' hb' => hAr a b') hb
      have hinner : (∑ b' ∈ Finset.range (p + 1 - a), A a b' r) ≤
          ∑ a' ∈ Finset.range (p + 1), ∑ b' ∈ Finset.range (p + 1 - a'), A a' b' r := by
        exact Finset.single_le_sum (s := Finset.range (p + 1))
          (f := fun a' => ∑ b' ∈ Finset.range (p + 1 - a'), A a' b' r)
          (fun a' ha' => Finset.sum_nonneg fun b' hb' => hAr a' b') ha
      rw [hdr]
      linarith
    have hsum_split :
        (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
          A a b r * (1 + e a b r)) =
        (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a), A a b r) +
        ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
          A a b r * e a b r := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
    have hscaled :
        (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
          A a b r * e a b r) / D r =
        ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
          (A a b r / D r) * e a b r := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro b hb
      ring
    have hid : B r / D r - 1 = A0 r / D r * e0 r +
        (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
          (A a b r / D r) * e a b r) + E r / D r := by
      calc
        B r / D r - 1 = (A0 r * e0 r +
            (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
              A a b r * e a b r) + E r) / D r := by
          field_simp [ne_of_gt hDr]
          rw [hbr, hdr, hsum_split]
          ring
        _ = A0 r / D r * e0 r +
            (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
              A a b r * e a b r) / D r + E r / D r := by ring
        _ = _ := by rw [hscaled]
    have hx : |A0 r / D r * e0 r| ≤ |e0 r| := abs_weight_mul_le hA0r hA0D hDr
    have hy : |(∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
        (A a b r / D r) * e a b r)| ≤
        ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a), |e a b r| := by
      calc
        |(∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
            (A a b r / D r) * e a b r)| ≤
            ∑ a ∈ Finset.range (p + 1), |∑ b ∈ Finset.range (p + 1 - a),
              (A a b r / D r) * e a b r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
            |(A a b r / D r) * e a b r| := by
          apply Finset.sum_le_sum
          intro a ha
          exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro a ha
          apply Finset.sum_le_sum
          intro b hb
          exact abs_weight_mul_le (hAr a b) (htermD a ha b hb) hDr
    rw [hid]
    calc
      |A0 r / D r * e0 r +
          (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
            (A a b r / D r) * e a b r) + E r / D r| ≤
          |A0 r / D r * e0 r +
            (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
              (A a b r / D r) * e a b r)| + |E r / D r| := abs_add_le _ _
      _ ≤ (|A0 r / D r * e0 r| +
          |(∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
            (A a b r / D r) * e a b r)|) + |E r / D r| := by
        exact add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add hx hy) le_rfl
  have habs : Tendsto (fun r => |B r / D r - 1|) atTop (𝓝 0) :=
    squeeze_zero' hnonneg hbound hg
  have hzero : Tendsto (fun r => B r / D r - 1) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero (fun r => B r / D r - 1)).2
    change Tendsto (fun r => |B r / D r - 1|) atTop (𝓝 0)
    exact habs
  simpa using hzero.add_const 1

/-- The exact right-hand side is its main term plus the displayed finite
trinomial family. -/
theorem higherODERhs_eq_components (M : SourceModelData) (p : ℕ) (r : ℝ)
    (u : Fin M.d → ℝ) : higherODERhs M p r u = mainTerm M p r u +
    ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
      trinomialTerm M p a b r u := by
  unfold higherODERhs mainTerm trinomialTerm higherTrinomialSum
  simp only [Finset.mul_sum, mul_ite, mul_zero]

/-- Every component of the source denominator is nonnegative at positive
radius. -/
theorem trinomialTerm_nonneg (M : SourceModelData) (p a b : ℕ) {r : ℝ}
    (hr : 0 < r) (u : Fin M.d → ℝ) : 0 ≤ trinomialTerm M p a b r u := by
  unfold trinomialTerm
  by_cases hab : a = p ∨ b = p
  · rw [ite_eq_left hab]
  · rw [ite_eq_right hab]
    have h1 := triCoeff_nonneg p a b (p - a - b)
    have h2 := higherMoment_nonneg M a r u
    have h3 := higherMoment_nonneg M b r u
    have h4 : 0 ≤ r ^ (2 * (p - a - b)) := by
      rw [mul_comm 2 (p - a - b), pow_mul]
      exact sq_nonneg _
    have h5 := sourceBallPow_nonneg M u (p - a - b)
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hr.le _))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) h5)

/-- Strict positivity of the actual source denominator, from the surviving
`(0,0,p)` trinomial term and the nonzero-direction source-ball integral. -/
theorem higherODERhs_pos (M : SourceModelData) {p : ℕ} (hp : 1 ≤ p)
    {r : ℝ} (hr : 0 < r) {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hβ : 0 < (M.betaCrit : ℝ)) (h1 : M.cutMoment 1 r ≠ ⊤) :
    0 < higherODERhs M p r u := by
  have hχ : 0 < (M.cutMoment 1 r).toReal :=
    lt_of_lt_of_le one_pos (M.one_le_cutMoment_one_toReal r h1)
  have h0 : 0 < higherMoment M 0 r u := by
    rw [higherMoment_zero]
    exact hχ
  have htri : 0 < higherTrinomialSum M p r u :=
    higherTrinomialSum_pos M hp hr h0 (sourceBallPow_pos M hu p)
  unfold higherODERhs
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg
      (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) M.hα.le) hr.le)
      (higherMoment_nonneg M p r u))
    (mul_pos (mul_pos hβ (Real.rpow_pos_of_pos hr _)) htri)

/-- The strict-Case-1 packages imply that the entire finite mixed-window
profile through order `p` tends to zero. This does not by itself identify the
Russo restoration residual. -/
theorem tendsto_windowProfile_caseOne (M : SourceModelData) (p : ℕ)
    (u : Fin M.d → ℝ) (h3α : 3 * M.α < (M.d : ℝ))
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    Tendsto (windowProfile M p · u) atTop (𝓝 0) := by
  have hterm (q : ℕ) : Tendsto (fun r =>
      mixedWindowRatio M q r u + volumeWindowRatio M q r u) atTop (𝓝 0) := by
    have hm : Tendsto (mixedWindowRatio M q · u) atTop (𝓝 0) := by
      simpa only [mixedWindowRatio, windowDenominator] using
        tendsto_higherMixedSpatialRatio_of_caseOne M q u h3α hsub htop
    have hv : Tendsto (volumeWindowRatio M q · u) atTop (𝓝 0) := by
      simpa only [volumeWindowRatio, windowDenominator] using
        tendsto_higherVolumeWindowRatio_of_caseOne M q u h3α hsub htop
    simpa using hm.add hv
  unfold windowProfile
  have h := tendsto_finsetSum (Finset.range (p + 1))
    (f := fun q r => mixedWindowRatio M q r u + volumeWindowRatio M q r u)
    (a := fun _ => (0 : ℝ)) (fun q hq => hterm q)
  simpa using h

end PercLib.CriticalLRP.I518.ConditionalAssembly
