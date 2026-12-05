module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I527.Conditional.Positive
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I527.Conditional.Algebra

/-! # Positive-degree conditional assembly for Lemma I.5.27 -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

@[expose] public section

open scoped ENNReal NNReal BigOperators Topology
open MeasureTheory Filter

namespace PercLib.CriticalLRP.I527

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I59
open PercLib.CriticalLRP.Orchestration

noncomputable section

/-- The fixed constant absorbs the two harmless factor-two comparisons and the
factorial square root. -/
theorem two_mul_factorial_le_absorbed (A : ℝ) (hA : 0 < A)
    {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    2 * (Real.sqrt (2 * A) ^ p *
        (4 ^ (n + p) * (n.factorial : ℝ) * (p.factorial : ℝ))) ≤
      (2 * max 4 (4 * Real.sqrt (2 * A))) ^ (n + p) *
        (n.factorial : ℝ) * (p.factorial : ℝ) := by
  let B := max 4 (4 * Real.sqrt (2 * A))
  have hq : 0 ≤ Real.sqrt (2 * A) := Real.sqrt_nonneg _
  have hB4 : (4 : ℝ) ≤ B := le_max_left _ _
  have hBq : 4 * Real.sqrt (2 * A) ≤ B := le_max_right _ _
  have hB : 0 < B := lt_of_lt_of_le (by norm_num) hB4
  have hbase : Real.sqrt (2 * A) ^ p * 4 ^ (n + p) ≤ B ^ (n + p) := by
    calc
      Real.sqrt (2 * A) ^ p * 4 ^ (n + p) = 4 ^ n * (4 * Real.sqrt (2 * A)) ^ p := by
        rw [pow_add, mul_pow]
        ring
      _ ≤ B ^ n * B ^ p := by
        exact mul_le_mul
          (pow_le_pow_left₀ (by norm_num) hB4 n)
          (pow_le_pow_left₀ (by positivity) hBq p) (by positivity) (by positivity)
      _ = B ^ (n + p) := (pow_add B n p).symm
  have hnp : 1 ≤ n + p := by omega
  have htwo : (2 : ℝ) ≤ 2 ^ (n + p) := by
    calc
      (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + p) := pow_le_pow_right₀ (by norm_num) hnp
  change 2 * (Real.sqrt (2 * A) ^ p *
      (4 ^ (n + p) * (n.factorial : ℝ) * (p.factorial : ℝ))) ≤
    (2 * B) ^ (n + p) * (n.factorial : ℝ) * (p.factorial : ℝ)
  calc
    2 * (Real.sqrt (2 * A) ^ p *
        (4 ^ (n + p) * (n.factorial : ℝ) * (p.factorial : ℝ))) =
        (2 * (Real.sqrt (2 * A) ^ p * 4 ^ (n + p))) *
          ((n.factorial : ℝ) * (p.factorial : ℝ)) := by ring
    _ ≤ (2 * B ^ (n + p)) * ((n.factorial : ℝ) * (p.factorial : ℝ)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbase (by norm_num)) (by positivity)
    _ ≤ (2 ^ (n + p) * B ^ (n + p)) *
          ((n.factorial : ℝ) * (p.factorial : ℝ)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right htwo (by positivity)) (by positivity)
    _ = (2 * B) ^ (n + p) * (n.factorial : ℝ) * (p.factorial : ℝ) := by
      rw [mul_pow]
      ring

/-- Every cutoff volume moment is finite at positive radius under the already
named subcritical-first-moment and critical-divergence inputs. -/
theorem cutMoment_ne_top_for_i527 (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {r : ℝ} (hr : 0 < r) (q : ℕ) : M.cutMoment q r ≠ ⊤ := by
  have hβ : 0 < M.betaCrit := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  apply cutMoment_ne_top_of_subcritical_first M hβ (fun β hβlt => ?_) hr q
  simpa only [SourceModelData.uncutMean] using hsub β hβlt

/-- **Positive-degree Lemma I.5.27, conditional on the named I.5.14 input.**
The extra premise concerns only one cluster and one directional even moment:
there is a single `A` such that, for every positive `p`, unit direction and
`ε > 0`, eventually
`F_{2p}(u) ≤ (1+ε) A^p (2p)! σ^(2p) E|K|`.
For `α ≥ 2` this is the displayed Proposition-I.5.14 asymptotic with
`A = 1/2`; for `α < 2` it is exactly the neighbourhood-of-zero EGF consequence
used in the paper.  It is not an ordered-monomial or multi-point hypothesis. -/
theorem source_monomial_positive_eventually_le_of_I514 (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hphase : 3 * M.α < (M.d : ℝ) ∨
      ((M.d : ℝ) = 3 * M.α ∧ Hydro M) ∨
      (TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ ∧
        Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0) ∧
        ∃ C : ℝ, 0 ≤ C ∧ M.CriticalVolumeTail C))
    (A : ℝ) (hA : 0 < A)
    (hI514 : ∀ p : ℕ, 1 ≤ p → ∀ u : Fin M.d → ℝ, M2.dot u u = 1 →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop,
        (M2.displacementMoment M p r u).toReal ≤
          (1 + ε) * (A ^ p * ((2 * p).factorial : ℝ) *
            i527Scale M r ^ (2 * p) * i527FirstMoment M r))
    {n : ℕ} (hn : 1 ≤ n) (P : Fin n → SourceMonomial M.d)
    (hunit : UnitSourceMonomial M P) {p : ℕ} (hp : 1 ≤ p)
    (hdeg : totalDegree M P = p) :
    ∀ᶠ r : ℝ in atTop,
      i527MonomialMass M r P ≤
        i527NormalizedBound M (2 * max 4 (4 * Real.sqrt (2 * A))) n p r := by
  have hp0 : 0 < p := by omega
  have hP : 0 < totalDegree M P := hdeg.symm ▸ hp0
  have hvol : ∀ᶠ r : ℝ in atTop,
      (M.cutMoment (2 * n - 1) r).toReal ≤
        2 * ((VolumeMoments.M (2 * n - 2) : ℝ) *
          (i527SizeBiasedMean M r ^ (2 * n - 2) * i527FirstMoment M r)) := by
    have h := eventually_le_of_tendsto_div_one
      (volume_moment_ratio_nat M hsub htop hphase hn)
      (fun r => mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg (i527SizeBiasedMean_nonneg M r) _)
          (i527FirstMoment_nonneg M r)))
      (fun _ => le_rfl) (by norm_num : (0 : ℝ) < 1)
    simpa only [one_add_one_eq_two] using h
  have hdir : ∀ᶠ r : ℝ in atTop, ∀ z : Σ i, Fin (P i).degree,
      (M2.displacementMoment M p r ((P z.1).direction z.2)).toReal ≤
        2 * (A ^ p * ((2 * p).factorial : ℝ) *
          i527Scale M r ^ (2 * p) * i527FirstMoment M r) := by
    apply Filter.eventually_all.2
    intro z
    simpa only [one_add_one_eq_two] using
      hI514 p hp ((P z.1).direction z.2) (hunit z.1 z.2) 1 zero_lt_one
  filter_upwards [hvol, hdir, eventually_gt_atTop (0 : ℝ)] with r hV hF hr
  have hmass := source_monomial_toReal_le_flat M hn r P hP
    (cutMoment_ne_top_for_i527 M hsub htop hr _)
    (fun i j => by
      rw [hdeg]
      exact source_spatial_moments_ne_top_of_subcritical M hsub htop hr p _)
  have hper : ∀ (i : Fin n) (j : Fin (P i).degree),
      Real.sqrt (M.cutMoment (2 * n - 1) r).toReal *
          Real.sqrt (M2.displacementMoment M p r ((P i).direction j)).toReal ≤
        ((2 * max 4 (4 * Real.sqrt (2 * A))) ^ (n + p) *
          (n.factorial : ℝ) * (p.factorial : ℝ)) *
            (i527Scale M r ^ p * i527SizeBiasedMean M r ^ (n - 1) *
              i527FirstMoment M r) := by
    intro i j
    have hFi := hF ⟨i, j⟩
    have hsqrt := sqrt_volume_spatial_scales
      (VolumeMoments.M (2 * n - 2) : ℝ)
      (A ^ p * ((2 * p).factorial : ℝ))
      (i527SizeBiasedMean M r) (i527Scale M r) (i527FirstMoment M r)
      n p hn (by positivity) (by positivity) (i527SizeBiasedMean_nonneg M r)
      (i527Scale_nonneg M r) (i527FirstMoment_nonneg M r)
    have hmain : Real.sqrt (M.cutMoment (2 * n - 1) r).toReal *
          Real.sqrt (M2.displacementMoment M p r ((P i).direction j)).toReal ≤
        2 * (Real.sqrt ((VolumeMoments.M (2 * n - 2) : ℝ) *
          (A ^ p * ((2 * p).factorial : ℝ))) *
            (i527SizeBiasedMean M r ^ (n - 1) * i527Scale M r ^ p *
              i527FirstMoment M r)) := by
      calc
        _ ≤ Real.sqrt (2 * ((VolumeMoments.M (2 * n - 2) : ℝ) *
              (i527SizeBiasedMean M r ^ (2 * n - 2) * i527FirstMoment M r))) *
            Real.sqrt (2 * (A ^ p * ((2 * p).factorial : ℝ) *
              i527Scale M r ^ (2 * p) * i527FirstMoment M r)) := by
          exact mul_le_mul (Real.sqrt_le_sqrt hV) (Real.sqrt_le_sqrt hFi)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = _ := by simpa only [mul_assoc] using hsqrt
    have hfac : Real.sqrt ((VolumeMoments.M (2 * n - 2) : ℝ) *
        (A ^ p * ((2 * p).factorial : ℝ))) ≤
          Real.sqrt (2 * A) ^ p *
            (4 ^ (n + p) * (n.factorial : ℝ) * (p.factorial : ℝ)) := by
      simpa only [mul_assoc] using sqrt_volume_spatial_factorial_le A hA hn hp
    have hscale0 : 0 ≤ i527SizeBiasedMean M r ^ (n - 1) *
        i527Scale M r ^ p * i527FirstMoment M r := by
      unfold i527SizeBiasedMean i527Scale i527FirstMoment
      positivity
    have habs := two_mul_factorial_le_absorbed A hA hn hp
    calc
      _ ≤ 2 * (Real.sqrt ((VolumeMoments.M (2 * n - 2) : ℝ) *
          (A ^ p * ((2 * p).factorial : ℝ))) *
            (i527SizeBiasedMean M r ^ (n - 1) * i527Scale M r ^ p *
              i527FirstMoment M r)) := hmain
      _ ≤ 2 * ((Real.sqrt (2 * A) ^ p *
          (4 ^ (n + p) * (n.factorial : ℝ) * (p.factorial : ℝ))) *
            (i527SizeBiasedMean M r ^ (n - 1) * i527Scale M r ^ p *
              i527FirstMoment M r)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hfac hscale0) (by norm_num)
      _ ≤ ((2 * max 4 (4 * Real.sqrt (2 * A))) ^ (n + p) *
          (n.factorial : ℝ) * (p.factorial : ℝ)) *
            (i527SizeBiasedMean M r ^ (n - 1) * i527Scale M r ^ p *
              i527FirstMoment M r) := by
        have habs' := mul_le_mul_of_nonneg_right habs hscale0
        simpa only [mul_assoc] using habs'
      _ = _ := by ring
  have hsum :
      (∑ i, ∑ j, (1 / (p : ℝ)) *
        (Real.sqrt (M.cutMoment (2 * n - 1) r).toReal *
          Real.sqrt (M2.displacementMoment M p r ((P i).direction j)).toReal)) ≤
      ∑ i, ∑ _j : Fin (P i).degree, (1 / (p : ℝ)) *
        (((2 * max 4 (4 * Real.sqrt (2 * A))) ^ (n + p) *
          (n.factorial : ℝ) * (p.factorial : ℝ)) *
            (i527Scale M r ^ p * i527SizeBiasedMean M r ^ (n - 1) *
              i527FirstMoment M r)) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (hper i j)
      (by positivity : 0 ≤ 1 / (p : ℝ))
  have hmass' : i527MonomialMass M r P ≤
      ∑ i, ∑ _j : Fin (P i).degree, (1 / (p : ℝ)) *
        (((2 * max 4 (4 * Real.sqrt (2 * A))) ^ (n + p) *
          (n.factorial : ℝ) * (p.factorial : ℝ)) *
            (i527Scale M r ^ p * i527SizeBiasedMean M r ^ (n - 1) *
              i527FirstMoment M r)) := by
    have hmass0 := hmass
    rw [hdeg] at hmass0
    change i527MonomialMass M r P ≤ _ at hmass0
    exact hmass0.trans hsum
  have hweights : (∑ i, ∑ _j : Fin (P i).degree,
      (1 / (p : ℝ))) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    change (totalDegree M P : ℝ) * (1 / (p : ℝ)) = 1
    rw [hdeg]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp0)
    field_simp
  refine hmass'.trans_eq ?_
  unfold i527NormalizedBound
  calc
    _ = (∑ i, ∑ _j : Fin (P i).degree, (1 / (p : ℝ))) *
        (((2 * max 4 (4 * Real.sqrt (2 * A))) ^ (n + p) *
          (n.factorial : ℝ) * (p.factorial : ℝ)) *
            (i527Scale M r ^ p * i527SizeBiasedMean M r ^ (n - 1) *
              i527FirstMoment M r)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_mul]
    _ = _ := by rw [hweights, one_mul]

end

end PercLib.CriticalLRP.I527

#print axioms PercLib.CriticalLRP.I527.two_mul_factorial_le_absorbed
#print axioms PercLib.CriticalLRP.I527.cutMoment_ne_top_for_i527
#print axioms PercLib.CriticalLRP.I527.source_monomial_positive_eventually_le_of_I514
