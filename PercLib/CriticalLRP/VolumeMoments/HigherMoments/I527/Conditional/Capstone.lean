module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I527.Conditional.PositiveAssembly

/-! # Conditional source capstone for Lemma I.5.27 -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

@[expose] public section

open scoped ENNReal NNReal BigOperators Topology
open MeasureTheory Filter

namespace PercLib.CriticalLRP.I527

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I59
open PercLib.CriticalLRP.Orchestration

noncomputable section

/-- The three I.4.20 alternatives induced by the literal four-way `HDplus`.
The only extra named envelope is the uncut critical volume tail in the two
triangle branches. -/
theorem i420_phase_of_HDplus (M : SourceModelData) (hHD : HDplus M)
    (hVolTail : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ →
      ∃ C : ℝ, 0 ≤ C ∧ M.CriticalVolumeTail C) :
    3 * M.α < (M.d : ℝ) ∨
      ((M.d : ℝ) = 3 * M.α ∧ Hydro M) ∨
      (TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ ∧
        Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0) ∧
        ∃ C : ℝ, 0 ≤ C ∧ M.CriticalVolumeTail C) := by
  rcases hHD with (h1 | h2 | h3) | ⟨hd, _hd6, hH⟩
  · exact Or.inl h1
  · have hcase : M.Case2HD := h2
    have hTri := M.openTriangleSelf_lt_top_of_case2HD hcase
    have hTail := M.isLogErrorFunction_nablaTail_of_HD_case2_or_case3 (Or.inl h2)
    obtain ⟨C, hC, hVol⟩ := hVolTail hTri
    exact Or.inr <| Or.inr ⟨hTri, hTail.2, C, hC, hVol⟩
  · have hcase : M.Case3HD := h3
    have hTri := M.openTriangleSelf_lt_top_of_case3 hcase
    have hTail := M.isLogErrorFunction_nablaTail_of_HD_case2_or_case3 (Or.inr h3)
    obtain ⟨C, hC, hVol⟩ := hVolTail hTri
    exact Or.inr <| Or.inr ⟨hTri, hTail.2, C, hC, hVol⟩
  · exact Or.inr <| Or.inl ⟨hd, hH⟩

/-- **Lemma I.5.27 at its conditional source scope.**  One fixed positive
constant works for every `n`, every ordered family of unit monomials and every
`ε > 0`.  The two branches are proved separately: degree zero uses I.4.20;
positive degree uses flattened AM–GM/Cauchy–Schwarz and the explicitly passed,
strictly narrower single-direction I.5.14 upper estimate. -/
theorem source_monomial_eventually_le_of_I514 (M : SourceModelData)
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
            i527Scale M r ^ (2 * p) * i527FirstMoment M r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 1 ≤ n →
      ∀ P : Fin n → SourceMonomial M.d, UnitSourceMonomial M P →
      ∀ {ε : ℝ}, 0 < ε → ∀ᶠ r : ℝ in atTop,
        i527MonomialMass M r P ≤
          (1 + ε) * i527NormalizedBound M C n (totalDegree M P) r := by
  let C := 2 * max 4 (4 * Real.sqrt (2 * A))
  have hC4 : (4 : ℝ) ≤ C := by
    have h := le_max_left (4 : ℝ) (4 * Real.sqrt (2 * A))
    dsimp [C]
    linarith
  have hC : 0 < C := by linarith
  refine ⟨C, hC, ?_⟩
  intro n hn P hunit ε hε
  by_cases hdeg : totalDegree M P = 0
  · have h := source_monomial_eventually_le_of_three_alternatives_degree_zero
      M hsub htop hphase hn P hdeg hε
    filter_upwards [h] with r hr
    have hn' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    have htarget : i527NormalizedBound M C n 0 r =
        C ^ n * (n.factorial : ℝ) *
          (i527SizeBiasedMean M r ^ ((n : ℝ) - 1) * i527FirstMoment M r) := by
      unfold i527NormalizedBound
      simp only [add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul]
      rw [← hn', Real.rpow_natCast]
    rw [hdeg, htarget]
    calc
      i527MonomialMass M r P ≤ (1 + ε) * (4 ^ n * (n.factorial : ℝ) *
          (i527SizeBiasedMean M r ^ ((n : ℝ) - 1) * i527FirstMoment M r)) := by
        simpa only [i527MonomialMass, i527SizeBiasedMean, i527FirstMoment] using hr
      _ ≤ (1 + ε) * (C ^ n * (n.factorial : ℝ) *
          (i527SizeBiasedMean M r ^ ((n : ℝ) - 1) * i527FirstMoment M r)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        have hscale : 0 ≤ i527SizeBiasedMean M r ^ ((n : ℝ) - 1) *
            i527FirstMoment M r :=
          mul_nonneg (Real.rpow_nonneg (i527SizeBiasedMean_nonneg M r) _)
            (i527FirstMoment_nonneg M r)
        have hpow : (4 : ℝ) ^ n ≤ C ^ n :=
          pow_le_pow_left₀ (by norm_num) hC4 n
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow (by positivity)) hscale
  · have hp : 1 ≤ totalDegree M P := Nat.one_le_iff_ne_zero.mpr hdeg
    have h := source_monomial_positive_eventually_le_of_I514
      M hsub htop hphase A hA hI514 hn P hunit hp rfl
    filter_upwards [h] with r hr
    have hnonneg := i527NormalizedBound_nonneg M hC.le n (totalDegree M P) r
    have heps : 0 ≤ ε * i527NormalizedBound M C n (totalDegree M P) r :=
      mul_nonneg hε.le hnonneg
    exact hr.trans (by nlinarith)

/-- Literal `HDplus` adapter.  This covers all four source alternatives.  The
separate three-alternative theorem above also covers the additional conditional
Hydro regime `d = 3α ≥ 6`; that regime is not silently identified with the
fourth `HDplus` clause `d = 3α < 6`. -/
theorem source_monomial_eventually_le_hdplus_of_I514 (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hHD : HDplus M)
    (hVolTail : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ →
      ∃ C : ℝ, 0 ≤ C ∧ M.CriticalVolumeTail C)
    (A : ℝ) (hA : 0 < A)
    (hI514 : ∀ p : ℕ, 1 ≤ p → ∀ u : Fin M.d → ℝ, M2.dot u u = 1 →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop,
        (M2.displacementMoment M p r u).toReal ≤
          (1 + ε) * (A ^ p * ((2 * p).factorial : ℝ) *
            i527Scale M r ^ (2 * p) * i527FirstMoment M r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 1 ≤ n →
      ∀ P : Fin n → SourceMonomial M.d, UnitSourceMonomial M P →
      ∀ {ε : ℝ}, 0 < ε → ∀ᶠ r : ℝ in atTop,
        i527MonomialMass M r P ≤
          (1 + ε) * i527NormalizedBound M C n (totalDegree M P) r :=
  source_monomial_eventually_le_of_I514 M hsub htop
    (i420_phase_of_HDplus M hHD hVolTail) A hA hI514

end

end PercLib.CriticalLRP.I527

#print axioms PercLib.CriticalLRP.I527.i420_phase_of_HDplus
#print axioms PercLib.CriticalLRP.I527.source_monomial_eventually_le_of_I514
#print axioms PercLib.CriticalLRP.I527.source_monomial_eventually_le_hdplus_of_I514
