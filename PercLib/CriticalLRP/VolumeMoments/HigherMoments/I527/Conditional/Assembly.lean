module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I527.SourceMono.Main
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420.Alternatives.Main
public import PercLib.CriticalLRP.Analysis.ClusterVolumeTail.I16Assembly.Final.HD
public import PercLib.CriticalLRP.Analysis.GyrationMoments.LaplaceAE.FactorialBound

/-! # Final normalized assembly for Lemma I.5.27

The degree-zero branch is proved from the completed three-alternative form of
Proposition I.4.20.  The positive-degree branch is kept separate until the
actual directional even-spatial estimate from Proposition I.5.14 is available.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

@[expose] public section

open scoped ENNReal NNReal BigOperators Topology
open MeasureTheory Filter

namespace PercLib.CriticalLRP.I527

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I59
open PercLib.CriticalLRP.Orchestration

noncomputable section

/-- The odd-double-factorial coefficient in Proposition I.4.20 is absorbed by
`4^n n!`, without any percolation hypothesis. -/
theorem volume_factorial_le_four_pow (n : ℕ) :
    (VolumeMoments.M (n - 1) : ℝ) ≤
      4 ^ n * (n.factorial : ℝ) := by
  have h := EvenMoment.oddDoubleFactorial_le (n - 1)
  have h' : (VolumeMoments.M (n - 1) : ℝ) ≤
      2 ^ (n - 1) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast h
  have hpow : (2 : ℝ) ^ (n - 1) ≤ 4 ^ n := by
    calc
      (2 : ℝ) ^ (n - 1) ≤ 4 ^ (n - 1) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
  have hfac : ((n - 1).factorial : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le n 1)
  exact h'.trans <| mul_le_mul hpow hfac (by positivity) (by positivity)

/-- If a nonnegative quotient tends to one and its denominator is dominated by
an eventual target, then the numerator is eventually at most `(1+ε)` times that
target.  Positivity of the denominator at relevant large radii is derived from
the limit, not assumed through a totalized inverse. -/
theorem eventually_le_of_tendsto_div_one {f g h : ℝ → ℝ}
    (hlim : Tendsto (fun r => f r / g r) atTop (𝓝 1))
    (hg : ∀ r, 0 ≤ g r) (hgh : ∀ r, g r ≤ h r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, f r ≤ (1 + ε) * h r := by
  filter_upwards [
    hlim.eventually (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)),
    hlim.eventually (eventually_lt_nhds (show (1 : ℝ) < 1 + ε by linarith))]
    with r hpos hupper
  have hgpos : 0 < g r := by
    by_contra hn
    have hz : g r = 0 := le_antisymm (le_of_not_gt hn) (hg r)
    rw [hz, div_zero] at hpos
    exact (lt_irrefl 0 hpos)
  have hfg : f r / g r * g r = f r := div_mul_cancel₀ _ hgpos.ne'
  calc
    f r = f r / g r * g r := hfg.symm
    _ ≤ (1 + ε) * g r := mul_le_mul_of_nonneg_right hupper.le (hg r)
    _ ≤ (1 + ε) * h r := mul_le_mul_of_nonneg_left (hgh r) (by linarith)

/-- **Degree-zero Lemma I.5.27 at all three I.4.20 alternatives.**  The ratio to
the exact odd-double-factorial volume normalization tends to one. -/
theorem source_monomial_asymptotic_of_three_alternatives_degree_zero
    (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hphase : 3 * M.α < (M.d : ℝ) ∨
      ((M.d : ℝ) = 3 * M.α ∧ Hydro M) ∨
      (TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ ∧
        Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0) ∧
        ∃ C : ℝ, 0 ≤ C ∧ M.CriticalVolumeTail C))
    {n : ℕ} (hn : 1 ≤ n)
    (P : Fin n → SourceMonomial M.d) (hP : totalDegree M P = 0) :
    Tendsto (fun r =>
      (∫⁻ ω, clusterWeightedSum 0
        (fun x => ∏ i, ENNReal.ofReal |(P i).eval (x i)|) ω ∂(M.cutLaw r)).toReal /
        ((VolumeMoments.M (n - 1) : ℝ) *
          (((M.cutMoment 2 r).toReal / (M.cutMoment 1 r).toReal) ^ ((n : ℝ) - 1) *
            (M.cutMoment 1 r).toReal)))
      atTop (𝓝 1) := by
  have h := (PropositionI420.propositionI420_of_three_alternatives
    M hsub htop hphase n hn).1
  apply h.congr'
  filter_upwards with r
  rw [source_monomial_lintegral_eq_cutMoment_of_degree_zero M r P hP]

/-- The degree-zero branch in the paper's final `C^(n+p)n!p!` normal form,
with the explicit universal choice `C = 4`. -/
theorem source_monomial_eventually_le_of_three_alternatives_degree_zero
    (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hphase : 3 * M.α < (M.d : ℝ) ∨
      ((M.d : ℝ) = 3 * M.α ∧ Hydro M) ∨
      (TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ ∧
        Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0) ∧
        ∃ C : ℝ, 0 ≤ C ∧ M.CriticalVolumeTail C))
    {n : ℕ} (hn : 1 ≤ n)
    (P : Fin n → SourceMonomial M.d) (hP : totalDegree M P = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop,
      (∫⁻ ω, clusterWeightedSum 0
        (fun x => ∏ i, ENNReal.ofReal |(P i).eval (x i)|) ω ∂(M.cutLaw r)).toReal ≤
        (1 + ε) * (4 ^ n * (n.factorial : ℝ) *
          (((M.cutMoment 2 r).toReal / (M.cutMoment 1 r).toReal) ^
              ((n : ℝ) - 1) * (M.cutMoment 1 r).toReal)) := by
  apply eventually_le_of_tendsto_div_one
    (source_monomial_asymptotic_of_three_alternatives_degree_zero
      M hsub htop hphase hn P hP) (ε := ε)
  · intro r
    exact mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity))
  · intro r
    have hfac := volume_factorial_le_four_pow n
    have hr : 0 ≤ ((M.cutMoment 2 r).toReal / (M.cutMoment 1 r).toReal) ^
        ((n : ℝ) - 1) * (M.cutMoment 1 r).toReal :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hfac hr
  · exact hε

/-- Proposition I.4.20's exact ratio conclusion on the literal four-way
`HDplus` domain.  HD(2)/(3) retain only the source-cited uncut critical
volume-tail envelope; no sharpness or extinction hypothesis is added here. -/
theorem propositionI420_ratio_of_HDplus (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hHD : HDplus M)
    (hVolTail : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ →
      ∃ C : ℝ, 0 ≤ C ∧ M.CriticalVolumeTail C)
    (p : ℕ) (hp : 1 ≤ p) :
    Tendsto (fun r => (M.cutMoment p r).toReal /
      ((VolumeMoments.M (p - 1) : ℝ) *
        (((M.cutMoment 2 r).toReal / (M.cutMoment 1 r).toReal) ^ ((p : ℝ) - 1) *
          (M.cutMoment 1 r).toReal))) atTop (𝓝 1) := by
  apply (PropositionI420.propositionI420_of_three_alternatives
    M hsub htop ?_ p hp).1
  rcases hHD with (h1 | h2 | h3) | ⟨hd, _hd6, hH⟩
  · exact Or.inl h1
  · have hcase : M.Case2HD := h2
    have hTri := M.openTriangleSelf_lt_top_of_case2HD hcase
    have hTail := M.isLogErrorFunction_nablaTail_of_HD_case2_or_case3
      (Or.inl h2)
    obtain ⟨C, hC, hVol⟩ := hVolTail hTri
    exact Or.inr <| Or.inr ⟨hTri, hTail.2, C, hC, hVol⟩
  · have hcase : M.Case3HD := h3
    have hTri := M.openTriangleSelf_lt_top_of_case3 hcase
    have hTail := M.isLogErrorFunction_nablaTail_of_HD_case2_or_case3
      (Or.inr h3)
    obtain ⟨C, hC, hVol⟩ := hVolTail hTri
    exact Or.inr <| Or.inr ⟨hTri, hTail.2, C, hC, hVol⟩
  · exact Or.inr <| Or.inl ⟨hd, hH⟩

/-- **Literal-HD+ degree-zero Lemma I.5.27.**  The normalized ratio tends to
one in every source alternative, with the named critical volume-tail envelope
kept explicit only where the triangle branch needs it. -/
theorem source_monomial_asymptotic_hdplus_degree_zero
    (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hHD : HDplus M)
    (hVolTail : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ →
      ∃ C : ℝ, 0 ≤ C ∧ M.CriticalVolumeTail C)
    {n : ℕ} (hn : 1 ≤ n)
    (P : Fin n → SourceMonomial M.d) (hP : totalDegree M P = 0) :
    Tendsto (fun r =>
      (∫⁻ ω, clusterWeightedSum 0
        (fun x => ∏ i, ENNReal.ofReal |(P i).eval (x i)|) ω ∂(M.cutLaw r)).toReal /
        ((VolumeMoments.M (n - 1) : ℝ) *
          (((M.cutMoment 2 r).toReal / (M.cutMoment 1 r).toReal) ^ ((n : ℝ) - 1) *
            (M.cutMoment 1 r).toReal))) atTop (𝓝 1) := by
  have h := propositionI420_ratio_of_HDplus M hsub htop hHD hVolTail n hn
  apply h.congr'
  filter_upwards with r
  rw [source_monomial_lintegral_eq_cutMoment_of_degree_zero M r P hP]

end

end PercLib.CriticalLRP.I527

#print axioms PercLib.CriticalLRP.I527.volume_factorial_le_four_pow
#print axioms PercLib.CriticalLRP.I527.eventually_le_of_tendsto_div_one
#print axioms PercLib.CriticalLRP.I527.source_monomial_asymptotic_of_three_alternatives_degree_zero
#print axioms PercLib.CriticalLRP.I527.source_monomial_eventually_le_of_three_alternatives_degree_zero
#print axioms PercLib.CriticalLRP.I527.propositionI420_ratio_of_HDplus
#print axioms PercLib.CriticalLRP.I527.source_monomial_asymptotic_hdplus_degree_zero
