/- Vanishing insertion error and global radius measurability. -/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.Weighted

/-!
# Higher-moment integrated Russo analysis: Insertion.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.HigherMomentRusso

open Orchestration

variable (M : SourceModelData)

attribute [local instance] Classical.propDecidable

/-- Eventual pointwise agreement of windowed and full ordinary-power flips. -/
theorem eventually_flipDiff_cutFun_volPow_eq (p : ℕ) (S : ℕ → Finset (Sym2 M.V))
    (hSmono : Monotone S) (hSexh : ∀ e : Sym2 M.V, ∃ n, e ∈ S n)
    (ω : Config M.V) (hfin : ∀ v : M.V, clusterVol ω v ≠ ⊤) (e : Sym2 M.V) :
    ∀ᶠ n in atTop, flipDiff (cutFun (S n) (volPow M p)) e ω = flipDiff (volPow M p) e ω := by
  classical
  have hmem : ∀ᶠ n in atTop, e ∈ S n := by
    obtain ⟨n₀, hn₀⟩ := hSexh e
    exact (eventually_ge_atTop n₀).mono fun n hn => hSmono hn hn₀
  have hfinA : clusterVol (ω \ {e}) (0 : M.V) ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin 0) (clusterVol_mono (fun _ ha => ha.1) 0)
  have hfinB : clusterVol (ω ∪ {e}) (0 : M.V) ≠ ⊤ := by
    induction e using Sym2.ind with
    | h x y =>
      exact ne_top_of_le_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin 0, hfin x⟩, hfin y⟩)
        (clusterVol_union_pair_le ω 0 x y)
  filter_upwards [hmem,
    eventually_clusterVol_cutConfig_eq S hSmono hSexh (ω \ {e}) 0 hfinA,
    eventually_clusterVol_cutConfig_eq S hSmono hSexh (ω ∪ {e}) 0 hfinB] with n hne hA hB
  rw [flipDiff_cutFun_volPow_eq M p (S n) hne ω, flipDiff_volPow_eq,
    cutConfig_sdiff_singleton_union (S n) hne ω, hA, hB]

/-- Almost-sure simultaneous eventual agreement for every edge. -/
theorem ae_eventually_flipDiff_cutFun_volPow_eq (p : ℕ) (r : ℝ)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (S : ℕ → Finset (Sym2 M.V))
    (hSmono : Monotone S) (hSexh : ∀ e : Sym2 M.V, ∃ n, e ∈ S n) :
    ∀ᵐ ω ∂(M.cutLaw r), ∀ e : Sym2 M.V, ∀ᶠ n in atTop,
      flipDiff (cutFun (S n) (volPow M p)) e ω = flipDiff (volPow M p) e ω := by
  filter_upwards [PivotFlux.ae_clusterVol_ne_top M r h1] with ω hω e
  exact eventually_flipDiff_cutFun_volPow_eq M p S hSmono hSexh ω hω e

/-- Per-edge dominated exchange of the limit and the expectation. -/
theorem tendsto_pivotalFlux_cutFun_volPow (p : ℕ) (r : ℝ) (S : ℕ → Finset (Sym2 M.V))
    (hSmono : Monotone S) (hSexh : ∀ e : Sym2 M.V, ∃ n, e ∈ S n)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (hfin : M.cutMoment (p + 2) r ≠ ⊤)
    (e : Sym2 M.V) :
    Tendsto (fun n => pivotalFlux (M.cutLaw r) (cutFun (S n) (volPow M p)) e) atTop
      (𝓝 (pivotalFlux (M.cutLaw r) (volPow M p) e)) := by
  have hmeas : ∀ n, AEStronglyMeasurable
      (flipDiff (cutFun (S n) (volPow M p)) e) (M.cutLaw r) := fun n =>
    (measurable_flipDiff (measurable_cutFun (measurable_volPow M p)) e).aestronglyMeasurable
  have hlim : ∀ᵐ ω ∂(M.cutLaw r),
      Tendsto (fun n => flipDiff (cutFun (S n) (volPow M p)) e ω) atTop
        (𝓝 (flipDiff (volPow M p) e ω)) := by
    filter_upwards [ae_eventually_flipDiff_cutFun_volPow_eq M p r h1 S hSmono hSexh] with ω hω
    have hev : (fun n => flipDiff (cutFun (S n) (volPow M p)) e ω) =ᶠ[atTop]
        (fun _ => flipDiff (volPow M p) e ω) := hω e
    exact Tendsto.congr' hev.symm tendsto_const_nhds
  simp only [pivotalFlux]
  exact tendsto_integral_of_dominated_convergence (envelope M p r e) hmeas
    (integrable_envelope M p r h1 hfin e)
    (fun n => ae_abs_flipDiff_cutFun_volPow_le_envelope M p r h1 (S n) e) hlim

/-- The signed insertion error vanishes under the proved summable envelope. -/
theorem tendsto_insertionError (p : ℕ) (r : ℝ) (hr : 0 < r)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hSexh : ∀ e : Sym2 M.V, ∃ n, e ∈ S n)
    (hfin : M.cutMoment (p + 2) r ≠ ⊤) :
    Tendsto (fun n => insertionError M p (S n) r) atTop (𝓝 0) := by
  let h1 : M.cutMassAt r (0 : M.V) ≠ ⊤ := cutMassAt_ne_top_of_cutMoment_add_two M p r hfin
  have hconv : ∀ e, Tendsto (fun n => pivotalFlux (M.cutLaw r)
      (cutFun (S n) (volPow M p)) e) atTop (𝓝 (pivotalFlux (M.cutLaw r) (volPow M p) e)) :=
    tendsto_pivotalFlux_cutFun_volPow M p r S hSmono hSexh h1 hfin
  have hEnvnn : ∀ e, 0 ≤ ∫ ω, envelope M p r e ω ∂(M.cutLaw r) := fun e =>
    integral_nonneg fun _ => envelope_nonneg M p r e _
  have hdiff : ∀ n e, |pivotalFlux (M.cutLaw r) (volPow M p) e -
      pivotalFlux (M.cutLaw r) (cutFun (S n) (volPow M p)) e| ≤
        2 * ∫ ω, envelope M p r e ω ∂(M.cutLaw r) := by
    intro n e
    have hm1 : AEStronglyMeasurable (fun ω => |flipDiff (cutFun (S n) (volPow M p)) e ω|)
        (M.cutLaw r) :=
      ((measurable_flipDiff (measurable_cutFun (measurable_volPow M p)) e).abs).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun ω => |flipDiff (volPow M p) e ω|) (M.cutLaw r) :=
      ((measurable_flipDiff (measurable_volPow M p) e).abs).aestronglyMeasurable
    have hI1 : Integrable (fun ω => |flipDiff (cutFun (S n) (volPow M p)) e ω|) (M.cutLaw r) :=
      (integrable_flipDiff_cutFun_volPow M p r h1 hfin (S n) e).abs
    have hI2 : Integrable (fun ω => |flipDiff (volPow M p) e ω|) (M.cutLaw r) :=
      (integrable_flipDiff_volPow M p r h1 hfin e).abs
    have hle1 : ∫ ω, |flipDiff (cutFun (S n) (volPow M p)) e ω| ∂(M.cutLaw r) ≤
        ∫ ω, envelope M p r e ω ∂(M.cutLaw r) :=
      integral_mono_ae hI1 (integrable_envelope M p r h1 hfin e)
        (ae_abs_flipDiff_cutFun_volPow_le_envelope M p r h1 (S n) e)
    have hle2 : ∫ ω, |flipDiff (volPow M p) e ω| ∂(M.cutLaw r) ≤
        ∫ ω, envelope M p r e ω ∂(M.cutLaw r) :=
      integral_mono_ae hI2 (integrable_envelope M p r h1 hfin e)
        (ae_abs_flipDiff_volPow_le_envelope M p r h1 e)
    simp only [pivotalFlux]
    calc
      |(∫ ω, flipDiff (volPow M p) e ω ∂(M.cutLaw r)) -
          ∫ ω, flipDiff (cutFun (S n) (volPow M p)) e ω ∂(M.cutLaw r)|
          ≤ |∫ ω, flipDiff (volPow M p) e ω ∂(M.cutLaw r)| +
            |∫ ω, flipDiff (cutFun (S n) (volPow M p)) e ω ∂(M.cutLaw r)| := abs_sub _ _
      _ ≤ (∫ ω, |flipDiff (volPow M p) e ω| ∂(M.cutLaw r)) +
          ∫ ω, |flipDiff (cutFun (S n) (volPow M p)) e ω| ∂(M.cutLaw r) :=
        add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs
      _ ≤ (∫ ω, envelope M p r e ω ∂(M.cutLaw r)) +
          ∫ ω, envelope M p r e ω ∂(M.cutLaw r) := add_le_add hle2 hle1
      _ = 2 * ∫ ω, envelope M p r e ω ∂(M.cutLaw r) := by ring
  have hpt : ∀ e, Tendsto (fun n => M.cutEdgeDeriv r e *
      (pivotalFlux (M.cutLaw r) (volPow M p) e -
        pivotalFlux (M.cutLaw r) (cutFun (S n) (volPow M p)) e)) atTop (𝓝 0) := by
    intro e
    have hsub : Tendsto (fun n => pivotalFlux (M.cutLaw r) (volPow M p) e -
        pivotalFlux (M.cutLaw r) (cutFun (S n) (volPow M p)) e) atTop
        (𝓝 (pivotalFlux (M.cutLaw r) (volPow M p) e -
          pivotalFlux (M.cutLaw r) (volPow M p) e)) := tendsto_const_nhds.sub (hconv e)
    have h := hsub.const_mul (M.cutEdgeDeriv r e)
    simpa using h
  have hbF : ∀ n e, |M.cutEdgeDeriv r e *
      (pivotalFlux (M.cutLaw r) (volPow M p) e -
        pivotalFlux (M.cutLaw r) (cutFun (S n) (volPow M p)) e)| ≤
      2 * (|M.cutEdgeDeriv r e| * ∫ ω, envelope M p r e ω ∂(M.cutLaw r)) := by
    intro n e
    rw [abs_mul]
    calc
      |M.cutEdgeDeriv r e| * |pivotalFlux (M.cutLaw r) (volPow M p) e -
          pivotalFlux (M.cutLaw r) (cutFun (S n) (volPow M p)) e|
          ≤ |M.cutEdgeDeriv r e| * (2 * ∫ ω, envelope M p r e ω ∂(M.cutLaw r)) :=
        mul_le_mul_of_nonneg_left (hdiff n e) (abs_nonneg _)
      _ = 2 * (|M.cutEdgeDeriv r e| * ∫ ω, envelope M p r e ω ∂(M.cutLaw r)) := by ring
  have hGnn : ∀ e, 0 ≤ 2 * (|M.cutEdgeDeriv r e| * ∫ ω, envelope M p r e ω ∂(M.cutLaw r)) :=
    fun e => mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (hEnvnn e))
  have hsum := summable_two_deriv_mul_integral_envelope M p r hr h1 hfin
  have hmain := tendsto_sum_finset_zero_of_dominated S
    (fun n e => M.cutEdgeDeriv r e * (pivotalFlux (M.cutLaw r) (volPow M p) e -
      pivotalFlux (M.cutLaw r) (cutFun (S n) (volPow M p)) e))
    (fun e => 2 * (|M.cutEdgeDeriv r e| * ∫ ω, envelope M p r e ω ∂(M.cutLaw r)))
    hGnn hsum hbF hpt
  simpa only [insertionError, partialLimitFlux, windowFlux, ← Finset.sum_sub_distrib, mul_sub]
    using hmain

/-- The fixed-radius window flux converges to the exact higher Russo RHS. -/
theorem tendsto_windowFlux (p : ℕ) (r : ℝ) (hr : 0 < r)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hSexh : ∀ e : Sym2 M.V, ∃ n, e ∈ S n)
    (hfin : M.cutMoment (p + 2) r ≠ ⊤) :
    Tendsto (fun n => windowFlux M p (S n) r) atTop (𝓝 (rhsScalar M p r)) := by
  have h1 : M.cutMassAt r (0 : M.V) ≠ ⊤ := cutMassAt_ne_top_of_cutMoment_add_two M p r hfin
  have hfinMass : rhsMass M p r ≠ ⊤ := rhsMass_ne_top M p r
    (ne_top_of_le_ne_top hfin (cutMoment_mono_order M (p + 1) (p + 2) (by omega) r))
  have h := (tendsto_partialLimitFlux M p r hr S hSmono hSexh h1 hfinMass).sub
    (tendsto_insertionError M p r hr S hSmono hSexh hfin)
  have hid : (fun n => windowFlux M p (S n) r) = fun n =>
      partialLimitFlux M p (S n) r - insertionError M p (S n) r := by
    funext n
    rw [insertionError]
    ring
  rw [hid]
  simpa only [sub_zero] using h

/-- The paper sum vanishes at nonpositive radii. -/
theorem rhsMass_eq_zero_of_nonpos (p : ℕ) {r : ℝ} (hr : r ≤ 0) : rhsMass M p r = 0 := by
  have hzero : ∀ ω : Config M.V, PivotFlux.paperSumP M p r ω = 0 := by
    intro ω
    unfold PivotFlux.paperSumP
    have hall : (fun b => ∑' c : M.V, PivotFlux.binomWeight M p r ω 0 b c) = fun _ => 0 := by
      funext b
      have hc : (fun c => PivotFlux.binomWeight M p r ω 0 b c) = fun _ => 0 := by
        funext c
        by_cases hbc : b = c
        · subst hbc
          simp [PivotFlux.binomWeight, configIndicator_eq_ite]
        · have hdist : ¬ M.S.dist c b ≤ r := by
            intro h
            have hp : 0 < M.S.dist c b := by
              rw [M.S.dist_comm]
              exact M.S.dist_pos hbc
            linarith
          simp [PivotFlux.binomWeight, hdist]
      rw [hc]
      simp
    rw [hall]
    simp
  simp [rhsMass, hzero]

/-- The higher Russo RHS vanishes at nonpositive radii. -/
theorem rhsScalar_eq_zero_of_nonpos (p : ℕ) {r : ℝ} (hr : r ≤ 0) : rhsScalar M p r = 0 := by
  simp [rhsScalar, rhsMass_eq_zero_of_nonpos M p hr]

/-- Global Borel measurability of the higher Russo RHS. -/
theorem measurable_rhsScalar (p : ℕ)
    (hfin : ∀ x : ℝ, 0 < x → M.cutMoment (p + 2) x ≠ ⊤)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hSexh : ∀ e : Sym2 M.V, ∃ n, e ∈ S n) : Measurable (rhsScalar M p) := by
  have hconv : ∀ t : ℝ, 0 < t → Tendsto (fun n => windowFlux M p (S n) t) atTop
      (𝓝 (rhsScalar M p t)) := fun t ht => tendsto_windowFlux M p t ht S hSmono hSexh (hfin t ht)
  have hlim : rhsScalar M p = fun t =>
      if 0 < t then liminf (fun n => windowFlux M p (S n) t) atTop else 0 := by
    funext t
    by_cases ht : 0 < t
    · rw [ite_eq_left ht]
      exact (hconv t ht).liminf_eq.symm
    · rw [ite_eq_right ht, rhsScalar_eq_zero_of_nonpos M p (le_of_not_gt ht)]
  rw [hlim]
  exact Measurable.ite measurableSet_Ioi
    (Measurable.liminf fun n => measurable_windowFlux M p (S n)) measurable_const

/-- The higher Russo RHS is nonnegative at positive radii. -/
theorem rhsScalar_nonneg (p : ℕ) {r : ℝ} (hr : 0 < r) : 0 ≤ rhsScalar M p r :=
  mul_nonneg (M.coeffRHS_nonneg hr) ENNReal.toReal_nonneg

end PercLib.CriticalLRP.HigherMomentRusso
