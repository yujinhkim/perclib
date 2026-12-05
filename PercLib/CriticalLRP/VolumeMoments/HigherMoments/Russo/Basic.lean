/- Elementary finite-window and binomial facts for higher cutoff moments. -/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.Defs
public import PercLib.CriticalLRP.Analysis.Cutoff.SecondMoment.Integrated.WindowFlux

/-!
# Higher-moment integrated Russo analysis: Basic.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.HigherMomentRusso

open Orchestration

variable (M : SourceModelData)

/-- The ordinary power is measurable in the configuration. -/
theorem measurable_volPow (p : ℕ) : Measurable (volPow M p) :=
  (ENNReal.measurable_toReal.comp (measurable_clusterVol (0 : M.V))).pow_const p

/-- A windowed ordinary power is monotone in the configuration. -/
theorem monotone_cutFun_volPow (p : ℕ) (S : Finset (Sym2 M.V)) :
    Monotone (cutFun S (volPow M p)) := by
  intro ω ω' h
  have hcut : ∀ e, e ∈ cutConfig S ω → e ∈ cutConfig S ω' := fun e he => ⟨h he.1, he.2⟩
  have hle := clusterVol_mono hcut (0 : M.V)
  have hne : clusterVol (cutConfig S ω') (0 : M.V) ≠ ⊤ :=
    clusterVol_ne_top_of_subset_finset (fun e he => he.2) (0 : M.V)
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hne hle) p

/-- Window flips of an ordinary power are nonnegative. -/
theorem flipDiff_cutFun_volPow_nonneg (p : ℕ) (S : Finset (Sym2 M.V))
    (e : Sym2 M.V) (ω : Config M.V) : 0 ≤ flipDiff (cutFun S (volPow M p)) e ω := by
  have hsub : forceOn {e} (∅ : Config M.V) ω ⊆ forceOn {e} ({e} : Config M.V) ω := by
    intro e' he'
    simp only [forceOn, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, false_and, or_false] at he' ⊢
    tauto
  exact sub_nonneg.mpr (monotone_cutFun_volPow M p S hsub)

/-- Every finite-window ordinary-power flux is nonnegative at positive radii. -/
theorem windowFlux_nonneg_of_pos (p : ℕ) (S : Finset (Sym2 M.V)) {r : ℝ} (hr : 0 < r) :
    0 ≤ windowFlux M p S r := by
  apply Finset.sum_nonneg
  intro e _
  apply mul_nonneg (M.cutEdgeDeriv_nonneg (M.neg_deriv_K_nonneg hr) e)
  exact integral_nonneg fun ω => flipDiff_cutFun_volPow_nonneg M p S e ω

/-- Finite-edge Russo at an off-corner radius for the exact ordinary-power functional. -/
theorem hasDerivAt_windowMoment (p : ℕ) (S : Finset (Sym2 M.V)) {r : ℝ}
    (hoff : r ∉ M.cornerRadii) (hr : 0 < r) :
    HasDerivAt (windowMoment M p S) (windowFlux M p S r) r := by
  exact M.hasDerivAt_integral_cutFun_cutLaw S (volPow M p) hoff
    (M.K_diff.differentiableAt (isOpen_Ioi.mem_nhds hr))

/-- The finite-window Russo flux is measurable in the radius. -/
theorem measurable_windowFlux (p : ℕ) (S : Finset (Sym2 M.V)) :
    Measurable (windowFlux M p S) := by
  unfold windowFlux
  apply Finset.measurable_sum
  intro e he
  exact (M.measurable_cutEdgeDeriv e).mul
    (M.measurable_pivotalFlux_cutFun S (volPow M p) e he)

/-- Window moments converge to the actual ordinary cutoff moment by monotone convergence. -/
theorem tendsto_windowMoment (p : ℕ) (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hS : ∀ e : Sym2 M.V, ∃ k, e ∈ S k) {r : ℝ} (hfin : M.cutMoment p r ≠ ⊤) :
    Tendsto (fun k => windowMoment M p (S k) r) atTop (𝓝 (M.cutMomentReal p r)) := by
  classical
  have hmeas : ∀ k, Measurable fun ω : Config M.V =>
      clusterVol (cutConfig (S k) ω) (0 : M.V) ^ p := by
    intro k
    exact ((measurable_clusterVol (0 : M.V)).comp (measurable_cutConfig (S k))).pow_const p
  have hmonoP : Monotone fun k (ω : Config M.V) =>
      clusterVol (cutConfig (S k) ω) (0 : M.V) ^ p := by
    intro m n hmn ω
    have hcut : ∀ e, e ∈ cutConfig (S m) ω → e ∈ cutConfig (S n) ω :=
      fun e he => ⟨he.1, hSmono hmn he.2⟩
    exact pow_le_pow_left₀ (by positivity : (0 : ℝ≥0∞) ≤ _)
      (clusterVol_mono hcut (0 : M.V)) p
  have hint : ∀ k, windowMoment M p (S k) r =
      (∫⁻ ω, clusterVol (cutConfig (S k) ω) (0 : M.V) ^ p ∂(M.cutLaw r)).toReal := by
    intro k
    have hfm : AEMeasurable (fun ω : Config M.V =>
        clusterVol (cutConfig (S k) ω) (0 : M.V) ^ p) (M.cutLaw r) := (hmeas k).aemeasurable
    have hle : ∫⁻ ω, clusterVol (cutConfig (S k) ω) (0 : M.V) ^ p ∂(M.cutLaw r) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (lintegral_mono fun ω =>
        pow_le_pow_left₀ (by positivity : (0 : ℝ≥0∞) ≤ _)
          (clusterVol_mono (cutConfig_subset (S k) ω) (0 : M.V)) p)
    rw [windowMoment]
    rw [show (fun ω => cutFun (S k) (volPow M p) ω) =
        fun ω => (clusterVol (cutConfig (S k) ω) (0 : M.V) ^ p).toReal from by
      funext ω
      simp only [cutFun_apply, restrConfig_restrict, volPow, ENNReal.toReal_pow]]
    exact integral_toReal hfm (ae_lt_top' hfm hle)
  have hsup : (fun ω : Config M.V => ⨆ k, clusterVol (cutConfig (S k) ω) (0 : M.V) ^ p) =
      fun ω => clusterVol ω (0 : M.V) ^ p := by
    funext ω
    refine le_antisymm (iSup_le fun k => ?_) ?_
    · exact pow_le_pow_left₀ (by positivity : (0 : ℝ≥0∞) ≤ _)
        (clusterVol_mono (cutConfig_subset (S k) ω) (0 : M.V)) p
    · have hcomp : Tendsto (fun k => clusterVol (cutConfig (S k) ω) (0 : M.V) ^ p) atTop
          (𝓝 (clusterVol ω (0 : M.V) ^ p)) :=
        ((ENNReal.continuous_pow p).tendsto _).comp (clusterVol_cutConfig_tendsto S hSmono hS ω 0)
      have htup := tendsto_atTop_iSup (fun m n hmn => hmonoP hmn ω)
      exact le_of_eq (tendsto_nhds_unique hcomp htup)
  have hstep : Tendsto
      (fun k => ∫⁻ ω, clusterVol (cutConfig (S k) ω) (0 : M.V) ^ p ∂(M.cutLaw r)) atTop
      (𝓝 (∫⁻ ω, clusterVol ω (0 : M.V) ^ p ∂(M.cutLaw r))) := by
    have hval : (⨆ k, ∫⁻ ω, clusterVol (cutConfig (S k) ω) (0 : M.V) ^ p ∂(M.cutLaw r)) =
        ∫⁻ ω, clusterVol ω (0 : M.V) ^ p ∂(M.cutLaw r) := by
      rw [← lintegral_iSup hmeas hmonoP, hsup]
    rw [← hval]
    exact tendsto_atTop_iSup fun m n hmn => lintegral_mono fun ω => hmonoP hmn ω
  have hto := (ENNReal.tendsto_toReal hfin).comp hstep
  simpa only [hint, Function.comp_def, SourceModelData.cutMomentReal,
    SourceModelData.cutMoment] using hto

/-- Window increments inherit convergence from the two endpoint moments. -/
theorem tendsto_windowMoment_sub (p : ℕ) (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hS : ∀ e : Sym2 M.V, ∃ k, e ∈ S k) {a x : ℝ}
    (hfinx : M.cutMoment p x ≠ ⊤) (hfina : M.cutMoment p a ≠ ⊤) :
    Tendsto (fun k => windowMoment M p (S k) x - windowMoment M p (S k) a) atTop
      (𝓝 (M.cutMomentReal p x - M.cutMomentReal p a)) :=
  (tendsto_windowMoment M p S hSmono hS hfinx).sub (tendsto_windowMoment M p S hSmono hS hfina)

/-- The unexcluded oriented weight is measurable in the configuration. -/
theorem measurable_unexclPairWeight (p : ℕ) (r : ℝ) (b c : M.V) :
    Measurable fun ω : Config M.V => unexclPairWeight M p r ω b c := by
  exact (((measurable_const.mul
    (measurable_configIndicator (measurableSet_connects (0 : M.V) b))).mul
      measurable_const).mul (Measurable.ennreal_ofReal
        ((((measurable_clusterVolR b).add (measurable_clusterVolR c)).pow_const p).sub
          ((measurable_clusterVolR b).pow_const p))))

/-- The unexcluded edge weight is measurable in the configuration. -/
theorem measurable_unexclEdgeWeight (p : ℕ) (r : ℝ) (e : Sym2 M.V) :
    Measurable fun ω : Config M.V => unexclEdgeWeight M p r ω e := by
  induction e using Sym2.ind with
  | h x y =>
    exact (measurable_unexclPairWeight M p r x y).add (measurable_unexclPairWeight M p r y x)

/-- The off-support pair majorant is measurable. -/
theorem measurable_bigPair (p : ℕ) (x y : M.V) :
    Measurable fun ω : Config M.V => bigPair M p ω x y :=
  measurable_const.mul ((((measurable_clusterVol (0 : M.V)).pow_const p).add
    ((measurable_clusterVol x).pow_const p)).add ((measurable_clusterVol y).pow_const p))

/-- The off-support edge majorant is measurable. -/
theorem measurable_bigEdge (p : ℕ) (e : Sym2 M.V) :
    Measurable fun ω : Config M.V => bigEdge M p ω e := by
  induction e using Sym2.ind with
  | h x y => exact measurable_bigPair M p x y

/-- The extended envelope is measurable. -/
theorem measurable_envelopeE (p : ℕ) (r : ℝ) (e : Sym2 M.V) :
    Measurable fun ω : Config M.V => envelopeE M p r e ω := by
  apply Measurable.add
  · exact (measurable_unexclEdgeWeight M p r e).comp
      (PercLib.Probability.measurable_diff_singleton e)
  · by_cases h : M.cutEdgeDeriv r e = 0
    · simp only [h, ite_true]
      exact (measurable_bigEdge M p e).comp (PercLib.Probability.measurable_diff_singleton e)
    · simp only [h, ite_false]
      exact measurable_const

/-- The real ghost envelope is measurable and nonnegative. -/
theorem measurable_envelope (p : ℕ) (r : ℝ) (e : Sym2 M.V) :
    Measurable (envelope M p r e) :=
  ENNReal.measurable_toReal.comp (measurable_envelopeE M p r e)

/-- Nonnegativity of the real ghost envelope. -/
theorem envelope_nonneg (p : ℕ) (r : ℝ) (e : Sym2 M.V) (ω : Config M.V) :
    0 ≤ envelope M p r e ω := ENNReal.toReal_nonneg

end PercLib.CriticalLRP.HigherMomentRusso
