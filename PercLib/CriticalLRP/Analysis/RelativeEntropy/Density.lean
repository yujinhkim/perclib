/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0 license as described in the file
LICENSE.

Integrated from the accepted Ultramath candidate `smx0lefju/m2`, direction C.

# Full-depth relative entropy from explicit finite-depth densities

Source: T. Hutchcroft, *On the derivation of mean-field percolation critical exponents from the
triangle condition* (arXiv:2106.06400), Section 3, (3.6) → (3.7): the relative entropy of the
stopped transcript is at most the supremum of the relative entropies of its finite-depth
truncations, and the truncated densities are explicit.

The input of this file is the actual output of a finite-depth chain rule: a filtration `ℱ` of
`ℕ`, two finite measures `f, g`, and a sequence of *explicit densities* `ψ n` of the depth-`n`
law of `f` with respect to the depth-`n` law of `g`.  No infinite-depth object is assumed: the
law `f` is already given, and `ψ n` describes its depth-`n` restriction.

From a uniform finite-depth entropy budget `∫ klFun(ψ n) dg ≤ C` we prove

* the sequence `ψ n` is a uniformly integrable martingale (`g`-a.e. it is the conditional
  density of `f` given the depth-`n` σ-algebra);
* `f` is absolutely continuous with respect to `g`, with density the almost-sure limit of
  `ψ n` (so the absolute-continuity hypothesis of `KLDepth.lean` is *derived*, not assumed);
* the full-depth divergence is at most `C` (`klDiv_le_of_density_budget`).

The proofs use Lévy's upward theorem, the martingale convergence theorem, de la Vallée
Poussin/uniform-integrability from the `L log L` budget, the π-system `⋃ n ℱ n` and
Dynkin's uniqueness of finite measures on a generating π-system.

The final theorem `klDiv_le_of_forall_lintegral_le` has weaker hypotheses: the densities `Ψ n`
need only be measurable for the *full* σ-algebra, and are required to reproduce the depth-`n`
mass of `f` and to have a uniformly bounded divergence.  The depth-`n` measurability is recovered
by conditioning on the filtration (conditional Jensen), so the theorem assumes no absolute
continuity of the full pair at all: absolute continuity, the identification of the full density
and the bound at infinite depth are all conclusions.

A non-vacuous instance is proved in `witness_two_point`: on `Bool` with the constant filtration,
the point mass at `true`, the uniform law and the density `2 · 1_{true}` meet the hypotheses with
budget `log 2 ≠ 0`.  `iSup_cyl` discharges the generating hypothesis for the product space
`ℕ → A`, which is the space of infinite transcripts.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Full-depth relative entropy from explicit finite-depth densities
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory InformationTheory Filter
open scoped ENNReal NNReal Topology

namespace LRP
namespace KLDepth

variable {α : Type*} {mα : MeasurableSpace α} {f g : Measure α} {ℱ : Filtration ℕ mα}
  {ψ : ℕ → α → ℝ}

/-- The data of an explicit compatible family of finite-depth densities: `ψ n` is the density of
the depth-`n` restriction of `f` with respect to the depth-`n` restriction of `g`. -/
structure IsDepthDensity (ℱ : Filtration ℕ mα) (f g : Measure α) (ψ : ℕ → α → ℝ) :
    Prop where
  /-- `ψ n` is measurable for the depth-`n` σ-algebra. -/
  measurable : ∀ n, StronglyMeasurable[↑(ℱ n)] (ψ n)
  /-- `ψ n` is pointwise nonnegative. -/
  nonneg : ∀ n x, 0 ≤ ψ n x
  /-- `ψ n` is the density of the depth-`n` restriction of `f` with respect to that of `g`. -/
  dens : ∀ n (B : Set α), MeasurableSet[↑(ℱ n)] B →
    ∫⁻ x in B, ENNReal.ofReal (ψ n x) ∂g = f B

/-- A uniform finite-depth entropy budget. -/
structure HasDepthBudget (g : Measure α) (ψ : ℕ → α → ℝ) (C : ℝ≥0∞) : Prop where
  /-- every finite-depth divergence is at most `C`. -/
  budget : ∀ n, ∫⁻ x, ENNReal.ofReal (klFun (ψ n x)) ∂g ≤ C

variable [IsFiniteMeasure f] [IsFiniteMeasure g]
  {hψ : IsDepthDensity ℱ f g ψ} {C : ℝ≥0∞} {hb : HasDepthBudget g ψ C}

omit [IsFiniteMeasure f] [IsFiniteMeasure g] in
include hψ in
/-- The total mass identity for the depth-`n` density. -/
theorem lintegral_psi (n : ℕ) : ∫⁻ x, ENNReal.ofReal (ψ n x) ∂g = f Set.univ := by
  have h := hψ.dens n Set.univ MeasurableSet.univ
  simpa using h

omit [IsFiniteMeasure g] in
include hψ in
/-- Each depth-`n` density is integrable. -/
theorem integrable_psi (n : ℕ) : Integrable (ψ n) g := by
  have hfin : ∫⁻ x, ENNReal.ofReal (ψ n x) ∂g ≠ ⊤ := by
    rw [lintegral_psi (hψ := hψ) n]
    exact (measure_lt_top f Set.univ).ne
  have hae : AEMeasurable (fun x => ENNReal.ofReal (ψ n x)) g :=
    ((hψ.measurable n).mono (ℱ.le n)).measurable.aemeasurable.ennreal_ofReal
  have := integrable_toReal_of_lintegral_ne_top hae hfin
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  exact ENNReal.toReal_ofReal (hψ.nonneg n x)

omit [IsFiniteMeasure g] in
include hψ in
/-- The real-valued total mass identity. -/
theorem integral_psi (n : ℕ) : ∫ x, ψ n x ∂g = (f Set.univ).toReal := by
  have h1 : ENNReal.ofReal (∫ x, ψ n x ∂g) = ∫⁻ x, ENNReal.ofReal (ψ n x) ∂g :=
    ofReal_integral_eq_lintegral_ofReal (integrable_psi (hψ := hψ) n)
      (Filter.Eventually.of_forall fun x => hψ.nonneg n x)
  have h2 : ∫ x, ψ n x ∂g = (∫⁻ x, ENNReal.ofReal (ψ n x) ∂g).toReal := by
    rw [← h1, ENNReal.toReal_ofReal (integral_nonneg fun x => hψ.nonneg n x)]
  rw [h2, lintegral_psi (hψ := hψ) n]


omit [IsFiniteMeasure g] in
include hψ in
/-- The real-valued set-integral form of the density property. -/
theorem setIntegral_psi {n : ℕ} {B : Set α} (hB : MeasurableSet[↑(ℱ n)] B) :
    ∫ x in B, ψ n x ∂g = (f B).toReal := by
  have hint : IntegrableOn (ψ n) B g := (integrable_psi (hψ := hψ) n).integrableOn
  have h1 : ENNReal.ofReal (∫ x in B, ψ n x ∂g)
      = ∫⁻ x in B, ENNReal.ofReal (ψ n x) ∂g :=
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => hψ.nonneg n x)
  have h4 : ENNReal.ofReal (∫ x in B, ψ n x ∂g) = f B :=
    h1.trans (hψ.dens n B hB)
  rw [← h4, ENNReal.toReal_ofReal (integral_nonneg fun x => hψ.nonneg n x)]

include hψ in
/-- **The depth-`n` densities form a martingale**: they are the conditional densities of `f`
given the depth-`n` σ-algebra. -/
theorem martingale_psi : Martingale ψ ℱ g := by
  constructor
  · exact hψ.measurable
  · intro i j hij
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i) (integrable_psi (hψ := hψ) j)
      ?_ ?_ ?_).symm
    · intro s _ _
      exact (integrable_psi (hψ := hψ) i).integrableOn
    · intro s hs _
      rw [setIntegral_psi (hψ := hψ) hs, setIntegral_psi (hψ := hψ) (ℱ.mono hij s hs)]
    · exact (hψ.measurable i).aestronglyMeasurable


omit [IsFiniteMeasure f] [IsFiniteMeasure g] in
include hψ hb in
/-- `klFun ∘ ψ n` is integrable under a finite budget. -/
theorem integrable_klFun (hC : C ≠ ⊤) (n : ℕ) : Integrable (fun x => klFun (ψ n x)) g := by
  have hfin : ∫⁻ x, ENNReal.ofReal (klFun (ψ n x)) ∂g ≠ ⊤ :=
    ne_top_of_le_ne_top hC (hb.budget n)
  have hae : AEMeasurable (fun x => ENNReal.ofReal (klFun (ψ n x))) g :=
    ((InformationTheory.continuous_klFun.comp_stronglyMeasurable
      (hψ.measurable n)).mono (ℱ.le n)).measurable.aemeasurable.ennreal_ofReal
  have := integrable_toReal_of_lintegral_ne_top hae hfin
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  exact ENNReal.toReal_ofReal (klFun_nonneg (hψ.nonneg n x))

omit [IsFiniteMeasure f] [IsFiniteMeasure g] in
include hψ hb in
/-- The real-valued form of the budget. -/
theorem integral_klFun_le (hC : C ≠ ⊤) (n : ℕ) :
    ∫ x, klFun (ψ n x) ∂g ≤ C.toReal := by
  have h1 : ENNReal.ofReal (∫ x, klFun (ψ n x) ∂g)
      = ∫⁻ x, ENNReal.ofReal (klFun (ψ n x)) ∂g :=
    ofReal_integral_eq_lintegral_ofReal (integrable_klFun (hψ := hψ) (hb := hb) hC n)
      (Filter.Eventually.of_forall fun x => klFun_nonneg (hψ.nonneg n x))
  have h2 : ENNReal.ofReal (∫ x, klFun (ψ n x) ∂g) ≤ C := h1.trans_le (hb.budget n)
  calc ∫ x, klFun (ψ n x) ∂g
      = (ENNReal.ofReal (∫ x, klFun (ψ n x) ∂g)).toReal :=
        (ENNReal.toReal_ofReal (integral_nonneg fun x => klFun_nonneg (hψ.nonneg n x))).symm
    _ ≤ C.toReal := ENNReal.toReal_mono hC h2

/-- The pointwise estimate behind uniform integrability: above the level `c`, `ψ log ψ` (hence
`ψ`) is controlled by `klFun ψ` and `log c`. -/
theorem self_le_two_mul_klFun_div_log {y c : ℝ} (hc : 0 < c) (hlog : 2 ≤ Real.log c)
    (hy : c ≤ y) : y ≤ 2 * klFun y / Real.log c := by
  have hlogc : 0 < Real.log c := by linarith
  have hy0 : 0 ≤ y := le_trans hc.le hy
  have hylogc : Real.log c ≤ Real.log y := Real.log_le_log hc hy
  have hlogy : 2 ≤ Real.log y := le_trans hlog hylogc
  have hkl : klFun y = y * Real.log y + 1 - y := rfl
  have step1 : y * (Real.log c / 2) ≤ y * Real.log y - y := by
    have hA : y * (Real.log c / 2) ≤ y * (Real.log y / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hy0
    have hB : y * (Real.log y / 2) ≤ y * Real.log y - y := by nlinarith
    exact hA.trans hB
  have step2 : y * (Real.log c / 2) ≤ klFun y := by rw [hkl]; linarith
  rw [le_div_iff₀ hlogc]
  linarith

omit [IsFiniteMeasure f] [IsFiniteMeasure g] in
include hψ hb in
/-- The truncation bound: the mass of the level set `{ψ n ≥ c}` is controlled by the budget and
`log c`. -/
theorem lintegral_psi_ge_le (n : ℕ) {c : ℝ} (hc : 0 < c)
    (hlog : 2 ≤ Real.log c) :
    ∫⁻ x in {x | c ≤ ψ n x}, ENNReal.ofReal (ψ n x) ∂g
      ≤ ENNReal.ofReal (2 / Real.log c) * C := by
  set t : Set α := {x | c ≤ ψ n x} with ht
  set F : α → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (2 / Real.log c) * ENNReal.ofReal (klFun (ψ n x)) with hF
  have htmeas : MeasurableSet t :=
    measurableSet_le measurable_const ((hψ.measurable n).mono (ℱ.le n)).measurable
  have hklmeas : Measurable (fun x => ENNReal.ofReal (klFun (ψ n x))) :=
    ((InformationTheory.continuous_klFun.comp_stronglyMeasurable
      (hψ.measurable n)).mono (ℱ.le n)).measurable.ennreal_ofReal
  have hFmeas : Measurable F := measurable_const.mul hklmeas
  have hpt : ∀ x ∈ t, ENNReal.ofReal (ψ n x) ≤ F x := by
    intro x hx
    have h1 : ψ n x ≤ 2 / Real.log c * klFun (ψ n x) := by
      have h0 := self_le_two_mul_klFun_div_log hc hlog hx
      have heq : (2 : ℝ) * klFun (ψ n x) / Real.log c = 2 / Real.log c * klFun (ψ n x) := by
        ring
      rwa [heq] at h0
    change ENNReal.ofReal (ψ n x)
      ≤ ENNReal.ofReal (2 / Real.log c) * ENNReal.ofReal (klFun (ψ n x))
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h1
  have h1 : ∫⁻ x in t, ENNReal.ofReal (ψ n x) ∂g ≤ ∫⁻ x in t, F x ∂g := by
    refine setLIntegral_mono' htmeas hpt
  have h3 : ∫⁻ x in t, F x ∂g ≤ ∫⁻ x, F x ∂g := setLIntegral_le_lintegral t F
  have h4 : ∫⁻ x, F x ∂g
      = ENNReal.ofReal (2 / Real.log c) * ∫⁻ x, ENNReal.ofReal (klFun (ψ n x)) ∂g := by
    rw [hF]
    exact lintegral_const_mul _ hklmeas
  have h5 : ENNReal.ofReal (2 / Real.log c) * ∫⁻ x, ENNReal.ofReal (klFun (ψ n x)) ∂g
      ≤ ENNReal.ofReal (2 / Real.log c) * C := by
    gcongr
    exact hb.budget n
  calc ∫⁻ x in t, ENNReal.ofReal (ψ n x) ∂g
      ≤ ∫⁻ x in t, F x ∂g := h1
    _ ≤ ∫⁻ x, F x ∂g := h3
    _ = ENNReal.ofReal (2 / Real.log c) * ∫⁻ x, ENNReal.ofReal (klFun (ψ n x)) ∂g := h4
    _ ≤ ENNReal.ofReal (2 / Real.log c) * C := h5


omit [IsFiniteMeasure f] [IsFiniteMeasure g] in
/-- A truncation level at which the level-set mass is below `ε`. -/
theorem exists_truncation_level (hC : C ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ 2 ≤ Real.log c ∧ ENNReal.ofReal (2 / Real.log c) * C ≤ ε := by
  by_cases hεtop : ε = ⊤
  · refine ⟨Real.exp 2, Real.exp_pos 2, ?_, ?_⟩
    · rw [Real.log_exp]
    · rw [hεtop]
      exact le_top
  · set M : ℝ := max 2 (2 * C.toReal / ε.toReal + 1) with hM
    have hM2 : 2 ≤ M := le_max_left _ _
    have hMpos : 0 < M := by linarith
    refine ⟨Real.exp M, Real.exp_pos M, ?_, ?_⟩
    · rw [Real.log_exp]
      exact hM2
    · rw [Real.log_exp, ← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_toReal hεtop,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_lt_of_le ENNReal.toReal_nonneg with hC0 | hCpos
      · rw [← hC0, mul_zero]
        exact ENNReal.toReal_nonneg
      · have h2 : 2 / M ≤ ε.toReal / C.toReal := by
          have hMge : 2 * C.toReal / ε.toReal ≤ M := by
            rw [hM]
            exact (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
          have hεpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
          have hkey : 2 * C.toReal ≤ ε.toReal * M := by
            have h := mul_le_mul_of_nonneg_left hMge hεpos.le
            rwa [mul_div_cancel₀ _ hεpos.ne'] at h
          have hpos : (0 : ℝ) < C.toReal * M := mul_pos hCpos hMpos
          have heq : ε.toReal / C.toReal - 2 / M
              = (ε.toReal * M - 2 * C.toReal) / (C.toReal * M) := by
            field_simp
          rw [← sub_nonneg, heq]
          exact div_nonneg (by linarith) hpos.le
        calc 2 / M * C.toReal ≤ ε.toReal / C.toReal * C.toReal := by
              exact mul_le_mul_of_nonneg_right h2 ENNReal.toReal_nonneg
          _ = ε.toReal := div_mul_cancel₀ _ hCpos.ne'

omit [IsFiniteMeasure f] in
include hψ hb in
/-- **Uniform integrability of the finite-depth densities** from the uniform `L log L` budget. -/
theorem uniformIntegrable_psi (hC : C ≠ ⊤) : UniformIntegrable ψ 1 g := by
  refine (uniformIntegrable_iff (p := 1) (f := ψ) (μ := g) le_rfl ENNReal.one_ne_top).mpr
    ⟨?_, ?_⟩
  · intro n
    exact ((hψ.measurable n).mono (ℱ.le n)).aestronglyMeasurable
  · intro ε hε
    obtain ⟨c, hc, hlog, hbound⟩ := exists_truncation_level (C := C) hC hε
    refine ⟨⟨c, hc.le⟩, fun n => ?_⟩
    have hψmeas : Measurable (ψ n) := ((hψ.measurable n).mono (ℱ.le n)).measurable
    have ht : MeasurableSet {x : α | c ≤ ψ n x} := measurableSet_le measurable_const hψmeas
    have hset : {x : α | (⟨c, hc.le⟩ : ℝ≥0) ≤ ‖ψ n x‖₊} = {x | c ≤ ψ n x} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        have h' : ((⟨c, hc.le⟩ : ℝ≥0) : ℝ) ≤ ((‖ψ n x‖₊ : ℝ≥0) : ℝ) := by
          exact_mod_cast h
        simpa [Real.coe_nnabs, abs_of_nonneg (hψ.nonneg n x)] using h'
      · intro h
        have h' : ((⟨c, hc.le⟩ : ℝ≥0) : ℝ) ≤ ((‖ψ n x‖₊ : ℝ≥0) : ℝ) := by
          simpa [Real.coe_nnabs, abs_of_nonneg (hψ.nonneg n x)] using h
        exact_mod_cast h'
    have hs : MeasurableSet {x : α | (⟨c, hc.le⟩ : ℝ≥0) ≤ ‖ψ n x‖₊} :=
      hset ▸ ht
    have hcongr :
        ∫⁻ x, ‖({x : α | (⟨c, hc.le⟩ : ℝ≥0) ≤ ‖ψ n x‖₊}.indicator (ψ n)) x‖ₑ
          ∂g
        = ∫⁻ x in {x | c ≤ ψ n x}, ENNReal.ofReal (ψ n x) ∂g := by
      rw [hset, ← lintegral_indicator ht]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ {x : α | c ≤ ψ n x}
      · have h1 : ({x : α | c ≤ ψ n x}.indicator (ψ n)) x = ψ n x :=
          Set.indicator_of_mem (f := ψ n) hx
        have h2 : ({x : α | c ≤ ψ n x}.indicator (fun x => ENNReal.ofReal (ψ n x))) x
            = ENNReal.ofReal (ψ n x) :=
          Set.indicator_of_mem (f := fun x => ENNReal.ofReal (ψ n x)) hx
        rw [h1, h2, Real.enorm_eq_ofReal (hψ.nonneg n x)]
      · have h1 : ({x : α | c ≤ ψ n x}.indicator (ψ n)) x = 0 :=
          Set.indicator_of_notMem (f := ψ n) hx
        have h2 : ({x : α | c ≤ ψ n x}.indicator (fun x => ENNReal.ofReal (ψ n x))) x = 0 :=
          Set.indicator_of_notMem (f := fun x => ENNReal.ofReal (ψ n x)) hx
        rw [h1, h2]
        simp
    have heq :
        eLpNorm (({x : α | (⟨c, hc.le⟩ : ℝ≥0) ≤ ‖ψ n x‖₊}).indicator (ψ n)) 1 g
        = ∫⁻ x in {x | c ≤ ψ n x}, ENNReal.ofReal (ψ n x) ∂g :=
      (eLpNorm_one_eq_lintegral_enorm (hψmeas.indicator hs).aestronglyMeasurable).trans hcongr
    exact heq.trans_le ((lintegral_psi_ge_le (hψ := hψ) (hb := hb) n hc hlog).trans hbound)

omit [IsFiniteMeasure g] hb in
include hψ in
/-- The `L¹` norms of the densities are bounded by the total mass. -/
theorem eLpNorm_psi_le (n : ℕ) : eLpNorm (ψ n) 1 g ≤ (f Set.univ).toNNReal := by
  rw [eLpNorm_one_eq_lintegral_enorm ((hψ.measurable n).mono (ℱ.le n)).aestronglyMeasurable]
  have h1 : ∫⁻ x, ‖ψ n x‖ₑ ∂g = ∫⁻ x, ENNReal.ofReal (ψ n x) ∂g := by
    refine lintegral_congr fun x => ?_
    exact Real.enorm_eq_ofReal (hψ.nonneg n x)
  rw [h1, lintegral_psi (hψ := hψ) n]
  exact le_of_eq (ENNReal.coe_toNNReal (measure_lt_top f Set.univ).ne).symm


/-- For a sequence in `ℝ≥0∞`, the `liminf` is at most the supremum. -/
theorem liminf_le_iSup (u : ℕ → ℝ≥0∞) : liminf u atTop ≤ ⨆ n, u n := by
  rw [liminf_eq_iSup_iInf]
  refine iSup_le fun s => iSup_le fun hs => ?_
  obtain ⟨N, hN⟩ := mem_atTop_sets.mp hs
  exact (iInf_le_of_le N (iInf_le (fun _ : N ∈ s => u N) (hN N le_rfl))).trans (le_iSup u N)

include hψ hb in
/-- Almost-sure convergence of the finite-depth densities to the limit process. -/
theorem tendsto_ae_limitProcess (hC : C ≠ ⊤) :
    ∀ᵐ x ∂g, Tendsto (fun n => ψ n x) atTop (𝓝 (Filtration.limitProcess ψ ℱ g x)) :=
  (martingale_psi (hψ := hψ)).submartingale.ae_tendsto_limitProcess_of_uniformIntegrable
    (uniformIntegrable_psi (hψ := hψ) (hb := hb) hC)

include hψ hb in
/-- The limit process is nonnegative. -/
theorem limitProcess_nonneg (hC : C ≠ ⊤) : 0 ≤ᵐ[g] Filtration.limitProcess ψ ℱ g := by
  filter_upwards [tendsto_ae_limitProcess (hψ := hψ) (hb := hb) hC] with x hx
  exact ge_of_tendsto' hx fun n => hψ.nonneg n x

include hψ hb in
/-- The `liminf` of the finite-depth densities is the limit process. -/
theorem liminf_eq_limitProcess (hC : C ≠ ⊤) :
    ∀ᵐ x ∂g, liminf (fun n => ψ n x) atTop = Filtration.limitProcess ψ ℱ g x := by
  filter_upwards [tendsto_ae_limitProcess (hψ := hψ) (hb := hb) hC] with x hx
  exact hx.liminf_eq

omit hb in
include hψ in
/-- The limit process is integrable (it is in `L¹` by the martingale convergence theorem). -/
theorem integrable_limitProcess : Integrable (Filtration.limitProcess ψ ℱ g) g :=
  ((martingale_psi (hψ := hψ)).submartingale.memLp_limitProcess (p := 1)
    (fun n => eLpNorm_psi_le (hψ := hψ) n)).integrable le_rfl

include hψ hb in
/-- The `liminf` of the finite-depth densities is nonnegative. -/
theorem liminf_nonneg (hC : C ≠ ⊤) :
    0 ≤ᵐ[g] fun x => liminf (fun n => ψ n x) atTop := by
  filter_upwards [liminf_eq_limitProcess (hψ := hψ) (hb := hb) hC,
    limitProcess_nonneg (hψ := hψ) (hb := hb) hC] with x hx hx2
  rw [hx]
  exact hx2

include hψ hb in
/-- **Absolute continuity of the full measure with density the limit of the finite-depth
densities.** -/
theorem measure_eq_withDensity (hC : C ≠ ⊤)
    (hgen : ⨆ n, (ℱ n : MeasurableSpace α) = mα) :
    f = g.withDensity (fun x => ENNReal.ofReal (liminf (fun n => ψ n x) atTop)) := by
  have hmart := martingale_psi (hψ := hψ)
  have hui := uniformIntegrable_psi (hψ := hψ) (hb := hb) hC
  have hLPint := integrable_limitProcess (hψ := hψ)
  have hLPnonneg := limitProcess_nonneg (hψ := hψ) (hb := hb) hC
  have hliminf := liminf_eq_limitProcess (hψ := hψ) (hb := hb) hC
  have hCeq : (⋃ n, {s : Set α | MeasurableSet[↑(ℱ n)] s})
      = {s : Set α | ∃ n, MeasurableSet[↑(ℱ n)] s} := by
    ext s
    simp [Set.mem_iUnion]
  have hpi : IsPiSystem {s : Set α | ∃ n, MeasurableSet[↑(ℱ n)] s} := by
    rw [← hCeq]
    exact isPiSystem_iUnion_of_monotone (fun n => {s : Set α | MeasurableSet[↑(ℱ n)] s})
      (fun n s hs t ht _ => hs.inter ht) (fun a b hab => ℱ.mono hab)
  have hgen' :
      mα = MeasurableSpace.generateFrom {s : Set α | ∃ n, MeasurableSet[↑(ℱ n)] s} :=
    hgen.symm.trans (MeasurableSpace.measurableSpace_iSup_eq ℱ)
  refine MeasureTheory.ext_of_generate_finite _ hgen' hpi ?_ ?_
  · intro s hs
    obtain ⟨n, hn⟩ := hs
    have hs' : MeasurableSet s := (ℱ.le n) s hn
    have h1 : (g.withDensity (fun x => ENNReal.ofReal (liminf (fun k => ψ k x) atTop))) s
        = ∫⁻ x in s, ENNReal.ofReal (Filtration.limitProcess ψ ℱ g x) ∂g := by
      rw [withDensity_apply _ hs']
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hliminf] with x hx using by rw [hx]
    have h2 : ∫⁻ x in s, ENNReal.ofReal (Filtration.limitProcess ψ ℱ g x) ∂g
        = ENNReal.ofReal (∫ x in s, Filtration.limitProcess ψ ℱ g x ∂g) :=
      (ofReal_integral_eq_lintegral_ofReal hLPint.integrableOn
        (ae_restrict_of_ae hLPnonneg)).symm
    have h3 : ∫ x in s, Filtration.limitProcess ψ ℱ g x ∂g = ∫ x in s, ψ n x ∂g := by
      rw [← setIntegral_condExp (ℱ.le n) hLPint hn]
      refine setIntegral_congr_ae hs' ?_
      filter_upwards [(hmart.ae_eq_condExp_limitProcess hui n).symm] with x hx _
      exact hx
    have h4 : ∫ x in s, ψ n x ∂g = (f s).toReal := setIntegral_psi (hψ := hψ) hn
    rw [h1, h2, h3, h4, ENNReal.ofReal_toReal (measure_lt_top f s).ne]
  · rw [withDensity_apply _ MeasurableSet.univ]
    rw [setLIntegral_univ]
    have h1 : ∫⁻ x, ENNReal.ofReal (liminf (fun k => ψ k x) atTop) ∂g
        = ∫⁻ x, ENNReal.ofReal (Filtration.limitProcess ψ ℱ g x) ∂g := by
      refine lintegral_congr_ae ?_
      filter_upwards [hliminf] with x hx using by rw [hx]
    have h2 : ∫⁻ x, ENNReal.ofReal (Filtration.limitProcess ψ ℱ g x) ∂g
        = ENNReal.ofReal (∫ x, Filtration.limitProcess ψ ℱ g x ∂g) :=
      (ofReal_integral_eq_lintegral_ofReal hLPint hLPnonneg).symm
    have h3 : ∫ x, Filtration.limitProcess ψ ℱ g x ∂g = ∫ x, ψ 0 x ∂g := by
      rw [← integral_condExp (μ := g) (m := ↑(ℱ 0))
        (f := Filtration.limitProcess ψ ℱ g) (ℱ.le 0)]
      refine integral_congr_ae ?_
      filter_upwards [(hmart.ae_eq_condExp_limitProcess hui 0).symm] with x hx
      exact hx
    have h4 : ∫ x, ψ 0 x ∂g = (f Set.univ).toReal := integral_psi (hψ := hψ) 0
    rw [h1, h2, h3, h4, ENNReal.ofReal_toReal (measure_lt_top f Set.univ).ne]

include hψ hb in
/-- **The full-depth divergence is bounded by the uniform finite-depth budget.**  This is the
final arrow of the entropy argument: the finite-depth chain rule supplies the densities `ψ n`
and the budget `C`, and the absolute continuity as well as the bound at infinite depth are
derived here. -/
theorem klDiv_le_of_density_budget (hC : C ≠ ⊤)
    (hgen : ⨆ n, (ℱ n : MeasurableSpace α) = mα) : klDiv f g ≤ C := by
  have hmeasure := measure_eq_withDensity (hψ := hψ) (hb := hb) hC hgen
  have hac : f ≪ g := hmeasure ▸ withDensity_absolutelyContinuous g _
  have hmeas_li : Measurable (fun x => liminf (fun n => ψ n x) atTop) :=
    Measurable.liminf fun n => ((hψ.measurable n).mono (ℱ.le n)).measurable
  have hrn : f.rnDeriv g =ᵐ[g] (fun x => ENNReal.ofReal (liminf (fun n => ψ n x) atTop)) := by
    rw [hmeasure]
    exact Measure.rnDeriv_withDensity g hmeas_li.ennreal_ofReal
  have hstep : ∫⁻ x, ENNReal.ofReal (klFun ((f.rnDeriv g x).toReal)) ∂g
      = ∫⁻ x, ENNReal.ofReal (klFun (liminf (fun n => ψ n x) atTop)) ∂g := by
    refine lintegral_congr_ae ?_
    filter_upwards [hrn, liminf_nonneg (hψ := hψ) (hb := hb) hC] with x hx hx2
    rw [hx, ENNReal.toReal_ofReal hx2]
  rw [klDiv_eq_lintegral_klFun_of_ac hac, hstep]
  have hconv := tendsto_ae_limitProcess (hψ := hψ) (hb := hb) hC
  have hliminf := liminf_eq_limitProcess (hψ := hψ) (hb := hb) hC
  have hmeas : ∀ n, Measurable (fun x => ENNReal.ofReal (klFun (ψ n x))) :=
    fun n => ((InformationTheory.continuous_klFun.comp_stronglyMeasurable
      (hψ.measurable n)).mono (ℱ.le n)).measurable.ennreal_ofReal
  have hfat := lintegral_liminf_le (μ := g) (u := atTop)
    (f := fun n x => ENNReal.ofReal (klFun (ψ n x))) hmeas
  have hlim : ∀ᵐ x ∂g, liminf (fun n => ENNReal.ofReal (klFun (ψ n x))) atTop
      = ENNReal.ofReal (klFun (liminf (fun n => ψ n x) atTop)) := by
    filter_upwards [hconv, hliminf] with x hx hx2
    rw [hx2]
    exact ((ENNReal.continuous_ofReal.tendsto _).comp
      ((InformationTheory.continuous_klFun.tendsto _).comp hx)).liminf_eq
  calc ∫⁻ x, ENNReal.ofReal (klFun (liminf (fun n => ψ n x) atTop)) ∂g
      = ∫⁻ x, liminf (fun n => ENNReal.ofReal (klFun (ψ n x))) atTop ∂g :=
        (lintegral_congr_ae hlim).symm
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (klFun (ψ n x)) ∂g) atTop := hfat
    _ ≤ C := (le_trans (liminf_le_iSup _) (iSup_le fun n => hb.budget n))


/-! ### From finite-depth densities to the full-depth bound

The hypotheses here are exactly what a finite-depth chain rule produces: an `ℝ≥0∞`-valued
density `Ψ n` of the depth-`n` restriction of `f` with respect to that of `g`, and a uniform bound
on the depth-`n` divergences `∫ klFun(Ψ n) dg`.  No measurability of `Ψ n` for the depth-`n`
σ-algebra, and no absolute continuity of the full pair, is assumed: both are consequences. -/

section FromLintegral

variable {Ψ : ℕ → α → ℝ≥0∞}

/-- The conditional expectation of a finite density is a finite-density in the sense of
`IsDepthDensity` (after taking the positive part). -/
theorem isDepthDensity_condExp
    (hΨ_meas : ∀ n, Measurable (Ψ n))
    (hΨ_dens : ∀ n (B : Set α), MeasurableSet[↑(ℱ n)] B →
      ∫⁻ x in B, Ψ n x ∂g = f B) :
    IsDepthDensity ℱ f g (fun n x => max (g[fun y => (Ψ n y).toReal | ↑(ℱ n)] x) 0) where
  measurable n := by
    have h1 : Measurable[↑(ℱ n)] (fun x => g[fun y => (Ψ n y).toReal | ↑(ℱ n)] x) :=
      stronglyMeasurable_condExp.measurable
    exact (h1.max measurable_const).stronglyMeasurable
  nonneg n x := le_max_right _ _
  dens n B hB := by
    set φ : α → ℝ := fun x => g[fun y => (Ψ n y).toReal | ↑(ℱ n)] x with hφ
    have hφsm : StronglyMeasurable[↑(ℱ n)] φ := stronglyMeasurable_condExp
    have hfin : ∫⁻ x, Ψ n x ∂g ≠ ⊤ := by
      have h2 : ∫⁻ x, Ψ n x ∂g = f Set.univ := by
        rw [← setLIntegral_univ, hΨ_dens n Set.univ MeasurableSet.univ]
      rw [h2]
      exact (measure_lt_top f Set.univ).ne
    have hΨfin : ∀ᵐ x ∂g, Ψ n x < ⊤ := ae_lt_top (hΨ_meas n) hfin
    have hpos : ∀ᵐ x ∂g, 0 ≤ φ x := by
      have h := condExp_nonneg (μ := g) (m := ↑(ℱ n)) (f := fun y => (Ψ n y).toReal)
        (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
      filter_upwards [h] with x hx
      simpa only [Pi.zero_apply] using hx
    have hint : Integrable (fun y => (Ψ n y).toReal) g :=
      integrable_toReal_of_lintegral_ne_top (hΨ_meas n).aemeasurable hfin
    have hφint : Integrable φ g := integrable_condExp
    have h1 : ∫⁻ x in B, ENNReal.ofReal (max (φ x) 0) ∂g
        = ∫⁻ x in B, ENNReal.ofReal (φ x) ∂g := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hpos] with x hx
      rw [max_eq_left hx]
    have h2 : ∫⁻ x in B, ENNReal.ofReal (φ x) ∂g = ∫⁻ x in B, Ψ n x ∂g := by
      have hφeq : ∫ x in B, φ x ∂g = ∫ x in B, (Ψ n x).toReal ∂g :=
        setIntegral_condExp (ℱ.le n) hint hB
      have h3 : ∫⁻ x in B, ENNReal.ofReal (φ x) ∂g
          = ENNReal.ofReal (∫ x in B, (Ψ n x).toReal ∂g) := by
        rw [← hφeq]
        exact (ofReal_integral_eq_lintegral_ofReal hφint.integrableOn
          (ae_restrict_of_ae hpos)).symm
      have h4 : ∫⁻ x in B, ENNReal.ofReal ((Ψ n x).toReal) ∂g
          = ∫⁻ x in B, Ψ n x ∂g := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hΨfin] with x hx
        rw [ENNReal.ofReal_toReal hx.ne]
      have h5 : ∫⁻ x in B, ENNReal.ofReal ((Ψ n x).toReal) ∂g
          = ENNReal.ofReal (∫ x in B, (Ψ n x).toReal ∂g) :=
        (ofReal_integral_eq_lintegral_ofReal hint.integrableOn
          (Filter.Eventually.of_forall fun x => ENNReal.toReal_nonneg)).symm
      rw [h3, ← h5, h4]
    rw [h1, h2, hΨ_dens n B hB]

/-- The uniform budget transfers to the conditional expectations by conditional Jensen. -/
theorem hasDepthBudget_condExp (hC : C ≠ ⊤)
    (hΨ_meas : ∀ n, Measurable (Ψ n))
    (hΨ_dens : ∀ n (B : Set α), MeasurableSet[↑(ℱ n)] B →
      ∫⁻ x in B, Ψ n x ∂g = f B)
    (hΨ_budget : ∀ n, ∫⁻ x, ENNReal.ofReal (klFun ((Ψ n x).toReal)) ∂g ≤ C) :
    HasDepthBudget g (fun n x => max (g[fun y => (Ψ n y).toReal | ↑(ℱ n)] x) 0) C where
  budget n := by
    set φ : α → ℝ := fun x => g[fun y => (Ψ n y).toReal | ↑(ℱ n)] x with hφ
    have hpos : ∀ᵐ x ∂g, 0 ≤ φ x := by
      have h := condExp_nonneg (μ := g) (m := ↑(ℱ n)) (f := fun y => (Ψ n y).toReal)
        (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
      filter_upwards [h] with x hx
      simpa only [Pi.zero_apply] using hx
    have hfin : ∫⁻ x, ENNReal.ofReal (klFun ((Ψ n x).toReal)) ∂g ≠ ⊤ :=
      ne_top_of_le_ne_top hC (hΨ_budget n)
    have hklint : Integrable (fun y => klFun ((Ψ n y).toReal)) g := by
      have hae : AEMeasurable (fun y => ENNReal.ofReal (klFun ((Ψ n y).toReal))) g :=
        ((InformationTheory.continuous_klFun.measurable.comp
          (hΨ_meas n).ennreal_toReal).ennreal_ofReal) |>.aemeasurable
      refine (integrable_toReal_of_lintegral_ne_top hae hfin).congr
        (Filter.Eventually.of_forall fun y => ?_)
      exact ENNReal.toReal_ofReal (klFun_nonneg ENNReal.toReal_nonneg)
    have hint : Integrable (fun y => (Ψ n y).toReal) g := by
      have h2 : ∫⁻ x, Ψ n x ∂g = f Set.univ := by
        rw [← setLIntegral_univ, hΨ_dens n Set.univ MeasurableSet.univ]
      exact integrable_toReal_of_lintegral_ne_top (hΨ_meas n).aemeasurable
        (by rw [h2]; exact (measure_lt_top f Set.univ).ne)
    -- conditional Jensen
    have hJ : klFun ∘ φ ≤ᵐ[g] g[fun y => klFun ((Ψ n y).toReal) | ↑(ℱ n)] :=
      ConvexOn.map_condExp_le (μ := g) (m := ↑(ℱ n)) (φ := klFun) (s := Set.Ici 0)
        (f := fun y => (Ψ n y).toReal) (ℱ.le n) convexOn_klFun
        (continuous_klFun.continuousOn.lowerSemicontinuousOn)
        (ae_of_all _ fun _ => ENNReal.toReal_nonneg) isClosed_Ici hint hklint
    have hcondint : Integrable (g[fun y => klFun ((Ψ n y).toReal) | ↑(ℱ n)]) g :=
      integrable_condExp
    have hJ' : ∀ᵐ a ∂g, ‖klFun (φ a)‖
        ≤ g[fun y => klFun ((Ψ n y).toReal) | ↑(ℱ n)] a := by
      filter_upwards [hJ, hpos] with a ha hp
      rw [Real.norm_eq_abs, abs_of_nonneg (klFun_nonneg hp)]
      exact ha
    have hklφ : Integrable (fun x => klFun (φ x)) g :=
      hcondint.mono' ((InformationTheory.continuous_klFun.measurable.comp
        ((stronglyMeasurable_condExp (μ := g) (m := ↑(ℱ n))
          (f := fun y => (Ψ n y).toReal)).mono (ℱ.le n)).measurable)).aestronglyMeasurable hJ'
    have hJint : ∫ x, klFun (φ x) ∂g ≤ ∫ x, klFun ((Ψ n x).toReal) ∂g := by
      calc ∫ x, klFun (φ x) ∂g
          ≤ ∫ x, g[fun y => klFun ((Ψ n y).toReal) | ↑(ℱ n)] x ∂g :=
            integral_mono_ae hklφ hcondint hJ
        _ = ∫ x, klFun ((Ψ n x).toReal) ∂g := integral_condExp _
    -- the budget in real form
    have hbud : ∫ x, klFun ((Ψ n x).toReal) ∂g ≤ C.toReal := by
      have h1 : ENNReal.ofReal (∫ x, klFun ((Ψ n x).toReal) ∂g)
          = ∫⁻ x, ENNReal.ofReal (klFun ((Ψ n x).toReal)) ∂g :=
        ofReal_integral_eq_lintegral_ofReal hklint
          (Filter.Eventually.of_forall fun x => klFun_nonneg ENNReal.toReal_nonneg)
      calc ∫ x, klFun ((Ψ n x).toReal) ∂g
          = (ENNReal.ofReal (∫ x, klFun ((Ψ n x).toReal) ∂g)).toReal :=
            (ENNReal.toReal_ofReal (integral_nonneg fun x =>
              klFun_nonneg ENNReal.toReal_nonneg)).symm
        _ ≤ C.toReal := ENNReal.toReal_mono hC (h1.trans_le (hΨ_budget n))
    have h1 : ∫⁻ x, ENNReal.ofReal (klFun (max (φ x) 0)) ∂g
        = ∫⁻ x, ENNReal.ofReal (klFun (φ x)) ∂g := by
      refine lintegral_congr_ae ?_
      filter_upwards [hpos] with x hx
      rw [max_eq_left hx]
    rw [h1]
    have h2 : ∫⁻ x, ENNReal.ofReal (klFun (φ x)) ∂g
        = ENNReal.ofReal (∫ x, klFun (φ x) ∂g) :=
      (ofReal_integral_eq_lintegral_ofReal hklφ (by
        filter_upwards [hpos] with x hx
        exact klFun_nonneg hx)).symm
    rw [h2]
    calc ENNReal.ofReal (∫ x, klFun (φ x) ∂g) ≤ ENNReal.ofReal C.toReal :=
          ENNReal.ofReal_le_ofReal (hJint.trans hbud)
      _ ≤ C := ENNReal.ofReal_toReal_le

end FromLintegral

omit hψ hb in
/-- **The full-depth divergence is bounded by the finite-depth budgets** (no absolute
continuity assumed). -/
theorem klDiv_le_of_forall_lintegral_le {Ψ : ℕ → α → ℝ≥0∞}
    (hC : C ≠ ⊤) (hgen : ⨆ n, (ℱ n : MeasurableSpace α) = mα)
    (hΨ_meas : ∀ n, Measurable (Ψ n))
    (hΨ_dens : ∀ n (B : Set α), MeasurableSet[↑(ℱ n)] B →
      ∫⁻ x in B, Ψ n x ∂g = f B)
    (hΨ_budget : ∀ n, ∫⁻ x, ENNReal.ofReal (klFun ((Ψ n x).toReal)) ∂g ≤ C) :
    klDiv f g ≤ C :=
  klDiv_le_of_density_budget
    (hψ := isDepthDensity_condExp (f := f) (ℱ := ℱ) hΨ_meas hΨ_dens)
    (hb := hasDepthBudget_condExp (C := C) hC (f := f) (ℱ := ℱ) hΨ_meas hΨ_dens hΨ_budget)
    hC hgen


/-! ### A non-vacuous instance on two points

The hypotheses of `klDiv_le_of_forall_lintegral_le` are met on `Bool` with the constant filtration
`⊤` by the point mass at `true`, the uniform law, and the density `Ψ n = 2 · 1_{true}`.  The
budget is `log 2 ≠ 0`, so the instance is not trivial: the conclusion is a positive bound on the
divergence between two distinct probability measures. -/

/-- The uniform law on `Bool`. -/
noncomputable def coinLaw : Measure Bool :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

theorem half_mul_two : ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (2 : ℝ≥0∞) = 1 := by
  rw [← ENNReal.coe_two, ← ENNReal.coe_mul]
  norm_num

instance : IsProbabilityMeasure coinLaw := by
  constructor
  simp only [coinLaw, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
    Set.indicator_of_mem (Set.mem_univ true), Set.indicator_of_mem (Set.mem_univ false),
    Pi.one_apply]
  rw [show ((1 : ℝ≥0∞) + 1) = 2 by norm_num]
  exact half_mul_two

/-- The density `2 · 1_{true}`: the density of the point mass at `true` with respect to the
uniform law. -/
def trueDensity (_n : ℕ) (b : Bool) : ℝ≥0∞ := if b then 2 else 0

theorem measurable_trueDensity : ∀ n : ℕ, Measurable (trueDensity n) := fun _ => by
  unfold trueDensity
  exact Measurable.ite (measurableSet_singleton (true : Bool)) measurable_const measurable_const

/-- Integrals against the uniform law on `Bool`. -/
theorem lintegral_coinLaw (F : Bool → ℝ≥0∞) :
    ∫⁻ b, F b ∂coinLaw = ((1 / 2 : ℝ≥0) : ℝ≥0∞) * F true
      + ((1 / 2 : ℝ≥0) : ℝ≥0∞) * F false := by
  rw [coinLaw, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac]
  rw [show ((1 / 2 : ℝ≥0) : ℝ≥0∞) • (F true + F false)
      = ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (F true + F false) from rfl, mul_add]

/-- The density property for the point mass at `true`. -/
theorem coinLaw_density (n : ℕ) (B : Set Bool) :
    ∫⁻ b in B, trueDensity n b ∂coinLaw = Measure.dirac true B := by
  have ht2 : trueDensity n true = 2 := by simp [trueDensity]
  have hf0 : trueDensity n false = 0 := by simp [trueDensity]
  rw [← lintegral_indicator (MeasurableSet.of_discrete (s := B)), lintegral_coinLaw,
    Measure.dirac_apply]
  by_cases ht : true ∈ B <;> by_cases hf : false ∈ B
  · rw [Set.indicator_of_mem ht (f := trueDensity n), Set.indicator_of_mem hf (f := trueDensity n),
      ht2, hf0, mul_zero, add_zero,
      Set.indicator_of_mem ht (f := (1 : Bool → ℝ≥0∞)), Pi.one_apply, half_mul_two]
  · rw [Set.indicator_of_mem ht (f := trueDensity n),
      Set.indicator_of_notMem hf (f := trueDensity n), ht2, mul_zero, add_zero,
      Set.indicator_of_mem ht (f := (1 : Bool → ℝ≥0∞)), Pi.one_apply, half_mul_two]
  · rw [Set.indicator_of_notMem ht (f := trueDensity n),
      Set.indicator_of_mem hf (f := trueDensity n), hf0, mul_zero, zero_add,
      Set.indicator_of_notMem ht (f := (1 : Bool → ℝ≥0∞))]
  · rw [Set.indicator_of_notMem ht (f := trueDensity n),
      Set.indicator_of_notMem hf (f := trueDensity n), mul_zero, add_zero,
      Set.indicator_of_notMem ht (f := (1 : Bool → ℝ≥0∞))]

/-- The budget of the two-point instance: `∫ klFun(2 · 1_{true}) dg = log 2`. -/
theorem coinLaw_budget (n : ℕ) :
    ∫⁻ b, ENNReal.ofReal (klFun ((trueDensity n b).toReal)) ∂coinLaw
      = ENNReal.ofReal (Real.log 2) := by
  rw [lintegral_coinLaw]
  have htrue : trueDensity n true = 2 := by simp [trueDensity]
  have hfalse : trueDensity n false = 0 := by simp [trueDensity]
  rw [htrue, hfalse, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
    show (0 : ℝ≥0∞).toReal = 0 by norm_num]
  have hval : klFun 2 + klFun 0 = 2 * Real.log 2 := by
    simp only [klFun]
    rw [Real.log_zero]
    ring
  rw [← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by have := klFun_nonneg (by norm_num : (0:ℝ) ≤ 2); positivity)
      (by have := klFun_nonneg (by norm_num : (0:ℝ) ≤ 0); positivity)]
  congr 1
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hhalf]
  linarith [hval]

/-- The constant filtration by the full σ-algebra on `Bool`. -/
def topFiltration : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
  ⟨fun _ => ⊤, fun _ _ _ => le_rfl, fun _ => le_rfl⟩

/-- **Non-vacuity: the full-depth bound from finite-depth densities holds with a strictly positive
budget** on the two-point space, for the point mass and the uniform law. -/
theorem witness_two_point :
    klDiv (Measure.dirac true) coinLaw ≤ ENNReal.ofReal (Real.log 2) := by
  have hgen : ⨆ n, (↑(topFiltration n) : MeasurableSpace Bool)
      = (⊤ : MeasurableSpace Bool) := by
    simp [topFiltration]
  exact klDiv_le_of_forall_lintegral_le
    (f := Measure.dirac true) (g := coinLaw) (ℱ := topFiltration)
    (Ψ := trueDensity) (C := ENNReal.ofReal (Real.log 2)) ENNReal.ofReal_ne_top hgen
    measurable_trueDensity (fun n B _ => coinLaw_density n B)
    (fun n => (coinLaw_budget n).le)


/-! ### The cylinder filtration of a countable product

This discharges the generating hypothesis `hgen` for the space of infinite sequences: the
depth-`n` cylinder σ-algebras generate the product σ-algebra. -/

section Cylinder

variable {A : Type*} [MeasurableSpace A]

/-- The depth-`n` cylinder σ-algebra on `ℕ → A`. -/
abbrev cyl (n : ℕ) : MeasurableSpace (ℕ → A) :=
  MeasurableSpace.comap (fun ω : ℕ → A => fun i : Fin n => ω i) inferInstance

theorem cyl_le (n : ℕ) : cyl n ≤ (inferInstance : MeasurableSpace (ℕ → A)) := by
  refine measurable_iff_comap_le.mp ?_
  exact measurable_pi_iff.mpr fun i => measurable_pi_apply (X := fun _ : ℕ => A) i

theorem cyl_mono : Monotone (cyl (A := A)) := by
  intro m n hmn
  have hcomp : (fun ω : ℕ → A => fun i : Fin m => ω i)
      = (fun x : Fin n → A => fun i : Fin m => x ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)
        ∘ (fun ω : ℕ → A => fun i : Fin n => ω i) := rfl
  rw [cyl, cyl, hcomp, ← MeasurableSpace.comap_comp]
  refine MeasurableSpace.comap_mono ?_
  refine measurable_iff_comap_le.mp ?_
  exact measurable_pi_iff.mpr fun i =>
    measurable_pi_apply (X := fun _ : Fin n => A) ⟨i.1, lt_of_lt_of_le i.2 hmn⟩

theorem comap_eval_le_cyl (i : ℕ) :
    MeasurableSpace.comap (fun ω : ℕ → A => ω i) inferInstance ≤ cyl (A := A) (i + 1) := by
  have hcomp : (fun ω : ℕ → A => ω i)
      = (fun x : Fin (i + 1) → A => x ⟨i, Nat.lt_succ_self i⟩)
        ∘ (fun ω : ℕ → A => fun j : Fin (i + 1) => ω j) := rfl
  rw [cyl, hcomp, ← MeasurableSpace.comap_comp]
  refine MeasurableSpace.comap_mono ?_
  refine measurable_iff_comap_le.mp ?_
  exact measurable_pi_apply (X := fun _ : Fin (i + 1) => A) ⟨i, Nat.lt_succ_self i⟩

theorem iSup_cyl : ⨆ n, cyl (A := A) n = (inferInstance : MeasurableSpace (ℕ → A)) := by
  refine le_antisymm (iSup_le cyl_le) ?_
  have hprod : (inferInstance : MeasurableSpace (ℕ → A))
      = ⨆ i, MeasurableSpace.comap (fun ω : ℕ → A => ω i) inferInstance := rfl
  rw [hprod]
  exact iSup_le fun i => le_trans (comap_eval_le_cyl i) (le_iSup (cyl (A := A)) (i + 1))

end Cylinder


section Marginal

variable {A : Type*} [MeasurableSpace A]

/-- The cylinder filtration of `ℕ → A`. -/
def cylFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → A)) :=
  ⟨cyl, cyl_mono, cyl_le⟩

/-- **The packed-laws form of the full-depth bound.**  The finite-depth data are the
`n`-dimensional marginals: `f.map (proj n) = (g.map (proj n)).withDensity (ψ n)`, with a uniform
bound on the `n`-dimensional divergences `∫ klFun(ψ n) d(g.map (proj n))`.  The conclusion is the
full-depth bound `D(f‖g) ≤ C`. -/
theorem klDiv_le_of_marginal_density
    (f g : Measure (ℕ → A)) [IsFiniteMeasure f] [IsFiniteMeasure g]
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (ψ : (n : ℕ) → (Fin n → A) → ℝ≥0∞)
    (hψ : ∀ n, Measurable (ψ n))
    (hmarg : ∀ n, f.map (fun ω : ℕ → A => fun i : Fin n => ω i)
      = (g.map (fun ω : ℕ → A => fun i : Fin n => ω i)).withDensity (ψ n))
    (hbudget : ∀ n, ∫⁻ y, ENNReal.ofReal (klFun ((ψ n y).toReal))
      ∂(g.map (fun ω : ℕ → A => fun i : Fin n => ω i)) ≤ C) :
    klDiv f g ≤ C := by
  set Ψ : ℕ → (ℕ → A) → ℝ≥0∞ := fun n ω => ψ n (fun i : Fin n => ω i) with hΨ
  have hproj : ∀ n, Measurable (fun ω : ℕ → A => fun i : Fin n => ω i) :=
    fun n => measurable_pi_iff.mpr fun i => measurable_pi_apply (X := fun _ : ℕ => A) i
  have hΨmeas : ∀ n, Measurable (Ψ n) := fun n => (hψ n).comp (hproj n)
  refine klDiv_le_of_forall_lintegral_le (f := f) (g := g) (ℱ := cylFiltration)
    (Ψ := Ψ) (C := C) hC ?_ hΨmeas ?_ ?_
  · exact iSup_cyl
  · intro n B hB
    obtain ⟨B', hB'meas, hB'eq⟩ := MeasurableSpace.measurableSet_comap.mp hB
    subst hB'eq
    have hpre : MeasurableSet ((fun ω : ℕ → A => fun i : Fin n => ω i) ⁻¹' B') :=
      (cyl_le n) _ hB
    have hind : ∀ ω : ℕ → A,
        ((fun ω : ℕ → A => fun i : Fin n => ω i) ⁻¹' B').indicator (Ψ n) ω
        = (B'.indicator (ψ n)) (fun i : Fin n => ω i) := by
      intro ω
      by_cases hω : (fun i : Fin n => ω i) ∈ B'
      · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hω),
          Set.indicator_of_mem hω]
      · rw [Set.indicator_of_notMem (by simpa using hω), Set.indicator_of_notMem hω]
    calc ∫⁻ x in ((fun ω : ℕ → A => fun i : Fin n => ω i) ⁻¹' B'), Ψ n x ∂g
        = ∫⁻ x, ((fun ω : ℕ → A => fun i : Fin n => ω i) ⁻¹' B').indicator (Ψ n) x
            ∂g :=
          (lintegral_indicator hpre (Ψ n)).symm
      _ = ∫⁻ x, (B'.indicator (ψ n)) (fun i : Fin n => x i) ∂g :=
          lintegral_congr hind
      _ = ∫⁻ y, (B'.indicator (ψ n)) y
            ∂(g.map (fun ω : ℕ → A => fun i : Fin n => ω i)) :=
          (lintegral_map ((hψ n).indicator hB'meas) (hproj n)).symm
      _ = ∫⁻ y in B', ψ n y ∂(g.map (fun ω : ℕ → A => fun i : Fin n => ω i)) :=
          lintegral_indicator hB'meas (ψ n)
      _ = ((g.map (fun ω : ℕ → A => fun i : Fin n => ω i)).withDensity (ψ n)) B' :=
          (withDensity_apply _ hB'meas).symm
      _ = (f.map (fun ω : ℕ → A => fun i : Fin n => ω i)) B' := by rw [hmarg n]
      _ = f ((fun ω : ℕ → A => fun i : Fin n => ω i) ⁻¹' B') :=
          Measure.map_apply (hproj n) hB'meas
  · intro n
    have hcomp : Measurable (fun y : Fin n → A => ENNReal.ofReal (klFun ((ψ n y).toReal))) :=
      ((InformationTheory.continuous_klFun.measurable.comp (hψ n).ennreal_toReal)).ennreal_ofReal
    calc ∫⁻ x, ENNReal.ofReal (klFun ((Ψ n x).toReal)) ∂g
        = ∫⁻ y, ENNReal.ofReal (klFun ((ψ n y).toReal))
            ∂(g.map (fun ω : ℕ → A => fun i : Fin n => ω i)) :=
          (lintegral_map hcomp (hproj n)).symm
      _ ≤ C := hbudget n

/-- **The finite-depth-divergence form of the full-depth bound.**  For finite measures on
`ℕ → A`: if every depth-`n` marginal of `f` is absolutely continuous with respect to the
corresponding marginal of `g`, and the depth-`n` divergences are uniformly bounded by `C`, then the
full-depth divergence is at most `C`.  This is the exact form in which a finite-depth chain rule
(of the padded transcript) supplies its output. -/
theorem klDiv_le_of_marginal_budget
    (f g : Measure (ℕ → A)) [IsFiniteMeasure f] [IsFiniteMeasure g]
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hac : ∀ n, f.map (fun ω : ℕ → A => fun i : Fin n => ω i)
      ≪ g.map (fun ω : ℕ → A => fun i : Fin n => ω i))
    (hbudget : ∀ n, klDiv (f.map (fun ω : ℕ → A => fun i : Fin n => ω i))
      (g.map (fun ω : ℕ → A => fun i : Fin n => ω i)) ≤ C) :
    klDiv f g ≤ C := by
  refine klDiv_le_of_marginal_density f g hC
    (fun n => (f.map (fun ω : ℕ → A => fun i : Fin n => ω i)).rnDeriv
      (g.map (fun ω : ℕ → A => fun i : Fin n => ω i))) ?_ ?_ ?_
  · intro n
    exact Measure.measurable_rnDeriv _ _
  · intro n
    refine (Measure.withDensity_rnDeriv_eq _ _ (hac n)).symm
  · intro n
    rw [← klDiv_eq_lintegral_klFun_of_ac (hac n)]
    exact hbudget n

end Marginal

end KLDepth
end LRP


/-! ### Axiom audit -/

set_option linter.hashCommand false

#print axioms LRP.KLDepth.martingale_psi
#print axioms LRP.KLDepth.integral_klFun_le
#print axioms LRP.KLDepth.lintegral_psi_ge_le
#print axioms LRP.KLDepth.self_le_two_mul_klFun_div_log
#print axioms LRP.KLDepth.uniformIntegrable_psi
#print axioms LRP.KLDepth.measure_eq_withDensity
#print axioms LRP.KLDepth.klDiv_le_of_density_budget
#print axioms LRP.KLDepth.isDepthDensity_condExp
#print axioms LRP.KLDepth.hasDepthBudget_condExp
#print axioms LRP.KLDepth.klDiv_le_of_forall_lintegral_le
#print axioms LRP.KLDepth.witness_two_point
#print axioms LRP.KLDepth.iSup_cyl
#print axioms LRP.KLDepth.klDiv_le_of_marginal_density
#print axioms LRP.KLDepth.klDiv_le_of_marginal_budget
