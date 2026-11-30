/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

# The depth-infinite relative entropy of the adaptive answer stream

Source: T. Hutchcroft, arXiv:2106.06400v3, Section 3, displays (3.6)-(3.7): from the
finite-depth bounds `D(X^k || Y^k) <= (|b1-b2|^2 / (2 min{b1,b2})) * E_{b1}[sum_{i<=k^tau} J_i]`
the source passes to `k -> infinity` using lower semicontinuity of the relative entropy in the
weak topology.  This file performs that passage in the honest `{0,1,empty}`-valued transcript
space `N -> Option Bool` *without* a weak-topology argument, by identifying the depth-`n`
marginal divergence of the adaptive stream law with the existing real chain `klStream`, and then
applying the marginal-budget theorem `KLDepth.klDiv_le_of_marginal_budget`.

Nothing here assumes that the decision tree halts; the absorbing `none` branch is part of the
three-letter alphabet.  No weak convergence of arbitrary measures is asserted.
-/
module

public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.StreamKL
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.NonnegKL
public import PercLib.CriticalLRP.Analysis.DecisionTree.StreamLaw
public import PercLib.CriticalLRP.Analysis.RelativeEntropy.Density
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.HaltTranscript


/-! # Depth-infinite KL for adaptive answer streams -/

/-! # Depth-infinite KL for adaptive answer streams -/
/-! # The depth-infinite KL bound of the adaptive answer stream -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open MeasureTheory Set
open scoped ENNReal NNReal

@[expose] public section

namespace LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit

open LRP.Tree LRP.Window

/-! ## Measures on a finite space are determined by their atoms -/

/-- On a finite measurable space with measurable singletons, two measures that agree on every
singleton are equal. -/
theorem measure_ext_singleton {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {μ ν : Measure ι} (h : ∀ i, μ {i} = ν {i}) : μ = ν := by
  refine Measure.ext fun s _ => ?_
  have hfin : s.Finite := Set.toFinite s
  have hpart : s = ⋃ i ∈ hfin.toFinset, ({i} : Set ι) := by
    ext x
    simp
  have hdisj : ∀ a ∈ hfin.toFinset, ∀ b ∈ hfin.toFinset, a ≠ b →
      Disjoint ({a} : Set ι) ({b} : Set ι) := by
    intro a _ b _ hab
    simp [hab]
  have hmeas : ∀ a ∈ hfin.toFinset, MeasurableSet ({a} : Set ι) :=
    fun a _ => measurableSet_singleton a
  rw [hpart, measure_biUnion_finset hdisj hmeas, measure_biUnion_finset hdisj hmeas]
  exact Finset.sum_congr rfl fun i _ => h i

/-! ## The answer-prefix cylinder of the stream law has mass `mass` -/

section Cylinder

variable {V : Type*} [Countable V]

/-- **The depth-`n` marginal of the infinite stream law, on the cylinder of a pattern.**  This is
the finite-prefix law `mass` of `StreamKL` read on the infinite transcript space. -/
theorem streamLaw_pfx {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e} {β : ℝ≥0}
    (T : DecisionTree (Sym2 V)) (n : ℕ) (y : Fin n → Option Bool) :
    LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
        (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β) T
        {t : ℕ → Option Bool | LRP.Reveal.pathPrefix n t = y}
      = LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β y := by
  have hmeas : MeasurableSet {t : ℕ → Option Bool | LRP.Reveal.pathPrefix n t = y} := by
    have hset : {t : ℕ → Option Bool | LRP.Reveal.pathPrefix n t = y}
        = ⋂ i : Fin n, {t : ℕ → Option Bool | t i.val = y i} := by
      ext t
      simp [LRP.Reveal.pathPrefix, funext_iff]
    rw [hset]
    exact MeasurableSet.iInter fun i =>
      MeasurableSet.preimage (measurableSet_singleton (y i)) (measurable_pi_apply i.val)
  rw [LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw,
    Measure.map_apply (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.measurable_streamMap T) hmeas]
  have hpre : (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamMap T) ⁻¹'
      {t : ℕ → Option Bool | LRP.Reveal.pathPrefix n t = y}
      = LRP.ClusterReplay.AdaptiveSequence.StreamKL.fibre T n y := by
    ext ω
    simp [LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamMap, LRP.Reveal.pathPrefix,
      LRP.ClusterReplay.AdaptiveSequence.StreamKL.fibre, funext_iff]
  rw [hpre]
  rfl

/-! ## The depth-`n` marginal law as a finite atomic law -/

section Marginal

variable {V : Type*} [Countable V]

/-- The fibre mass is finite: it is a probability mass. -/
theorem mass_ne_top {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e} {β : ℝ≥0}
    (T : DecisionTree (Sym2 V)) (n : ℕ) (y : Fin n → Option Bool) :
    LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β y ≠ ⊤ :=
  measure_ne_top _ _

/-- **The depth-`n` marginal of the infinite stream law is the atomic law of the prefix masses.**
This is the sense in which the finite-prefix laws `mass` are the marginals of a genuine law on
`N -> Option Bool`: the two sides agree on every coordinate pattern. -/
theorem map_pfx_eq_diracSum {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e} {β : ℝ≥0}
    (T : DecisionTree (Sym2 V)) (n : ℕ) :
    (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
        (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β) T).map (LRP.Reveal.pathPrefix n)
      = LRP.KLFin.diracSum
          (fun y : Fin n → Option Bool =>
            (LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β y).toNNReal) := by
  refine measure_ext_singleton fun y => ?_
  rw [Measure.map_apply (LRP.Reveal.measurable_pathPrefix n) (measurableSet_singleton y),
    LRP.KLFin.diracSum_singleton]
  have hset : LRP.Reveal.pathPrefix n ⁻¹' ({y} : Set (Fin n → Option Bool))
      = {t : ℕ → Option Bool | LRP.Reveal.pathPrefix n t = y} := rfl
  rw [hset, streamLaw_pfx, ENNReal.coe_toNNReal (mass_ne_top T n y)]

/-- The prefix masses of a fixed depth sum to one. -/
theorem sum_mass {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e} {β : ℝ≥0}
    (T : DecisionTree (Sym2 V)) (n : ℕ) :
    ∑ y : Fin n → Option Bool,
      LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β y = 1 := by
  have h := LRP.ClusterReplay.AdaptiveSequence.StreamLaw.sum_streamLaw_coordPattern
    (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β) T n
  rw [← h]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hset : {f : ℕ → Option Bool | ∀ i : Fin n, f i.val = y i}
      = {t : ℕ → Option Bool | LRP.Reveal.pathPrefix n t = y} := by
    ext t
    simp [LRP.Reveal.pathPrefix, funext_iff]
  rw [hset, streamLaw_pfx]

/-- The finite sum of the prefix masses is `1` in `NNReal`; this is the normalisation input of the
atomic divergence formula. -/
theorem sum_toNNReal_mass {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e} {β : ℝ≥0}
    (T : DecisionTree (Sym2 V)) (n : ℕ) :
    ∑ y : Fin n → Option Bool,
      (LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β y).toNNReal = 1 := by
  have hne : ∀ y ∈ (Finset.univ : Finset (Fin n → Option Bool)),
      LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β y ≠ ⊤ :=
    fun y _ => mass_ne_top T n y
  have h := ENNReal.toNNReal_sum hne
  rw [sum_mass T n, ENNReal.toNNReal_one] at h
  exact h.symm

/-- The `NNReal` prefix mass and the real prefix mass `pMass` agree. -/
theorem coe_toNNReal_mass {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e} {β : ℝ≥0}
    (T : DecisionTree (Sym2 V)) (n : ℕ) (y : Fin n → Option Bool) :
    ((LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β y).toNNReal : ℝ)
      = LRP.ClusterReplay.AdaptiveSequence.StreamKL.pMass T J hJ β n y := by
  rw [LRP.ClusterReplay.AdaptiveSequence.StreamKL.pMass]
  conv_rhs => rw [← ENNReal.coe_toNNReal (mass_ne_top T n y)]
  exact ENNReal.coe_toReal _

/-! ## The atomic ratio density and the telescoping identity -/

section Atomic

/-- The pointwise telescoping identity for the atomic ratio density, valid also at zero reference
weight (where the support inclusion forces the numerator to vanish). -/
theorem mul_klFun_ratio {ι : Type*} (a b : ι → NNReal) (hsupp : ∀ i, b i = 0 → a i = 0)
    (i : ι) :
    (b i : ℝ) * InformationTheory.klFun (((a i : ℝ≥0∞) / (b i : ℝ≥0∞)).toReal)
      = (a i : ℝ) * Real.log ((a i : ℝ) / (b i : ℝ)) + (b i : ℝ) - (a i : ℝ) := by
  by_cases hb : b i = 0
  · have ha : a i = 0 := hsupp i hb
    rw [hb, ha]
    simp
  · have hbpos : (0 : ℝ) < (b i : ℝ) := by
      rcases lt_or_eq_of_le (zero_le : (0 : NNReal) ≤ b i) with h | h
      · exact_mod_cast h
      · exact absurd h.symm hb
    have hdiv : (((a i : ℝ≥0∞) / (b i : ℝ≥0∞))).toReal = (a i : ℝ) / (b i : ℝ) := by
      rw [ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.coe_toReal]
    rw [hdiv]
    exact LRP.KLFin.mul_klFun_eq _ _ hbpos

/-- **The telescoping identity.**  For two probability masses on a finite type with the support
inclusion, the `klFun` form of the divergence of the ratio density is the `log` form of the source's
display (3.5)-(3.7). -/
theorem sum_mul_klFun_ratio {ι : Type*} [Fintype ι] (a b : ι → NNReal)
    (hsupp : ∀ i, b i = 0 → a i = 0) (ha : ∑ i, a i = 1) (hb : ∑ i, b i = 1) :
    ∑ i, (b i : ℝ) * InformationTheory.klFun (((a i : ℝ≥0∞) / (b i : ℝ≥0∞)).toReal)
      = ∑ i, (a i : ℝ) * Real.log ((a i : ℝ) / (b i : ℝ)) := by
  rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => mul_klFun_ratio a b hsupp i]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have haR : ∑ i, (a i : ℝ) = 1 := by
    rw [← NNReal.coe_sum, ha, NNReal.coe_one]
  have hbR : ∑ i, (b i : ℝ) = 1 := by
    rw [← NNReal.coe_sum, hb, NNReal.coe_one]
  rw [haR, hbR]
  ring

end Atomic

/-! ## The prefix-mass ratio density of the adaptive answer stream -/

section StreamDensity

variable {V : Type*} [Countable V]

/-- The support of the depth-`n` prefix mass does not depend on the intensity. -/
theorem mass_supp {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e} (T : DecisionTree (Sym2 V))
    (hF : LRP.ClusterReplay.AdaptiveSequence.StreamKL.FreshAlong T) {β₁ β₂ : ℝ≥0}
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ₂ : 0 < (β₂ : ℝ)) {n : ℕ} (y : Fin n → Option Bool) :
    LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₂ y = 0 →
      LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₁ y = 0 := by
  intro h
  have h2 : LRP.ClusterReplay.AdaptiveSequence.StreamKL.pMass T J hJ β₂ n y = 0 := by
    rw [LRP.ClusterReplay.AdaptiveSequence.StreamKL.pMass,
      ENNReal.toReal_eq_zero_iff]
    exact Or.inl h
  have h1 : LRP.ClusterReplay.AdaptiveSequence.StreamKL.pMass T J hJ β₁ n y = 0 :=
    (LRP.ClusterReplay.AdaptiveSequence.StreamKL.pMass_eq_zero_iff_of_nonneg T hF J hJ hβ₁ hβ₂
      y).2 h2
  rw [LRP.ClusterReplay.AdaptiveSequence.StreamKL.pMass,
    ENNReal.toReal_eq_zero_iff] at h1
  rcases h1 with h1 | h1
  · exact h1
  · exact absurd h1 (mass_ne_top T n y)

/-- The `NNReal` prefix mass vanishes exactly when the prefix mass vanishes. -/
theorem toNNReal_eq_zero {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e} {β : ℝ≥0}
    (T : DecisionTree (Sym2 V)) {n : ℕ} (y : Fin n → Option Bool) :
    (LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β y).toNNReal = 0 ↔
      LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β y = 0 := by
  rw [ENNReal.toNNReal_eq_zero_iff, or_iff_left]
  exact mass_ne_top T n y


section Ratio

variable {V : Type*} [Countable V]

/-- The support inclusion in `NNReal` form. -/
theorem toNNReal_supp {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e} (T : DecisionTree (Sym2 V))
    (hF : LRP.ClusterReplay.AdaptiveSequence.StreamKL.FreshAlong T)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ₂ : 0 < (β₂ : ℝ)) (n : ℕ) :
    ∀ y : Fin n → Option Bool,
      (LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₂ y).toNNReal = 0 →
        (LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₁ y).toNNReal = 0 :=
  fun y h => (toNNReal_eq_zero T y).2
    (mass_supp T hF hβ₁ hβ₂ y ((toNNReal_eq_zero T y).1 h))

/-- **The depth-`n` divergence is the source's finite expression.**  The `klFun` integral of the
ratio density of the two depth-`n` prefix masses, against the `β₂`-marginal, is exactly the real
chain value `klStream`.  This is the identification of the `InformationTheory.klDiv` object with
the finite conditional chain of `StreamKL`. -/
theorem lintegral_klFun_mass_ratio {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e}
    (T : DecisionTree (Sym2 V))
    (hF : LRP.ClusterReplay.AdaptiveSequence.StreamKL.FreshAlong T)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ₂ : 0 < (β₂ : ℝ)) (n : ℕ) :
    ∫⁻ y : Fin n → Option Bool,
        ENNReal.ofReal (InformationTheory.klFun
          ((((LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₁ y).toNNReal : ℝ≥0∞) /
            ((LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₂ y).toNNReal : ℝ≥0∞))).toReal)
      ∂((LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T).map (LRP.Reveal.pathPrefix n))
      = ENNReal.ofReal (LRP.ClusterReplay.AdaptiveSequence.StreamKL.klStream T J hJ β₁ β₂ n) := by
  rw [map_pfx_eq_diracSum (β := β₂) T n, LRP.KLFin.lintegral_diracSum, tsum_fintype]
  have hsuppNN := toNNReal_supp (J := J) (hJ := hJ) T hF hβ₁ hβ₂ n
  have hnonneg : ∀ y ∈ (Finset.univ : Finset (Fin n → Option Bool)),
      0 ≤ ((LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₂ y).toNNReal : ℝ) *
        InformationTheory.klFun
          ((((LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₁ y).toNNReal : ℝ≥0∞) /
            ((LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₂ y).toNNReal : ℝ≥0∞))).toReal :=
    fun y _ => mul_nonneg (by positivity)
      (InformationTheory.klFun_nonneg ENNReal.toReal_nonneg)
  have hterm : ∀ y : Fin n → Option Bool,
      ((LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₂ y).toNNReal : ℝ≥0∞) *
        ENNReal.ofReal (InformationTheory.klFun
          ((((LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₁ y).toNNReal : ℝ≥0∞) /
            ((LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₂ y).toNNReal : ℝ≥0∞))).toReal)
      = ENNReal.ofReal (((LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₂ y).toNNReal : ℝ) *
        InformationTheory.klFun
          ((((LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₁ y).toNNReal : ℝ≥0∞) /
            ((LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₂ y).toNNReal : ℝ≥0∞))).toReal) := by
    intro y
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
  rw [Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) => hterm y]
  rw [← ENNReal.ofReal_sum_of_nonneg hnonneg]
  congr 1
  rw [sum_mul_klFun_ratio
    (fun y => (LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₁ y).toNNReal)
    (fun y => (LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₂ y).toNNReal)
    hsuppNN (sum_toNNReal_mass T n) (sum_toNNReal_mass T n)]
  rw [LRP.ClusterReplay.AdaptiveSequence.StreamKL.klStream]
  exact Finset.sum_congr rfl fun y _ => by
    rw [coe_toNNReal_mass, coe_toNNReal_mass]

/-- **The depth-`n` marginal pair has the ratio density.** -/
theorem map_pfx_eq_withDensity {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e}
    (T : DecisionTree (Sym2 V))
    (hF : LRP.ClusterReplay.AdaptiveSequence.StreamKL.FreshAlong T)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ₂ : 0 < (β₂ : ℝ)) (n : ℕ) :
    (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
        (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T).map (LRP.Reveal.pathPrefix n)
      = ((LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T).map (LRP.Reveal.pathPrefix n)).withDensity
        (fun y : Fin n → Option Bool =>
          ((LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₁ y).toNNReal : ℝ≥0∞) /
            ((LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₂ y).toNNReal : ℝ≥0∞)) := by
  rw [map_pfx_eq_diracSum (β := β₁) T n, map_pfx_eq_diracSum (β := β₂) T n]
  have hsuppNN := toNNReal_supp (J := J) (hJ := hJ) T hF hβ₁ hβ₂ n
  refine Measure.ext fun s hs => ?_
  rw [withDensity_apply _ hs, LRP.KLFin.diracSum_apply _ hs,
    ← lintegral_indicator hs, LRP.KLFin.lintegral_diracSum]
  refine tsum_congr fun y => ?_
  by_cases hys : y ∈ s
  · rw [Set.indicator_of_mem hys, ite_eq_left hys, mul_one]
    by_cases hb : (LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₂ y).toNNReal = 0
    · have ha : (LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₁ y).toNNReal = 0 :=
        hsuppNN y hb
      rw [hb, ha]
      simp
    · have hbne : ((LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₂ y).toNNReal :
          ℝ≥0∞) ≠ 0 := by
        rw [Ne, ENNReal.coe_eq_zero]
        exact hb
      exact (ENNReal.mul_div_cancel hbne ENNReal.coe_ne_top).symm
  · rw [Set.indicator_of_notMem hys, ite_eq_right hys]
    simp

end Ratio

end StreamDensity

end Marginal

end Cylinder


section Main

variable {V : Type*} [Countable V]

/-- **The depth-infinite relative entropy bound of the adaptive answer stream.**

For any decision tree `T` (halting or not) and any uniform bound `B` on the real finite-depth chain
values `klStream` of `StreamKL`, the relative entropy of the honest `{0,1,empty}`-valued answer
transcript at `β₁` from the one at `β₂` is at most `B`.  This is the source's passage (3.6) to
(3.7), performed with the exact finite-dimensional marginals and the atomic ratio density, so that
no weak-topology lower-semicontinuity argument and no limit interchange is needed. -/
theorem klDiv_streamLaw_le_of_bound {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e}
    (T : DecisionTree (Sym2 V))
    (hF : LRP.ClusterReplay.AdaptiveSequence.StreamKL.FreshAlong T)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ₂ : 0 < (β₂ : ℝ)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hB : ∀ n : ℕ,
      ENNReal.ofReal (LRP.ClusterReplay.AdaptiveSequence.StreamKL.klStream T J hJ β₁ β₂ n) ≤ C) :
    InformationTheory.klDiv
        (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T)
        (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) ≤ C := by
  have h1 : IsFiniteMeasure
      (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
        (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T) :=
    ⟨by rw [LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw_univ]; exact ENNReal.one_lt_top⟩
  have h2 : IsFiniteMeasure
      (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
        (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) :=
    ⟨by rw [LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw_univ]; exact ENNReal.one_lt_top⟩
  refine LRP.KLDepth.klDiv_le_of_marginal_density (A := Option Bool)
    (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
      (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T)
    (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
      (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T)
    (C := C) hC
    (fun (n : ℕ) (y : Fin n → Option Bool) =>
      ((LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₁ y).toNNReal : ℝ≥0∞) /
        ((LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass T J hJ β₂ y).toNNReal : ℝ≥0∞))
    (fun n => ?_)
    (fun n => map_pfx_eq_withDensity T hF hβ₁ hβ₂ n)
    (fun n => ?_)
  · exact fun s (_ : MeasurableSet s) => Set.Finite.measurableSet
      ((Set.toFinite (Set.univ : Set (Fin n → Option Bool))).subset (Set.subset_univ _))
  · rw [show (Measure.map (fun ω (i : Fin n) => ω ↑i)
        (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T))
        = (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
            (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T).map (LRP.Reveal.pathPrefix n)
        from rfl]
    rw [lintegral_klFun_mass_ratio T hF hβ₁ hβ₂ n]
    exact hB n



/-- The real-budget form of `klDiv_streamLaw_le_of_bound`. -/
theorem klDiv_streamLaw_le {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e}
    (T : DecisionTree (Sym2 V))
    (hF : LRP.ClusterReplay.AdaptiveSequence.StreamKL.FreshAlong T)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ₂ : 0 < (β₂ : ℝ)) {B : ℝ}
    (hB : ∀ n : ℕ, LRP.ClusterReplay.AdaptiveSequence.StreamKL.klStream T J hJ β₁ β₂ n ≤ B) :
    InformationTheory.klDiv
        (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T)
        (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) ≤ ENNReal.ofReal B :=
  klDiv_streamLaw_le_of_bound T hF hβ₁ hβ₂ ENNReal.ofReal_ne_top
    fun n => ENNReal.ofReal_le_ofReal (hB n)

/-- **The depth-infinite bound without any finiteness hypothesis.**

The relative entropy of the honest answer transcript at `β₁` from the one at `β₂` is at most the
supremum of the finite-depth chain values of `StreamKL`.  Nothing is assumed about halting, about
the finiteness of the revealment budget, or about weak convergence: the statement is the source's
display (3.6) -> (3.7) with the supremum taken in `ℝ≥0∞`. -/
theorem klDiv_streamLaw_le_iSup {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e}
    (T : DecisionTree (Sym2 V))
    (hF : LRP.ClusterReplay.AdaptiveSequence.StreamKL.FreshAlong T)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ₂ : 0 < (β₂ : ℝ)) :
    InformationTheory.klDiv
        (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T)
        (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T)
      ≤ ⨆ n : ℕ, ENNReal.ofReal
          (LRP.ClusterReplay.AdaptiveSequence.StreamKL.klStream T J hJ β₁ β₂ n) := by
  by_cases htop : (⨆ n : ℕ, ENNReal.ofReal
      (LRP.ClusterReplay.AdaptiveSequence.StreamKL.klStream T J hJ β₁ β₂ n)) = ⊤
  · rw [htop]
    exact le_top
  · exact klDiv_streamLaw_le_of_bound T hF hβ₁ hβ₂ htop fun n => le_iSup (fun n : ℕ =>
      ENNReal.ofReal (LRP.ClusterReplay.AdaptiveSequence.StreamKL.klStream T J hJ β₁ β₂ n)) n

/-- The equality case of the depth-infinite bound: at `β₁ = β₂` every finite-depth chain value
vanishes. -/
theorem klStream_self {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e} (T : DecisionTree (Sym2 V))
    (β : ℝ≥0) (n : ℕ) :
    LRP.ClusterReplay.AdaptiveSequence.StreamKL.klStream T J hJ β β n = 0 := by
  rw [LRP.ClusterReplay.AdaptiveSequence.StreamKL.klStream]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases h : LRP.ClusterReplay.AdaptiveSequence.StreamKL.pMass T J hJ β n y = 0
  · simp [h]
  · simp [h]

/-- **Non-vacuity of the depth-infinite bound at equal intensities.** -/
theorem klDiv_streamLaw_self {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e}
    (T : DecisionTree (Sym2 V))
    (hF : LRP.ClusterReplay.AdaptiveSequence.StreamKL.FreshAlong T)
    {β : ℝ≥0} (hβ : 0 < (β : ℝ)) :
    InformationTheory.klDiv
        (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β) T)
        (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β) T) = 0 := by
  refine le_antisymm ?_ zero_le
  have := klDiv_streamLaw_le (J := J) (hJ := hJ) T hF hβ hβ (B := 0)
    fun n => by rw [klStream_self T β n]
  simpa using this

/-- **The source's display (3.7) for the adaptive stream, from a uniform revealment-budget bound.**

If the expected queried `J`-weight `budget` of the tree is bounded at every depth by `B`, then
`D(P_{β₁}^stream || P_{β₂}^stream) <= ((β₂-β₁)^2/(2β₁)) B`.  The finite-depth input is production's
`klStream_le_budget`; the passage to infinite depth is `klDiv_streamLaw_le` above. -/
theorem klDiv_streamLaw_le_budget {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e}
    (T : DecisionTree (Sym2 V))
    (hF : LRP.ClusterReplay.AdaptiveSequence.StreamKL.FreshAlong T)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) {B : ℝ}
    (hbud : ∀ n : ℕ, LRP.ClusterReplay.AdaptiveSequence.StreamKL.budget T J hJ β₁ n ≤ B) :
    InformationTheory.klDiv
        (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T)
        (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T)
      ≤ ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) * B) := by
  have hβ₂ : 0 < (β₂ : ℝ) := lt_of_lt_of_le hβ₁ (by exact_mod_cast hβ)
  have hcoef : 0 ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) := by positivity
  refine klDiv_streamLaw_le T hF hβ₁ hβ₂ (B := _) fun n => ?_
  exact (LRP.ClusterReplay.AdaptiveSequence.StreamKL.klStream_le_budget_of_nonneg T hF J hJ hβ₁ hβ n).trans
    (mul_le_mul_of_nonneg_left (hbud n) hcoef)

end Main

section Audit2
set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.toNNReal_supp
set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.lintegral_klFun_mass_ratio
set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.map_pfx_eq_withDensity
set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.klDiv_streamLaw_le
set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.klDiv_streamLaw_le_of_bound
set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.klDiv_streamLaw_le_iSup
set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.klStream_self
set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.klDiv_streamLaw_self
set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.klDiv_streamLaw_le_budget
set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.sum_mul_klFun_ratio
set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.mul_klFun_ratio
end Audit2

section Audit
open LRP.ClusterReplay.AdaptiveSequence
set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.measure_ext_singleton
set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.streamLaw_pfx
set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.map_pfx_eq_diracSum
set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.sum_mass
set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.sum_toNNReal_mass
set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.coe_toNNReal_mass
end Audit

end LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit
