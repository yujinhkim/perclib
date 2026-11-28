/-
Ultramath swarm `smx0piwjd`, member `m1`, direction (C): vertex-window <-> finite-edge-box bridge.

Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0piwjd/m1`, based on production revision
`a7c0592cd8cdeebd55b718d72dde18afaa43fd48`; all candidate proofs are preserved unchanged.

# The restricted canonical law is the finite-box `confWeight` law

Source: T. Hutchcroft, *On the derivation of mean-field percolation critical exponents from the
triangle condition* (arXiv:2106.06400), Theorem 3.1 and its proof; T. Hutchcroft, *Critical
long-range percolation I* (arXiv:2508.18807v1), §I.1.2 (the law `P_β`, edges open with
probability `1 - e^{-β J(x,y)}` independently).

The finite-box comparison of
`PercLib.…CriticalVolumeTail.TwoIntensityWindow` (`LRP.Reveal.finiteBox_comparison`) lives at a
*finite* weighted graph `(V, E, lft, rgt, J)` with product law `LRP.confWeight J β` on `E → Bool`.
The canonical model's law is `M.law β = longRangeMeasure M.kernel M.kernel_nonneg β` on
`Config V = Sym2 V → Prop`.  This file supplies the *probabilistic half* of the missing
identification `hwin`: on a finite set of edges the canonical law restricts to exactly the
finite-box product law.

* `edgeMeasure_cylinder_prop`: the mass of a finite cylinder is the product of the per-edge
  Bernoulli weights, for an arbitrary pattern `σ : Sym2 V → Prop`;
* `edgeMeasure_cylinder_bool`: the same for a finite edge *index* set `ι` embedded injectively in
  `Sym2 V`;
* `longRangeMeasure_cylinder_eq_evProb`: **the restricted canonical law is `LRP.evProb`**, i.e.
  `P_β{(ω (emb i))_i ∈ A} = evProb (J ∘ emb) β A` for every `A : Set (ι → Bool)`.

This is an identity, not an inequality, and it is unconditional (no integrability, no halting and
no compatibility hypothesis).
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.TwoIntensityWindow
public import PercLib.CriticalLRP.CountableProduct.Compatibility

/-!
# Cylinder masses of the canonical law and the finite-box product law
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LRP
namespace Window

/-! ### Weights -/

/-- The `unitInterval` complement has complementary `ℝ≥0` weight. -/
theorem unitInterval_toNNReal_symm (p : unitInterval) :
    unitInterval.toNNReal (unitInterval.symm p) = 1 - unitInterval.toNNReal p := by
  apply NNReal.coe_injective
  have hp : unitInterval.toNNReal p ≤ 1 := by
    rw [← NNReal.coe_le_coe, unitInterval.coe_toNNReal]
    exact p.2.2
  rw [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, NNReal.coe_sub hp,
    unitInterval.coe_toNNReal]
  simp

/-- The weight of a proposition in a one-edge Bernoulli trial. -/
noncomputable def propWeight (p : unitInterval) (a : Prop) : ℝ≥0∞ := by
  classical
  exact if a then (unitInterval.toNNReal p : ℝ≥0∞) else 1 - (unitInterval.toNNReal p : ℝ≥0∞)

/-- The Bernoulli measure on `Prop` at the singleton `{a}`. -/
theorem bernoulliMeasure_prop_eq (p : unitInterval) (a : Prop) :
    ProbabilityTheory.bernoulliMeasure (True : Prop) (False : Prop) p ({a} : Set Prop)
      = propWeight p a := by
  classical
  rw [ProbabilityTheory.bernoulliMeasure_apply (p := p) (s := ({a} : Set Prop))
    (measurableSet_singleton a)]
  by_cases ha : a
  · have h1 : (True : Prop) ∈ ({a} : Set Prop) := propext ⟨fun _ => ha, fun _ => trivial⟩
    have h2 : ¬ ((False : Prop) ∈ ({a} : Set Prop)) := by
      intro h
      rw [← h] at ha
      exact ha
    rw [ite_eq_left h1, ite_eq_right h2, propWeight, ite_eq_left ha]
  · have h1 : ¬ ((True : Prop) ∈ ({a} : Set Prop)) := by
      intro h
      exact ha (h ▸ trivial)
    have h2 : (False : Prop) ∈ ({a} : Set Prop) :=
      propext ⟨fun h => h.elim, fun h => absurd h ha⟩
    rw [ite_eq_right h1, ite_eq_left h2, propWeight, ite_eq_right ha, unitInterval_toNNReal_symm,
      ENNReal.coe_sub]
    norm_num

/-- The cylinder set of a finite edge pattern: configurations agreeing with `σ` on `s`. -/
def cylSet {V : Type*} (s : Finset (Sym2 V)) (σ : Sym2 V → Prop) :
    Set (PercLib.CriticalLRP.Config V) :=
  {ω | ∀ e ∈ s, ω e = σ e}

/-- The cylinder is the product-cylinder of the singleton fibres. -/
theorem cylSet_eq_pi {V : Type*} (s : Finset (Sym2 V)) (σ : Sym2 V → Prop) :
    cylSet s σ = Set.pi (s : Set (Sym2 V)) (fun e => ({σ e} : Set Prop)) :=
  Set.ext fun _ => Set.mem_pi.symm

/-- **The cylinder formula for the canonical edge law.**  For a finite set `s` of edges and an
arbitrary pattern `σ`, the mass of the cylinder `{ω | ∀ e ∈ s, ω e = σ e}` is the product of the
per-edge Bernoulli weights.  (`PercLib.CriticalLRP.edgeMeasure_cylinder_closed` is the special case
of the all-closed pattern.) -/
theorem edgeMeasure_cylinder_prop {V : Type*} [Countable V] (π : Sym2 V → unitInterval)
    (s : Finset (Sym2 V)) (σ : Sym2 V → Prop) :
    PercLib.CriticalLRP.edgeMeasure π (cylSet s σ)
      = ∏ e ∈ s, propWeight (π e) (σ e) := by
  classical
  rw [cylSet_eq_pi, PercLib.CriticalLRP.edgeMeasure_eq_infinitePi]
  refine (Measure.infinitePi_pi (μ := fun e =>
    ProbabilityTheory.bernoulliMeasure (True : Prop) (False : Prop) (π e))
    (t := fun e => ({σ e} : Set Prop)) (fun e _ => measurableSet_singleton (σ e))).trans ?_
  exact Finset.prod_congr rfl fun e _ => bernoulliMeasure_prop_eq (π e) (σ e)

end Window
end LRP

namespace LRP
namespace Window

open PercLib.CriticalLRP

variable {V : Type*} [Countable V]

/-! ### Per-edge weights: the canonical open probability is the finite-box `bem` -/

/-- The `ℝ≥0∞` mass of an open edge of the canonical law. -/
theorem toNNReal_bernoulliEdgeProb_eq (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0)
    (e : Sym2 V) :
    (unitInterval.toNNReal (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β e) : ℝ≥0∞)
      = ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * J e))) := by
  have h : (unitInterval.toNNReal (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β e) : ℝ)
      = 1 - Real.exp (-((β : ℝ) * J e)) := by
    rw [unitInterval.coe_toNNReal, PercLib.CriticalLRP.bernoulliEdgeProb_coe]
  rw [← ENNReal.ofReal_coe_nnreal, h]

/-- The `ℝ≥0∞` mass of a closed edge of the canonical law. -/
theorem toNNReal_symm_bernoulliEdgeProb_eq (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0)
    (e : Sym2 V) :
    (unitInterval.toNNReal
        (unitInterval.symm (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β e)) : ℝ≥0∞)
      = ENNReal.ofReal (1 - (1 - Real.exp (-((β : ℝ) * J e)))) := by
  have h1 : (0 : ℝ) ≤ 1 - Real.exp (-((β : ℝ) * J e)) := by
    have h2 : Real.exp (-((β : ℝ) * J e)) ≤ 1 := by
      rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
      exact Real.exp_le_exp.2 (by nlinarith [hJ e, β.2])
    linarith
  rw [unitInterval_toNNReal_symm, ENNReal.coe_sub, toNNReal_bernoulliEdgeProb_eq,
    ENNReal.coe_one, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 h1]

/-- The canonical one-edge weight of the bit `b` is the finite-box `bem` weight. -/
theorem propWeight_bernoulliEdgeProb {ι : Type*} (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (β : ℝ≥0) (emb : ι → Sym2 V) (i : ι) (b : Bool) :
    propWeight (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β (emb i)) (b = true)
      = ENNReal.ofReal (LRP.bem (fun i => J (emb i)) (β : ℝ) i b) := by
  cases b with
  | false =>
    rw [propWeight, ite_eq_right (by simp : ¬ ((false : Bool) = true)),
      ← ENNReal.coe_one, ← ENNReal.coe_sub, ← unitInterval_toNNReal_symm,
      toNNReal_symm_bernoulliEdgeProb_eq]
    rfl
  | true =>
    rw [propWeight, ite_eq_left (by simp : ((true : Bool) = true)),
      toNNReal_bernoulliEdgeProb_eq]
    rfl

/-- The finite-box one-edge weight is nonnegative. -/
theorem bem_nonneg {ι : Type*} (J : ι → ℝ) (β : ℝ) (hJ : ∀ i, 0 ≤ J i) (hβ : 0 ≤ β)
    (i : ι) (b : Bool) : 0 ≤ LRP.bem J β i b := by
  have h1 : 0 ≤ LRP.openProb J β i := by
    rw [LRP.openProb]
    have := Real.exp_pos (-(β * J i))
    have h2 : Real.exp (-(β * J i)) ≤ 1 := by
      rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
      exact Real.exp_le_exp.2 (by nlinarith [hJ i, hβ])
    linarith
  have h3 : LRP.openProb J β i ≤ 1 := by
    rw [LRP.openProb]
    have := Real.exp_pos (-(β * J i))
    linarith
  cases b with
  | false =>
    change 0 ≤ ite (false = true) (LRP.openProb J β i) (1 - LRP.openProb J β i)
    rw [ite_eq_right (by simp : ¬ (false = true))]
    linarith
  | true =>
    change 0 ≤ ite (true = true) (LRP.openProb J β i) (1 - LRP.openProb J β i)
    rw [ite_eq_left rfl]
    exact h1

/-- The finite-box configuration weight is nonnegative. -/
theorem confWeight_nonneg {ι : Type*} [Fintype ι] (J : ι → ℝ) (β : ℝ)
    (hJ : ∀ i, 0 ≤ J i) (hβ : 0 ≤ β) (x : ι → Bool) : 0 ≤ LRP.confWeight J β x :=
  Finset.prod_nonneg fun i _ => bem_nonneg J β hJ hβ i (x i)

/-- The fibre of a finite edge pattern over an injective edge embedding. -/
noncomputable def fibSet {ι : Type*} (emb : ι → Sym2 V) (x : ι → Bool) :
    Set (PercLib.CriticalLRP.Config V) := by
  classical
  exact {ω | ∀ i, decide (ω (emb i)) = x i}

omit [Countable V] in
/-- The fibre of a finite edge pattern is the cylinder over any finite edge set through which the
embedding factorises. -/
theorem fibSet_eq_cylSet {ι : Type*} (emb : ι → Sym2 V) (hinj : Function.Injective emb)
    (x : ι → Bool) (s : Finset (Sym2 V)) (hs : ∀ e, e ∈ s ↔ ∃ i, emb i = e) :
    fibSet emb x = cylSet s (fun e => ∃ i, emb i = e ∧ x i = true) := by
  classical
  ext ω
  simp only [fibSet, cylSet, Set.mem_ofPred_eq]
  constructor
  · intro h e he
    obtain ⟨i, rfl⟩ := (hs e).mp he
    have key : ∀ j, emb j = emb i → (x j = true ↔ ω (emb i)) := by
      intro j hj
      rw [hinj hj]
      rw [← h i]
      exact decide_eq_true_iff
    refine propext ⟨?_, ?_⟩
    · intro _
      exact ⟨i, rfl, (key i rfl).mpr ‹ω (emb i)›⟩
    · rintro ⟨j, hj, hxj⟩
      exact (key j hj).mp hxj
  · intro h i
    have hh := h (emb i) ((hs (emb i)).mpr ⟨i, rfl⟩)
    have key : (ω (emb i)) ↔ (x i = true) := by
      constructor
      · intro hw
        obtain ⟨j, hj, hxj⟩ : ∃ j, emb j = emb i ∧ x j = true := hh ▸ hw
        rwa [hinj hj] at hxj
      · intro hx
        exact hh ▸ (⟨i, rfl, hx⟩ : ∃ j, emb j = emb i ∧ x j = true)
    by_cases hw : ω (emb i)
    · rw [decide_eq_true_iff.mpr hw]
      exact (key.mp hw).symm
    · rw [decide_eq_false_iff_not.mpr hw]
      have hx : ¬ (x i = true) := fun hx => hw (key.mpr hx)
      simpa using hx

/-- **The mass of a finite edge fibre of the canonical law is the finite-box weight.** -/
theorem longRangeMeasure_fibSet {ι : Type*} [Fintype ι]
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) (emb : ι → Sym2 V)
    (hinj : Function.Injective emb) (x : ι → Bool) :
    PercLib.CriticalLRP.longRangeMeasure J hJ β (fibSet emb x)
      = ENNReal.ofReal (LRP.confWeight (fun i => J (emb i)) (β : ℝ) x) := by
  classical
  rw [fibSet_eq_cylSet emb hinj x (Finset.univ.image emb)
      (fun e => by rw [Finset.mem_image]; simp),
    show PercLib.CriticalLRP.longRangeMeasure J hJ β
        = PercLib.CriticalLRP.edgeMeasure (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β) from rfl,
    edgeMeasure_cylinder_prop]
  rw [Finset.prod_image (g := emb)
    (f := fun e => propWeight (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β e)
      (∃ i, emb i = e ∧ x i = true)) (fun a _ b _ hab => hinj hab)]
  rw [show LRP.confWeight (fun i => J (emb i)) (β : ℝ) x
      = ∏ i, LRP.bem (fun i => J (emb i)) (β : ℝ) i (x i) from rfl,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => bem_nonneg (fun i => J (emb i)) (β : ℝ)
      (fun i => hJ (emb i)) β.2 i (x i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show (∃ j, emb j = emb i ∧ x j = true) = (x i = true) from propext ?_]
  · exact propWeight_bernoulliEdgeProb J hJ β emb i (x i)
  · constructor
    · rintro ⟨j, hj, hxj⟩
      rwa [hinj hj] at hxj
    · intro hx
      exact ⟨i, rfl, hx⟩

/-- The finite set of `Bool` patterns belonging to a set `A`. -/
noncomputable def patternSet {ι : Type*} [Fintype ι] (A : Set (ι → Bool)) : Finset (ι → Bool) := by
  classical
  exact Finset.univ.filter (fun x => x ∈ A)

omit [Countable V] in
/-- A finite edge fibre is measurable. -/
theorem measurableSet_fibSet {ι : Type*} [Countable ι] (emb : ι → Sym2 V) (x : ι → Bool) :
    MeasurableSet (fibSet emb x) := by
  classical
  have hsingle : ∀ i : ι, MeasurableSet
      {ω : PercLib.CriticalLRP.Config V | decide (ω (emb i)) = x i} := by
    intro i
    cases hxx : x i with
    | false =>
      have h : {ω : PercLib.CriticalLRP.Config V | decide (ω (emb i)) = false}
          = {ω : PercLib.CriticalLRP.Config V | emb i ∉ ω} := by
        ext ω
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
        exact decide_eq_false_iff_not
      rw [h]
      exact (measurableSet_mem (emb i)).compl
    | true =>
      have h : {ω : PercLib.CriticalLRP.Config V | decide (ω (emb i)) = true}
          = {ω : PercLib.CriticalLRP.Config V | emb i ∈ ω} := by
        ext ω
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
        exact decide_eq_true_iff
      rw [h]
      exact measurableSet_mem (emb i)
  have h : fibSet emb x
      = ⋂ i, {ω : PercLib.CriticalLRP.Config V | decide (ω (emb i)) = x i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i => h i, fun h i => h i⟩
  rw [h]
  exact MeasurableSet.iInter hsingle

/-- **The restricted canonical law is the finite-box product law** (union-of-fibres form): the mass
of a finite union of edge fibres is the finite-box `confWeight` mass of the corresponding set of
`Bool` patterns. -/
theorem longRangeMeasure_biUnion_fibSet {ι : Type*} [Fintype ι]
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) (emb : ι → Sym2 V)
    (hinj : Function.Injective emb) (A : Set (ι → Bool)) :
    PercLib.CriticalLRP.longRangeMeasure J hJ β
        (⋃ x ∈ patternSet A, fibSet emb x)
      = ENNReal.ofReal (∑ x ∈ patternSet A, LRP.confWeight (fun i => J (emb i)) (β : ℝ) x) := by
  classical
  have hdisj : (↑(patternSet A) : Set (ι → Bool)).PairwiseDisjoint
      (fun x => fibSet emb x) := by
    intro x _ y _ hxy
    change Disjoint (fibSet emb x) (fibSet emb y)
    rw [Set.disjoint_left]
    intro ω hx hy
    simp only [fibSet, Set.mem_ofPred_eq] at hx hy
    exact hxy (funext fun i => by rw [← hx i, ← hy i])
  rw [measure_biUnion_finset hdisj (fun x _ => measurableSet_fibSet emb x)]
  rw [Finset.sum_congr rfl (fun x _ => longRangeMeasure_fibSet J hJ β emb hinj x)]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun x _ => confWeight_nonneg (fun i => J (emb i)) (β : ℝ) (fun i => hJ (emb i)) β.2 x)]

end Window
end LRP
