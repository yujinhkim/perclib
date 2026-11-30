/-
Coordinator development on production revision 22cae2928f5a5f22e28640707b0082c860f61f06.
-/
module

public import PercLib.CriticalLRP.Analysis.RelativeEntropy.FiniteDirac
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.QueryPlan

/-!
# Canonical product masses of faithfully encoded finite answer words

The reconstructed histories of `AdaptivePlan` transport the existing infinite-edge product
prefix theorem to the `QueryPlan` fibres. The statement needs nonhalting and nonrepeating rules,
but no finite edge set. A further instance identifies the finite-dimensional answer law with
the finite Dirac family from which the existing exact `klDiv` formula is proved.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LRP.AdaptivePlan

open LRP.Tree LRP.Window

variable {V : Type*} [Countable V]

omit [Countable V] in
/-- Matching finite word products in any commutative monoid. -/
theorem wordHistory_prod_map {M : Type*} [CommMonoid M] (T : DecisionTree (Sym2 V))
    (e₀ : Sym2 V) {n : ℕ} (x : Fin n → Bool) (f : Sym2 V → Bool → M) :
    ((wordHistory T e₀ n x).map (fun q => f q.1 q.2)).prod =
      ∏ j : Fin n, f (qe (toQueryPlan T e₀) x j) (x j) := by
  have hl : ∀ j : Fin n,
      f ((wordHistory T e₀ n x)[j.val]'(by rw [wordHistory_length]; exact j.2)).1
        ((wordHistory T e₀ n x)[j.val]'(by rw [wordHistory_length]; exact j.2)).2 =
      f (qe (toQueryPlan T e₀) x j) (x j) := by
    intro j
    rw [wordHistory_getElem]
  have hlist : (wordHistory T e₀ n x).map (fun q => f q.1 q.2) =
      List.ofFn (fun j : Fin n => f (qe (toQueryPlan T e₀) x j) (x j)) := by
    apply List.ext_getElem (by simp only [List.length_ofFn, List.length_map, wordHistory_length])
    intro i hi hi'
    simp only [List.getElem_map, List.getElem_ofFn]
    exact hl ⟨i, by simpa only [List.length_map, wordHistory_length] using hi⟩
  rw [hlist, List.prod_ofFn]

omit [Countable V] in
/-- The reconstructed-word product is exactly `TranscriptKL.prefMass`. -/
theorem wordHistory_prod_bem (J : Sym2 V → ℝ) (β : ℝ) (T : DecisionTree (Sym2 V))
    (e₀ : Sym2 V) {n : ℕ} (x : Fin n → Bool) :
    (List.map (fun q => LRP.bem J β q.1 q.2) (wordHistory T e₀ n x)).prod =
      prefMass J β (toQueryPlan T e₀) n x := by
  exact wordHistory_prod_map T e₀ x (fun e b => LRP.bem J β e b)

omit [Countable V] in
/-- Matching real Bernoulli weights embedded in `ℝ≥0∞`. -/
theorem wordHistory_prod_ofReal_bem (J : Sym2 V → ℝ) (β : ℝ)
    (T : DecisionTree (Sym2 V)) (e₀ : Sym2 V) {n : ℕ} (x : Fin n → Bool) :
    ((wordHistory T e₀ n x).map fun q => ENNReal.ofReal (LRP.bem J β q.1 q.2)).prod =
      ∏ j : Fin n, ENNReal.ofReal (LRP.bem J β (qe (toQueryPlan T e₀) x j) (x j)) := by
  exact wordHistory_prod_map T e₀ x (fun e b => ENNReal.ofReal (LRP.bem J β e b))

/-- **Exact canonical product mass of a query-plan answer fibre on an arbitrary edge set.** -/
theorem longRangeMeasure_ans (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0)
    (T : DecisionTree (Sym2 V)) (e₀ : Sym2 V)
    (hT : ∀ L, T.step L ≠ none) (hNR : NonRepeating T)
    {n : ℕ} (x : Fin n → Bool) :
    PercLib.CriticalLRP.longRangeMeasure J hJ β
        {ω : PercLib.CriticalLRP.Config V | ans (toQueryPlan T e₀) (bitOf ω) n = x} =
      ∏ j : Fin n, ENNReal.ofReal (LRP.bem J (β : ℝ) (qe (toQueryPlan T e₀) x j) (x j)) := by
  have hl := lawful_wordHistory T e₀ hT n x
  have hn := lawful_nodup T hNR _ hl
  have he := longRangeMeasure_transcript_of_lawful J hJ β hl hn
  rw [wordHistory_length] at he
  have hset : {ω : PercLib.CriticalLRP.Config V | ans (toQueryPlan T e₀) (bitOf ω) n = x} =
      {ω : PercLib.CriticalLRP.Config V |
        transcript T (bitOf ω) n = wordHistory T e₀ n x} := by
    ext ω
    exact ans_eq_iff_transcript_eq_wordHistory T e₀ hT (bitOf ω) n x
  rw [hset, he]
  exact wordHistory_prod_ofReal_bem J (β : ℝ) T e₀ x

omit [Countable V] in
/-- Measurability of the finite-dimensional canonical query-plan answer map. -/
theorem measurable_ans (T : DecisionTree (Sym2 V)) (e₀ : Sym2 V)
    (hT : ∀ L, T.step L ≠ none) (n : ℕ) :
    Measurable (fun ω : PercLib.CriticalLRP.Config V => ans (toQueryPlan T e₀) (bitOf ω) n) := by
  refine measurable_to_countable' fun x => ?_
  change MeasurableSet {ω : PercLib.CriticalLRP.Config V |
    ans (toQueryPlan T e₀) (bitOf ω) n = x}
  have hset : {ω : PercLib.CriticalLRP.Config V | ans (toQueryPlan T e₀) (bitOf ω) n = x} =
      {ω : PercLib.CriticalLRP.Config V |
        transcript T (bitOf ω) n = wordHistory T e₀ n x} := by
    ext ω
    exact ans_eq_iff_transcript_eq_wordHistory T e₀ hT (bitOf ω) n x
  rw [hset]
  exact measurableSet_transcript T n _

section Dirac

variable (J : Sym2 V → ℝ) (β : ℝ) (σ : QueryPlan (Sym2 V))

/-- A strictly positive query-plan word mass, in a form the finite-Dirac API can consume. -/
noncomputable def wordMass (hJ : ∀ e, 0 < J e) (hβ : 0 < β) {n : ℕ}
    (x : Fin n → Bool) : ℝ≥0 :=
  ⟨prefMass J β σ n x, (prefMass_pos hJ hβ n x).le⟩

omit [Countable V] in
@[simp] theorem coe_wordMass (hJ : ∀ e, 0 < J e) (hβ : 0 < β) {n : ℕ}
    (x : Fin n → Bool) : (wordMass J β σ hJ hβ x : ℝ) = prefMass J β σ n x := rfl

omit [Countable V] in
/-- Every reconstructed word has nonzero mass at positive intensity. -/
theorem wordMass_pos (hJ : ∀ e, 0 < J e) (hβ : 0 < β) {n : ℕ}
    (x : Fin n → Bool) : 0 < wordMass J β σ hJ hβ x := by
  exact prefMass_pos hJ hβ n x

omit [Countable V] in
/-- The reconstructed word masses form a probability law. -/
theorem sum_wordMass (hJ : ∀ e, 0 < J e) (hβ : 0 < β) (n : ℕ) :
    (∑ x : Fin n → Bool, wordMass J β σ hJ hβ x) = 1 := by
  apply NNReal.eq
  simp only [NNReal.coe_sum, coe_wordMass, NNReal.coe_one]
  exact prefMass_sum J β σ n

/-- The canonical product mass is the corresponding finite-Dirac weight. -/
theorem canonical_ans_eq_wordMass (hJpos : ∀ e, 0 < J e) (hβ : 0 < β)
    (T : DecisionTree (Sym2 V)) (e₀ : Sym2 V)
    (hT : ∀ L, T.step L ≠ none) (hNR : NonRepeating T)
    (h₀ : 0 ≤ J) {n : ℕ} (x : Fin n → Bool) :
    PercLib.CriticalLRP.longRangeMeasure J h₀ ⟨β, hβ.le⟩
        {ω : PercLib.CriticalLRP.Config V | ans (toQueryPlan T e₀) (bitOf ω) n = x} =
      (wordMass J β (toQueryPlan T e₀) hJpos hβ x : ℝ≥0∞) := by
  have hnonneg : ∀ e, 0 ≤ J e := fun e => hJpos e |>.le
  change _ = (wordMass J β (toQueryPlan T e₀) hJpos hβ x : ℝ≥0∞)
  have hw : (wordMass J β (toQueryPlan T e₀) hJpos hβ x : ℝ≥0∞) =
      ENNReal.ofReal (prefMass J β (toQueryPlan T e₀) n x) := by
    calc
      (wordMass J β (toQueryPlan T e₀) hJpos hβ x : ℝ≥0∞) =
        ENNReal.ofReal ((wordMass J β (toQueryPlan T e₀) hJpos hβ x : ℝ)) :=
          ENNReal.coe_nnreal_eq _
      _ = _ := rfl
  rw [hw]
  rw [show prefMass J β (toQueryPlan T e₀) n x =
      ∏ j : Fin n, LRP.bem J β (qe (toQueryPlan T e₀) x j) (x j) from rfl]
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => bem_nonneg J β hnonneg hβ.le _ _)]
  exact longRangeMeasure_ans J hnonneg ⟨β, hβ.le⟩ T e₀ hT hNR x

/-- The measurable finite-dimensional canonical law is exactly a finite Dirac sum. -/
theorem answerLaw_eq_diracSum (J : Sym2 V → ℝ) (β : ℝ) (T : DecisionTree (Sym2 V))
    (e₀ : Sym2 V) (hT : ∀ L, T.step L ≠ none) (hNR : NonRepeating T)
    (hJ : ∀ e, 0 < J e) (hβ : 0 < β) (n : ℕ) :
    (PercLib.CriticalLRP.longRangeMeasure J (fun e => hJ e |>.le) ⟨β, hβ.le⟩).map
      (fun ω : PercLib.CriticalLRP.Config V => ans (toQueryPlan T e₀) (bitOf ω) n) =
      KLFin.diracSum (wordMass J β (toQueryPlan T e₀) hJ hβ (n := n)) := by
  have hmeas := measurable_ans T e₀ hT n
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton x), KLFin.diracSum_singleton]
  change PercLib.CriticalLRP.longRangeMeasure J (fun e => hJ e |>.le) ⟨β, hβ.le⟩
      {ω : PercLib.CriticalLRP.Config V | ans (toQueryPlan T e₀) (bitOf ω) n = x} = _
  rw [canonical_ans_eq_wordMass J β hJ hβ T e₀ hT hNR
    (fun e => hJ e |>.le) x]

end Dirac

end LRP.AdaptivePlan
