module
public import PercLib.CriticalLRP.Uniqueness.Defs

/-! # Positive finite-cylinder modifications of Bernoulli configurations -/

open MeasureTheory Set PercLib.Probability
open scoped ENNReal NNReal

noncomputable section

@[expose] public section

namespace PercLib.CriticalLRP.Uniqueness

open PercLib.Percolation.Bond

variable {ι : Type*}

lemma measurable_overwrite (F a : Set ι) : Measurable (fun ω : Set ι => (ω \ F) ∪ a) := by
  classical
  apply Measurable.of_mem
  intro i
  by_cases hiF : i ∈ F
  · by_cases hia : i ∈ a
    · simp only [mem_union, mem_sdiff, hia, or_true]
      exact measurable_const
    · simp only [mem_union, mem_sdiff, hia, or_false, hiF, not_true_eq_false,
        and_false]
      exact measurable_const
  · simp only [mem_union, mem_sdiff, hiF, not_false_eq_true, and_true]
    by_cases hia : i ∈ a
    · simp only [hia, or_true]
      exact measurable_const
    · simp only [hia, or_false]
      exact measurable_set_mem i

lemma outsideWitness_eq_iUnion [Countable ι] (F : Finset ι) (A : Set (Set ι)) :
    outsideWitness (F : Set ι) A =
      ⋃ a : {a : Finset ι // (a : Set ι) ⊆ (F : Set ι)},
        (fun ω : Set ι => (ω \ (F : Set ι)) ∪ (a.1 : Set ι)) ⁻¹' A := by
  classical
  ext ω
  constructor
  · rintro ⟨η, hηA, hηω⟩
    let a : Finset ι := F.filter (· ∈ η)
    have ha : (a : Set ι) = η ∩ (F : Set ι) := by
      ext i
      simp [a, and_comm]
    have haF : (a : Set ι) ⊆ (F : Set ι) := ha ▸ Set.inter_subset_right
    refine Set.mem_iUnion.mpr ⟨⟨a, haF⟩, ?_⟩
    change (ω \ (F : Set ι)) ∪ (a : Set ι) ∈ A
    rw [← hηω, ha]
    convert hηA using 1
    ext i
    simp
  · intro hω
    obtain ⟨⟨a, haF⟩, hωa⟩ := Set.mem_iUnion.mp hω
    let η := (ω \ (F : Set ι)) ∪ (a : Set ι)
    refine ⟨η, hωa, ?_⟩
    ext i
    by_cases hiF : i ∈ F
    · simp [η, hiF]
    · have hia : i ∉ a := fun hia => hiF (haF hia)
      simp [η, hiF, hia]

lemma measurableSet_outsideWitness [Countable ι] (F : Finset ι) {A : Set (Set ι)}
    (hA : MeasurableSet A) : MeasurableSet (outsideWitness (F : Set ι) A) := by
  rw [outsideWitness_eq_iUnion]
  exact MeasurableSet.iUnion fun a => hA.preimage (measurable_overwrite _ _)

lemma subset_outsideWitness (F : Set ι) (A : Set (Set ι)) : A ⊆ outsideWitness F A := by
  intro ω hω
  exact ⟨ω, hω, rfl⟩

lemma outsideWitness_congr_outside (F : Set ι) (A : Set (Set ι))
    {ω ω' : Set ι} (h : ω \ F = ω' \ F) :
    ω ∈ outsideWitness F A ↔ ω' ∈ outsideWitness F A := by
  constructor
  · rintro ⟨η, hη, hηω⟩
    exact ⟨η, hη, hηω.trans h⟩
  · rintro ⟨η, hη, hηω⟩
    exact ⟨η, hη, hηω.trans h.symm⟩

/-- Positive probability is preserved for the actual event produced by forcing a
finite set open, provided every forced coordinate is openable and every coordinate
is closable. This is the finite-energy statement used by the merger argument. -/
theorem prodBernoulli_pos_of_forall_open_of_witness [Countable ι]
    (p : ι → unitInterval) (F : Finset ι) {A B : Set (Set ι)}
    (hA : MeasurableSet A) (hApos : 0 < prodBernoulli p A)
    (hp : ∀ i ∈ F, 0 < p i ∧ p i < 1)
    (hmod : ∀ η ω : Set ι, η ∈ A → η \ (F : Set ι) = ω \ (F : Set ι) →
      (F : Set ι) ⊆ ω → ω ∈ B) :
    0 < prodBernoulli p B := by
  classical
  let S := outsideWitness (F : Set ι) A
  have hS : MeasurableSet S := measurableSet_outsideWitness F hA
  have hSpos : 0 < prodBernoulli p S :=
    hApos.trans_le (measure_mono (subset_outsideWitness _ _))
  have hout : ∀ ω ω' : Set ι, ω \ (F : Set ι) = ω' \ (F : Set ι) →
      (ω ∈ S ↔ ω' ∈ S) := fun _ _ h => outsideWitness_congr_outside _ _ h
  have hC : 0 < prodBernoulli p
      (S ∩ {ω | ω ∩ (F : Set ι) = (F : Set ι)}) :=
    prodBernoulli_inter_pattern_pos p F F (Finset.Subset.refl _) S hS hout hSpos hp
  refine hC.trans_le (measure_mono ?_)
  rintro ω ⟨hωS, hωF⟩
  obtain ⟨η, hηA, hηω⟩ := hωS
  exact hmod η ω hηA hηω (Set.inter_eq_right.mp hωF)

end PercLib.CriticalLRP.Uniqueness
