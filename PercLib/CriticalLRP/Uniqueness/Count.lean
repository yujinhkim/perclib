module
public import PercLib.CriticalLRP.Uniqueness.Merger
public import PercLib.Percolation.Bond.Transport
public import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-! # Measurability and translation invariance of the giant count -/

open MeasureTheory Set PercLib.Probability
open scoped ENNReal NNReal

noncomputable section

@[expose] public section

namespace PercLib.CriticalLRP.Uniqueness

open PercLib.Percolation.Bond

variable {V : Type*}

lemma hasManyGiants_iff [Countable V] (ω : Config V) (n : ℕ) :
    (n : ℕ∞) ≤ giantCount ω ↔ ∃ f : Fin n → V,
      (∀ i, (cluster ω (f i)).Infinite) ∧
      ∀ i j, i ≠ j → ω ∉ conn (f i) (f j) := by
  classical
  rw [giantCount, Set.le_encard_iff_exists_fin_injective]
  constructor
  · rintro ⟨f, hf, hinj⟩
    let g : Fin n → V := fun i => Classical.choose (hf i).2
    have hg (i : Fin n) : f i = cluster ω (g i) := Classical.choose_spec (hf i).2
    refine ⟨g, ?_, ?_⟩
    · intro i
      rw [← hg i]
      exact (hf i).1
    · intro i j hij hconn
      apply hij
      apply hinj
      rw [hg i, hg j]
      exact cluster_eq_of_mem_conn hconn
  · rintro ⟨f, hinf, hsep⟩
    refine ⟨fun i => cluster ω (f i), ?_, ?_⟩
    · intro i
      exact ⟨hinf i, f i, rfl⟩
    · intro i j heq
      by_contra hij
      apply hsep i j hij
      have hmem : f j ∈ cluster ω (f j) := mem_cluster_self ω (f j)
      change cluster ω (f i) = cluster ω (f j) at heq
      rw [← heq] at hmem
      exact hmem

lemma measurableSet_hasManyGiants [Countable V] (n : ℕ) :
    MeasurableSet {ω : Config V | (n : ℕ∞) ≤ giantCount ω} := by
  have hset : {ω : Config V | (n : ℕ∞) ≤ giantCount ω} =
      ⋃ f : Fin n → V,
        (⋂ i, {ω | (cluster ω (f i)).Infinite}) ∩
          (⋂ i, ⋂ j, ⋂ (_ : i ≠ j), (conn (f i) (f j))ᶜ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact hasManyGiants_iff ω n
  rw [hset]
  exact MeasurableSet.iUnion fun f =>
    (MeasurableSet.iInter fun i => measurableSet_cluster_infinite (f i)).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => (measurableSet_conn (f i) (f j)).compl)

lemma measurableSet_giantCount_eq_nat [Countable V] (n : ℕ) :
    MeasurableSet {ω : Config V | giantCount ω = (n : ℕ∞)} := by
  have hset : {ω : Config V | giantCount ω = (n : ℕ∞)} =
      {ω : Config V | (n : ℕ∞) ≤ giantCount ω} \
        {ω : Config V | ((n + 1 : ℕ) : ℕ∞) ≤ giantCount ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · intro heq
      rw [heq]
      refine ⟨le_rfl, ?_⟩
      intro h
      have hn : n + 1 ≤ n := ENat.natCast_le_natCast.mp h
      omega
    · rintro ⟨hlo, hhi⟩
      have hlt : giantCount ω < ((n + 1 : ℕ) : ℕ∞) := lt_of_not_ge hhi
      have hle : giantCount ω ≤ (n : ℕ∞) := by
        have hlt' : giantCount ω < (n : ℕ∞) + 1 := by
          convert hlt using 1
          simp
        exact ENat.lt_natCast_add_one_iff.mp hlt'
      exact le_antisymm hle hlo
  rw [hset]
  exact (measurableSet_hasManyGiants n).diff (measurableSet_hasManyGiants (n + 1))

lemma measurable_giantCount [Countable V] : Measurable (giantCount : Config V → ℕ∞) := by
  apply ENat.measurable_iff.2
  intro n
  change MeasurableSet {ω : Config V | giantCount ω = (n : ℕ∞)}
  exact measurableSet_giantCount_eq_nat n

lemma giants_image {W : Type*} (σ : V ≃ W) (ω : Config V) :
    giants (Sym2.map σ '' ω) = (fun C : Set V => σ '' C) '' giants ω := by
  ext C
  constructor
  · rintro ⟨hCi, y, rfl⟩
    let x := σ.symm y
    have hy : σ x = y := σ.apply_symm_apply y
    refine ⟨cluster ω x, ⟨?_, x, rfl⟩, ?_⟩
    · have himg : (σ '' cluster ω x).Infinite := by
        rw [← cluster_image, hy]
        exact hCi
      exact (Set.infinite_image_iff σ.injective.injOn).mp himg
    · change σ '' cluster ω x = cluster (Sym2.map σ '' ω) y
      rw [← cluster_image, hy]
  · rintro ⟨D, ⟨hDi, x, rfl⟩, rfl⟩
    refine ⟨?_, σ x, ?_⟩
    · exact (Set.infinite_image_iff σ.injective.injOn).mpr hDi
    · change σ '' cluster ω x = cluster (Sym2.map σ '' ω) (σ x)
      exact (cluster_image σ ω x).symm

lemma giantCount_image {W : Type*} (σ : V ≃ W) (ω : Config V) :
    giantCount (Sym2.map σ '' ω) = giantCount ω := by
  rw [giantCount, giants_image, giantCount,
    σ.injective.image_injective.encard_image]

lemma measurableSet_giantCount_eq [Countable V] (c : ℕ∞) :
    MeasurableSet {ω : Config V | giantCount ω = c} :=
  measurable_giantCount (measurableSet_singleton c)

end PercLib.CriticalLRP.Uniqueness
