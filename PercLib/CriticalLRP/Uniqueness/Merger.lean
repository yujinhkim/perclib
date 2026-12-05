module
public import PercLib.CriticalLRP.Uniqueness.Basic
public import PercLib.CriticalLRP.CountableProduct.ZeroOne
public import PercLib.Percolation.Bond.RootIndependence

/-! # Deterministic cardinality drop when two infinite clusters merge -/

open MeasureTheory Set PercLib.Probability
open scoped ENNReal NNReal

noncomputable section

@[expose] public section

namespace PercLib.CriticalLRP.Uniqueness

open PercLib.Percolation.Bond
open PercLib.CriticalLRP

variable {V : Type*}

lemma mem_giants {ω : Config V} {C : Set V} :
    C ∈ giants ω ↔ C.Infinite ∧ ∃ x, C = cluster ω x := Iff.rfl

lemma giants_nonempty {ω : Config V} {C : Set V} (hC : C ∈ giants ω) : C.Nonempty :=
  hC.1.nonempty

lemma giants_eq_of_common_mem [Countable V] {ω : Config V} {C D : Set V}
    (hC : C ∈ giants ω) (hD : D ∈ giants ω) {z : V} (hzC : z ∈ C) (hzD : z ∈ D) :
    C = D := by
  obtain ⟨-, x, rfl⟩ := hC
  obtain ⟨-, y, rfl⟩ := hD
  have hxy : ω ∈ conn x y :=
    SimpleGraph.Reachable.trans hzC hzD.symm
  exact cluster_eq_of_mem_conn hxy

lemma cluster_subset_of_mem_of_infinite_giant [Countable V] {η ω : Config V} {C D : Set V}
    (hsub : η ⊆ ω) (hC : C ∈ giants η) (hD : D ∈ giants ω)
    {z : V} (hzC : z ∈ C) (hzD : z ∈ D) : C ⊆ D := by
  obtain ⟨hCi, x, rfl⟩ := hC
  obtain ⟨-, y, rfl⟩ := hD
  have hzx : ω ∈ conn z x := by
    exact SimpleGraph.Reachable.mono (openGraph_mono hsub) hzC.symm
  have hzy : ω ∈ conn z y := hzD.symm
  have hxy : ω ∈ conn x y := hzx.symm.trans hzy
  calc
    cluster η x ⊆ cluster ω x := cluster_mono hsub x
    _ = cluster ω y := cluster_eq_of_mem_conn hxy

lemma exists_old_giant_subset [Countable V] {η S : Set (Sym2 V)} (hS : S.Finite)
    {D : Set V} (hD : D ∈ giants (η ∪ S)) : ∃ C ∈ giants η, C ⊆ D := by
  classical
  obtain ⟨hDi, z, rfl⟩ := hD
  by_contra hn
  let T : Set V := (cluster (η ∪ S) z ∩ cluster η z) ∪
    ⋃ e ∈ S, ⋃ v ∈ {v : V | v ∈ e},
      (cluster (η ∪ S) z ∩ cluster η v)
  have hinter (w : V) : (cluster (η ∪ S) z ∩ cluster η w).Finite := by
    by_cases hi : (cluster η w).Infinite
    · by_cases hsub : cluster η w ⊆ cluster (η ∪ S) z
      · exact (hn ⟨cluster η w, ⟨hi, w, rfl⟩, hsub⟩).elim
      · have hdis : Disjoint (cluster η w) (cluster (η ∪ S) z) := by
          rw [Set.disjoint_left]
          intro u huw huz
          exact hsub (cluster_subset_of_mem_of_infinite_giant Set.subset_union_left
            (show cluster η w ∈ giants η from ⟨hi, w, rfl⟩)
            (show cluster (η ∪ S) z ∈ giants (η ∪ S) from ⟨hDi, z, rfl⟩) huw huz)
        rw [Set.inter_comm, Set.disjoint_iff_inter_eq_empty.mp hdis]
        exact Set.finite_empty
    · exact (Set.not_infinite.mp hi).subset Set.inter_subset_right
  have hT : T.Finite := by
    apply Set.Finite.union (hinter z)
    refine hS.biUnion fun e _ => ?_
    have heset : {v : V | v ∈ e} = (e.toFinset : Set V) := by
      ext v
      simp
    rw [heset]
    exact e.toFinset.finite_toSet.biUnion fun v _ => hinter v
  apply hDi
  apply hT.subset
  intro u hu
  have hcover := cluster_union_subset η S z hu
  rcases hcover with hz | hcover
  · exact Or.inl ⟨hu, hz⟩
  · exact Or.inr (Set.mem_iUnion₂.mp hcover |>.elim fun e he =>
      Set.mem_iUnion₂.mpr ⟨e, he.1, Set.mem_iUnion₂.mp he.2 |>.elim fun v hv =>
        Set.mem_iUnion₂.mpr ⟨v, hv.1, ⟨hu, hv.2⟩⟩⟩)

lemma ancestor_mem {η ω : Config V} {D : Set V}
    (h : ∃ C ∈ giants η, C ⊆ D) : ancestor η ω D ∈ giants η := by
  rw [ancestor, dite_eq_left h]
  exact (Classical.choose_spec h).1

lemma ancestor_subset {η ω : Config V} {D : Set V}
    (h : ∃ C ∈ giants η, C ⊆ D) : ancestor η ω D ⊆ D := by
  rw [ancestor, dite_eq_left h]
  exact (Classical.choose_spec h).2

lemma inv_of_separated_of_cluster_eq {η : Config V} {x y : V}
    (hsep : η ∉ conn x y) (h : cluster η x = cluster η y) : False := by
  apply hsep
  have hy : y ∈ cluster η y := mem_cluster_self η y
  rw [← h] at hy
  exact hy

/-- Opening finitely many edges and merging two different old giants strictly
reduces the extended number of giants, in the form `new + 1 ≤ old`. -/
theorem giantCount_add_one_le_of_merged [Countable V] {η ω : Config V}
    (hsub : η ⊆ ω) (hfin : (ω \ η).Finite) {x y : V}
    (hx : (cluster η x).Infinite) (hy : (cluster η y).Infinite)
    (hsep : η ∉ conn x y) (hjoin : ω ∈ conn x y) :
    giantCount ω + 1 ≤ giantCount η := by
  classical
  let S := ω \ η
  have hω : ω = η ∪ S := by
    change ω = η ∪ (ω \ η)
    exact (Set.union_sdiff_cancel hsub).symm
  have hxG : cluster η x ∈ giants η := ⟨hx, x, rfl⟩
  have hyG : cluster η y ∈ giants η := ⟨hy, y, rfl⟩
  have hxy : cluster η x ≠ cluster η y := fun h => inv_of_separated_of_cluster_eq hsep h
  let f : Set V → Set V := fun D =>
    if ancestor η ω D = cluster η y then cluster η x else ancestor η ω D
  have hex (D : Set V) (hD : D ∈ giants ω) : ∃ C ∈ giants η, C ⊆ D := by
    rw [hω] at hD
    exact exists_old_giant_subset hfin hD
  have hfold (D : Set V) (hD : D ∈ giants ω) : f D ∈ giants η := by
    simp only [f]
    split_ifs
    · exact hxG
    · exact ancestor_mem (hex D hD)
  have hfsub (D : Set V) (hD : D ∈ giants ω) : f D ⊆ D := by
    simp only [f]
    split_ifs with hanc
    · have hyD : cluster η y ⊆ D := hanc ▸ ancestor_subset (hex D hD)
      have hDy : cluster ω y = D := by
        obtain ⟨hDi, z, rfl⟩ := hD
        have hyz : ω ∈ conn z y := hyD (mem_cluster_self η y)
        exact cluster_eq_of_mem_conn hyz.symm
      calc
        cluster η x ⊆ cluster ω x := cluster_mono hsub x
        _ = cluster ω y := cluster_eq_of_mem_conn hjoin
        _ = D := hDy
    · exact ancestor_subset (hex D hD)
  have hfne (D : Set V) (hD : D ∈ giants ω) : f D ≠ cluster η y := by
    simp only [f]
    split_ifs with hanc
    · exact hxy
    · exact hanc
  have himage : f '' giants ω ⊆ giants η \ {cluster η y} := by
    rintro C ⟨D, hD, rfl⟩
    exact ⟨hfold D hD, by simpa using hfne D hD⟩
  have hinj : Set.InjOn f (giants ω) := by
    intro C hC D hD heq
    obtain ⟨z, hzC⟩ := giants_nonempty (hfold C hC)
    have hzCf : z ∈ f D := heq ▸ hzC
    exact giants_eq_of_common_mem hC hD (hfsub C hC hzC) (hfsub D hD hzCf)
  calc
    giantCount ω + 1 = (f '' giants ω).encard + 1 := by
      change (giants ω).encard + 1 = (f '' giants ω).encard + 1
      rw [hinj.encard_image]
    _ ≤ (giants η \ {cluster η y}).encard + 1 :=
      add_le_add_left (Set.encard_le_encard himage) 1
    _ = giantCount η := Set.encard_sdiff_singleton_add_one hyG

end PercLib.CriticalLRP.Uniqueness
