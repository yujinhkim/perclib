module
public import PercLib.CriticalLRP.Analysis.BurtonKeane.Encounter.Basic
public import PercLib.CriticalLRP.Uniqueness.FiniteMultiplicity
public import PercLib.CriticalLRP.Uniqueness.ModelFacts
public import PercLib.Percolation.Bond.Degree

/-!
# Positive-probability infinite trifurcations from at least four giants

This file contains only literal bond-deletion definitions and their graph and
measurability lemmas.  The main finite-energy argument is below it.  A
trifurcation has three actual neighbours of the centre whose clusters after
deleting all bonds incident to the centre are infinite and pairwise separated.
-/

open MeasureTheory Set PercLib.Probability
open scoped ENNReal NNReal

set_option autoImplicit false
set_option linter.hashCommand false

noncomputable section

@[expose] public section

namespace PercLib.CriticalLRP.Uniqueness

open PercLib.Percolation.Bond

variable {V : Type*}

/-- Every bond incident to `x`, including the irrelevant diagonal bond. -/
def centreBonds (x : V) : Set (Sym2 V) := {e | x ∈ e}

/-- Three genuine infinite, pairwise separated arms attached to `x` by open
edges.  All arm assertions use the configuration with every centre bond
removed, not merely the original configuration. -/
def HasInfiniteTrifurcation (ω : Config V) (x : V) : Prop :=
  ∃ f : Fin 3 → V,
    (∀ i, (openGraph ω).Adj x (f i)) ∧
    (∀ i, (cluster (ω \ centreBonds x) (f i)).Infinite) ∧
    ∀ i j, i ≠ j → (ω \ centreBonds x) ∉ conn (f i) (f j)

/-- Three old infinite clusters which are pairwise separated and do not contain
`x`.  This is the positive-measure witness event used before insertion. -/
def SeparatedAvoiding (ω : Config V) (x : V) (f : Fin 3 → V) : Prop :=
  (∀ i, (cluster ω (f i)).Infinite) ∧
  (∀ i, x ∉ cluster ω (f i)) ∧
  ∀ i j, i ≠ j → ω ∉ conn (f i) (f j)

/-- Removing precisely the centre bonds is graph deletion of its incidence
set.  The diagonal convention causes no discrepancy. -/
theorem openGraph_sdiff_centreBonds (ω : Config V) (x : V) :
    openGraph (ω \ centreBonds x) = (openGraph ω).deleteIncidenceSet x := by
  ext u v
  simp only [openGraph_adj_iff, SimpleGraph.deleteIncidenceSet_adj, centreBonds,
    Set.mem_sdiff, Set.mem_ofPred_eq, Sym2.mem_iff]
  constructor
  · rintro ⟨⟨huv, hx⟩, hne⟩
    exact ⟨⟨huv, hne⟩, fun h => hx (Or.inl h.symm), fun h => hx (Or.inr h.symm)⟩
  · rintro ⟨⟨huv, hne⟩, hux, hvx⟩
    exact ⟨⟨huv, by rintro (rfl | rfl) <;> contradiction⟩, hne⟩

/-- If `x` is outside an old cluster, deleting all centre bonds leaves that
whole cluster unchanged.  In particular no finite-deletion survival premise is
needed for an arm which already avoids the centre. -/
theorem cluster_sdiff_centreBonds_eq_of_not_mem {ω : Config V} {x y : V}
    (hx : x ∉ cluster ω y) :
    cluster (ω \ centreBonds x) y = cluster ω y := by
  classical
  have hy : y ≠ x := by
    intro h
    subst y
    exact hx (mem_cluster_self ω x)
  ext z
  change (openGraph (ω \ centreBonds x)).Reachable y z ↔
    (openGraph ω).Reachable y z
  rw [openGraph_sdiff_centreBonds]
  constructor
  · exact fun h => h.mono ((openGraph ω).deleteIncidenceSet_le x)
  · intro hyz
    apply (BKCount.reachable_deleteIncidenceSet_iff (G := openGraph ω) hy).2
    obtain ⟨p⟩ := hyz
    refine ⟨p, ?_⟩
    intro hxp
    apply hx
    exact ⟨p.takeUntil x hxp⟩


/-- Bond deletion at a fixed centre is measurable. -/
theorem measurable_sdiff_centreBonds (x : V) :
    Measurable (fun ω : Config V => ω \ centreBonds x) := by
  simpa using measurable_overwrite (centreBonds x) (∅ : Config V)

/-- The old-arm witness event is measurable. -/
theorem measurableSet_separatedAvoiding [Countable V] (x : V) (f : Fin 3 → V) :
    MeasurableSet {ω : Config V | SeparatedAvoiding ω x f} := by
  have hav (i : Fin 3) : MeasurableSet {ω : Config V | x ∉ cluster ω (f i)} := by
    change MeasurableSet (conn (f i) x)ᶜ
    exact (measurableSet_conn (f i) x).compl
  have hset : {ω : Config V | SeparatedAvoiding ω x f} =
      (⋂ i, {ω : Config V | (cluster ω (f i)).Infinite}) ∩
        ((⋂ i, {ω : Config V | x ∉ cluster ω (f i)}) ∩
          (⋂ i, ⋂ j, ⋂ (_ : i ≠ j), (conn (f i) (f j))ᶜ)) := by
    ext ω
    simp only [SeparatedAvoiding, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff]
  rw [hset]
  exact (MeasurableSet.iInter fun i => measurableSet_cluster_infinite (f i)).inter
    ((MeasurableSet.iInter hav).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => (measurableSet_conn (f i) (f j)).compl))

/-- The final three-arm event is measurable, including all assertions after
centre deletion. -/
theorem measurableSet_hasInfiniteTrifurcation [Countable V] (x : V) :
    MeasurableSet {ω : Config V | HasInfiniteTrifurcation ω x} := by
  have hdel := measurable_sdiff_centreBonds (V := V) x
  have hinf (y : V) :
      MeasurableSet {ω : Config V | (cluster (ω \ centreBonds x) y).Infinite} := by
    exact (measurableSet_cluster_infinite y).preimage hdel
  have hconn (y z : V) :
      MeasurableSet {ω : Config V | (ω \ centreBonds x) ∉ conn y z} := by
    exact (measurableSet_conn y z).compl.preimage hdel
  have hset : {ω : Config V | HasInfiniteTrifurcation ω x} =
      ⋃ f : Fin 3 → V,
        (⋂ i, {ω : Config V | (openGraph ω).Adj x (f i)}) ∩
          ((⋂ i, {ω : Config V | (cluster (ω \ centreBonds x) (f i)).Infinite}) ∩
            (⋂ i, ⋂ j, ⋂ (_ : i ≠ j),
              {ω : Config V | (ω \ centreBonds x) ∉ conn (f i) (f j)})) := by
    ext ω
    simp only [HasInfiniteTrifurcation, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter]
  rw [hset]
  exact MeasurableSet.iUnion fun f =>
    (MeasurableSet.iInter fun i => measurableSet_adj x (f i)).inter
      ((MeasurableSet.iInter fun i => hinf (f i)).inter
        (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
          MeasurableSet.iInter fun _ => hconn (f i) (f j)))


/-- Four pairwise separated infinite roots yield three whose clusters avoid a
prescribed centre.  At most one old cluster can contain that centre. -/
theorem exists_separatedAvoiding_of_four {ω : Config V} {x : V} {f : Fin 4 → V}
    (hinf : ∀ i, (cluster ω (f i)).Infinite)
    (hsep : ∀ i j, i ≠ j → ω ∉ conn (f i) (f j)) :
    ∃ g : Fin 3 → V, SeparatedAvoiding ω x g := by
  have hatMostOne : ∀ i j, x ∈ cluster ω (f i) → x ∈ cluster ω (f j) → i = j := by
    intro i j hi hj
    by_contra hij
    apply hsep i j hij
    exact hi.trans hj.symm
  have assemble (τ : Fin 3 → Fin 4) (hτ : Function.Injective τ)
      (havoid : ∀ k, x ∉ cluster ω (f (τ k))) :
      SeparatedAvoiding ω x (fun k => f (τ k)) := by
    refine ⟨fun k => hinf (τ k), havoid, ?_⟩
    intro a b hab hconn
    exact hsep (τ a) (τ b) (fun h => hab (hτ h)) hconn
  by_cases hbad : ∃ i, x ∈ cluster ω (f i)
  · obtain ⟨i, hi⟩ := hbad
    have hother (j : Fin 4) (hji : j ≠ i) : x ∉ cluster ω (f j) := by
      intro hxj
      exact hji (hatMostOne j i hxj hi)
    fin_cases i
    · let τ : Fin 3 → Fin 4 := ![1, 2, 3]
      exact ⟨fun k => f (τ k), assemble τ (by decide)
        (fun k => hother (τ k) (by fin_cases k <;> decide))⟩
    · let τ : Fin 3 → Fin 4 := ![0, 2, 3]
      exact ⟨fun k => f (τ k), assemble τ (by decide)
        (fun k => hother (τ k) (by fin_cases k <;> decide))⟩
    · let τ : Fin 3 → Fin 4 := ![0, 1, 3]
      exact ⟨fun k => f (τ k), assemble τ (by decide)
        (fun k => hother (τ k) (by fin_cases k <;> decide))⟩
    · let τ : Fin 3 → Fin 4 := ![0, 1, 2]
      exact ⟨fun k => f (τ k), assemble τ (by decide)
        (fun k => hother (τ k) (by fin_cases k <;> decide))⟩
  · push Not at hbad
    let τ : Fin 3 → Fin 4 := ![0, 1, 2]
    exact ⟨fun k => f (τ k), assemble τ (by decide) (fun k => hbad (τ k))⟩


open Classical in
/-- The three bonds used to attach old arms to `x`. -/
noncomputable def attachmentBonds (x : V) (f : Fin 3 → V) : Finset (Sym2 V) :=
  Finset.univ.image (fun i => s(x, f i))

theorem mem_attachmentBonds {x : V} {f : Fin 3 → V} {e : Sym2 V} :
    e ∈ attachmentBonds x f ↔ ∃ i, e = s(x, f i) := by
  classical
  simp [attachmentBonds, eq_comm]

theorem self_mem_attachmentBonds (x : V) (f : Fin 3 → V) (i : Fin 3) :
    s(x, f i) ∈ attachmentBonds x f :=
  mem_attachmentBonds.mpr ⟨i, rfl⟩

theorem attachmentBonds_subset_centreBonds (x : V) (f : Fin 3 → V) :
    (attachmentBonds x f : Set (Sym2 V)) ⊆ centreBonds x := by
  classical
  intro e he
  rw [Finset.mem_coe, mem_attachmentBonds] at he
  obtain ⟨i, rfl⟩ := he
  exact Sym2.mem_mk_left x (f i)

/-- Opening just the three centre attachments turns three old separated arms
into a genuine trifurcation. -/
theorem hasInfiniteTrifurcation_of_separatedAvoiding {η ω : Config V} {x : V}
    {f : Fin 3 → V} (hη : SeparatedAvoiding η x f)
    (hout : η \ (attachmentBonds x f : Set (Sym2 V)) =
      ω \ (attachmentBonds x f : Set (Sym2 V)))
    (hopen : (attachmentBonds x f : Set (Sym2 V)) ⊆ ω) :
    HasInfiniteTrifurcation ω x := by
  classical
  have hsub := attachmentBonds_subset_centreBonds x f
  have hdel : ω \ centreBonds x = η \ centreBonds x := by
    ext e
    by_cases he : e ∈ centreBonds x
    · simp [he]
    · have heF : e ∉ (attachmentBonds x f : Set (Sym2 V)) := fun h => he (hsub h)
      have heout := Set.ext_iff.mp hout e
      simp only [Set.mem_sdiff, heF, not_false_eq_true, and_true] at heout
      simp only [Set.mem_sdiff, he, not_false_eq_true, and_true]
      exact heout.symm
  have hne (i : Fin 3) : f i ≠ x := by
    intro h
    apply hη.2.1 i
    rw [← h]
    exact mem_cluster_self η (f i)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i
    apply (openGraph_adj_iff ω x (f i)).2
    exact ⟨hopen (by exact_mod_cast self_mem_attachmentBonds x f i), (hne i).symm⟩
  · intro i
    rw [hdel, cluster_sdiff_centreBonds_eq_of_not_mem (hη.2.1 i)]
    exact hη.1 i
  · intro i j hij hconn
    rw [hdel] at hconn
    exact hη.2.2 i j hij (conn_mono Set.sdiff_subset hconn)


/-- At least four giants almost surely give a fixed-centre infinite
trifurcation with positive probability.  The fourth giant is used only to
select three old clusters avoiding the centre; no extended-natural subtraction
or `∞ + 1 ≤ ∞` argument occurs. -/
theorem pos_hasInfiniteTrifurcation_of_four_le [Countable V]
    (q : Sym2 V → unitInterval)
    (hp : ∀ {x y : V}, x ≠ y → 0 < q s(x, y) ∧ q s(x, y) < 1)
    (x : V) (hfour : ∀ᵐ ω ∂law q, (4 : ℕ∞) ≤ giantCount ω) :
    0 < law q {ω : Config V | HasInfiniteTrifurcation ω x} := by
  classical
  let A : Set (Config V) := {ω | (4 : ℕ∞) ≤ giantCount ω}
  have hAone : law q A = 1 := by
    change law q {ω : Config V | (4 : ℕ∞) ≤ giantCount ω} = 1
    simpa using (ae_mem_iff_measure_eq
      (measurableSet_hasManyGiants 4).nullMeasurableSet).mp hfour
  have hcover : A ⊆ ⋃ f : Fin 3 → V, {ω : Config V | SeparatedAvoiding ω x f} := by
    intro ω hω
    change (4 : ℕ∞) ≤ giantCount ω at hω
    obtain ⟨f, hinf, hsep⟩ := (hasManyGiants_iff ω 4).mp hω
    obtain ⟨g, hg⟩ := exists_separatedAvoiding_of_four (x := x) hinf hsep
    exact Set.mem_iUnion.mpr ⟨g, hg⟩
  obtain ⟨f, hfpos⟩ : ∃ f : Fin 3 → V,
      0 < law q {ω : Config V | SeparatedAvoiding ω x f} := by
    by_contra h
    push Not at h
    have hz (f : Fin 3 → V) : law q {ω : Config V | SeparatedAvoiding ω x f} = 0 :=
      le_antisymm (h f) bot_le
    have hUnull : law q (⋃ f : Fin 3 → V,
        {ω : Config V | SeparatedAvoiding ω x f}) = 0 := measure_iUnion_null hz
    have hAnull : law q A = 0 := measure_mono_null hcover hUnull
    rw [hAone] at hAnull
    exact one_ne_zero hAnull
  have hne (i : Fin 3) : f i ≠ x := by
    intro hxi
    have hempty : {ω : Config V | SeparatedAvoiding ω x f} = ∅ := by
      ext η
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hη
      apply hη.2.1 i
      rw [← hxi]
      exact mem_cluster_self η (f i)
    rw [hempty] at hfpos
    simp at hfpos
  change 0 < prodBernoulli q {ω : Config V | HasInfiniteTrifurcation ω x}
  exact prodBernoulli_pos_of_forall_open_of_witness q (attachmentBonds x f)
    (measurableSet_separatedAvoiding x f) hfpos (by
      intro e he
      rw [mem_attachmentBonds] at he
      obtain ⟨i, rfl⟩ := he
      exact hp (hne i).symm) (by
      intro η ω hη hout hopen
      exact hasInfiniteTrifurcation_of_separatedAvoiding hη hout hopen)

/-- The almost-sure `⊤` alternative gives a positive-probability infinite
trifurcation at every prescribed centre. -/
theorem pos_hasInfiniteTrifurcation_of_top [Countable V]
    (q : Sym2 V → unitInterval)
    (hp : ∀ {x y : V}, x ≠ y → 0 < q s(x, y) ∧ q s(x, y) < 1)
    (x : V) (htop : ∀ᵐ ω ∂law q, giantCount ω = ⊤) :
    0 < law q {ω : Config V | HasInfiniteTrifurcation ω x} := by
  apply pos_hasInfiniteTrifurcation_of_four_le q hp x
  filter_upwards [htop] with ω hω
  rw [hω]
  exact le_top



/-- Transport commutes with deletion of all centre bonds. -/
theorem image_sdiff_centreBonds {W : Type*} (σ : V ≃ W) (ω : Config V) (x : V) :
    Sym2.map σ '' (ω \ centreBonds x) =
      (Sym2.map σ '' ω) \ centreBonds (σ x) := by
  have hmem (e : Sym2 W) : x ∈ Sym2.map σ.symm e ↔ σ x ∈ e := by
    rw [Sym2.mem_map]
    constructor
    · rintro ⟨a, ha, hax⟩
      have haeq : a = σ x := by
        calc
          a = σ (σ.symm a) := (σ.apply_symm_apply a).symm
          _ = σ x := congrArg σ hax
      simpa [haeq] using ha
    · intro hx
      exact ⟨σ x, hx, σ.symm_apply_apply x⟩
  ext e
  simp only [Set.mem_sdiff, mem_image_sym2Map_iff, centreBonds, Set.mem_ofPred_eq]
  rw [hmem]

/-- A vertex bijection transports an infinite trifurcation, retaining original
adjacency and all centre-deleted arm assertions. -/
theorem hasInfiniteTrifurcation_image {W : Type*} (σ : V ≃ W) {ω : Config V} {x : V}
    (h : HasInfiniteTrifurcation ω x) :
    HasInfiniteTrifurcation (Sym2.map σ '' ω) (σ x) := by
  obtain ⟨f, hadj, hinf, hsep⟩ := h
  refine ⟨fun i => σ (f i), ?_, ?_, ?_⟩
  · intro i
    exact (openGraph_image_adj_iff σ ω x (f i)).2 (hadj i)
  · intro i
    have hi := (cluster_image_infinite_iff σ (ω \ centreBonds x) (f i)).2 (hinf i)
    rw [image_sdiff_centreBonds] at hi
    exact hi
  · intro i j hij hconn
    rw [← image_sdiff_centreBonds] at hconn
    exact hsep i j hij ((image_mem_conn_iff σ (ω \ centreBonds x) (f i) (f j)).1 hconn)

/-- The transported trifurcation event has exactly the original event as its
preimage. -/
theorem preimage_hasInfiniteTrifurcation_image {W : Type*} (σ : V ≃ W) (x : V) :
    (fun ω : Config V => Sym2.map σ '' ω) ⁻¹'
      {η : Config W | HasInfiniteTrifurcation η (σ x)} =
        {ω : Config V | HasInfiniteTrifurcation ω x} := by
  ext ω
  change HasInfiniteTrifurcation (Sym2.map σ '' ω) (σ x) ↔
    HasInfiniteTrifurcation ω x
  constructor
  · intro h
    have hs := hasInfiniteTrifurcation_image σ.symm h
    simpa only [image_sym2Map_symm_image, Equiv.symm_apply_apply] using hs
  · exact hasInfiniteTrifurcation_image σ

/-- Law transport preserves the trifurcation probability. -/
theorem law_hasInfiniteTrifurcation_eq_of_map_law {W : Type*}
    {q : Sym2 V → unitInterval} {q' : Sym2 W → unitInterval}
    (σ : V ≃ W) (h : (law q).map (fun ω => Sym2.map σ '' ω) = law q') (x : V) :
    law q' {ω : Config W | HasInfiniteTrifurcation ω (σ x)} =
      law q {ω : Config V | HasInfiniteTrifurcation ω x} := by
  rw [← h, map_image_sym2Map_apply, preimage_hasInfiniteTrifurcation_image]

/-- Under a translation-invariant law, every translated centre has the same
trifurcation probability. -/
theorem law_hasInfiniteTrifurcation_add_right [AddGroup V]
    (q : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, q s(x + g, y + g) = q s(x, y)) (x g : V) :
    law q {ω : Config V | HasInfiniteTrifurcation ω (x + g)} =
      law q {ω : Config V | HasInfiniteTrifurcation ω x} := by
  let σ := Equiv.addRight g
  have hmap : (law q).map (fun ω => Sym2.map σ '' ω) = law q := by
    exact (measurePreserving_image_sym2Map_add q hq g).map_eq
  exact law_hasInfiniteTrifurcation_eq_of_map_law σ hmap x



/-- Every actual infinite trifurcation yields, through the completed
single-centre construction, a genuine acyclic subgraph of the original open
graph with three selected original neighbours and three centre-avoiding
`BranchMeets` paths.  This is a local forest witness, not a simultaneous forest
for different centres. -/
theorem exists_original_forest_of_hasInfiniteTrifurcation {ω : Config V} {x : V}
    (h : HasInfiniteTrifurcation ω x) :
    ∃ F : SimpleGraph V, ∃ A N : Finset V,
      F ≤ openGraph ω ∧ F.IsAcyclic ∧ A.card = 3 ∧
      ∀ a ∈ A, F.Adj x a ∧ BKCount.BranchMeets F N x a := by
  classical
  obtain ⟨f, hadj, hinf, hsep⟩ := h
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    apply hsep i j hne
    change (openGraph (ω \ centreBonds x)).Reachable (f i) (f j)
    rw [hij]
  have hn (i : Fin 3) :
      ∃ n, n ∈ cluster (ω \ centreBonds x) (f i) ∧ n ≠ x := by
    obtain ⟨n, hn, hnx⟩ := (hinf i).exists_notMem_finset {x}
    exact ⟨n, hn, by simpa using hnx⟩
  choose n hn hnx using hn
  let A : Finset V := Finset.univ.image f
  let N : Finset V := Finset.univ.image n
  have hAcard : A.card = 3 := by
    simp only [A]
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hAG : ∀ a ∈ A, (openGraph ω).Adj x a := by
    intro a ha
    simp only [A, Finset.mem_image] at ha
    obtain ⟨i, -, rfl⟩ := ha
    exact hadj i
  have hpair : ∀ {a b : V}, a ∈ A → b ∈ A →
      ((openGraph ω).deleteIncidenceSet x).Reachable a b → a = b := by
    intro a b ha hb hab
    simp only [A, Finset.mem_image] at ha hb
    obtain ⟨i, -, rfl⟩ := ha
    obtain ⟨j, -, rfl⟩ := hb
    by_contra hij
    apply hsep i j (fun h => hij (congrArg f h))
    change (openGraph (ω \ centreBonds x)).Reachable (f i) (f j)
    rw [openGraph_sdiff_centreBonds]
    exact hab
  have hAN : ∀ a ∈ A, ∃ z ∈ N,
      ((openGraph ω).deleteIncidenceSet x).Reachable a z := by
    intro a ha
    simp only [A, Finset.mem_image] at ha
    obtain ⟨i, -, rfl⟩ := ha
    refine ⟨n i, ?_, ?_⟩
    · simp only [N, Finset.mem_image]
      exact ⟨i, Finset.mem_univ _, rfl⟩
    · have hni := hn i
      change (openGraph (ω \ centreBonds x)).Reachable (f i) (n i) at hni
      rw [openGraph_sdiff_centreBonds] at hni
      exact hni
  obtain ⟨F₀, F, _hF₀, _hF₀acyc, _hreach, _hF₀F, hFG, hFacyc, hbranches⟩ :=
    BKCount.exists_deletedComponent_forest A N hAG hpair hAN
  exact ⟨F, A, N, hFG, hFacyc, hAcard, hbranches⟩

open Classical in
/-- Number of actual infinite trifurcations centred in a finite window. -/
noncomputable def trifurcationCount (Λ : Finset V) (ω : Config V) : ℕ :=
  (Λ.filter (fun x => HasInfiniteTrifurcation ω x)).card

/-- Exact finite-window first-moment identity for the simultaneous event. -/
theorem lintegral_trifurcationCount [Countable V] (q : Sym2 V → unitInterval)
    (Λ : Finset V) :
    (∫⁻ ω, (trifurcationCount Λ ω : ℝ≥0∞) ∂law q) =
      ∑ x ∈ Λ, law q {ω : Config V | HasInfiniteTrifurcation ω x} := by
  classical
  have hpt (ω : Config V) : (trifurcationCount Λ ω : ℝ≥0∞) =
      ∑ x ∈ Λ, {η : Config V | HasInfiniteTrifurcation η x}.indicator
        (fun _ => (1 : ℝ≥0∞)) ω := by
    rw [trifurcationCount, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : HasInfiniteTrifurcation ω x <;> simp [Set.indicator, h]
  simp_rw [hpt]
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [lintegral_indicator_const (measurableSet_hasInfiniteTrifurcation x), one_mul]
  · intro x hx
    exact measurable_const.indicator (measurableSet_hasInfiniteTrifurcation x)

/-- Translation invariance evaluates the simultaneous expected encounter count
as window cardinality times one common positive-candidate intensity. -/
theorem lintegral_trifurcationCount_eq_card_mul [AddGroup V] [Countable V]
    (q : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, q s(x + g, y + g) = q s(x, y))
    (Λ : Finset V) (x₀ : V) :
    (∫⁻ ω, (trifurcationCount Λ ω : ℝ≥0∞) ∂law q) =
      (Λ.card : ℝ≥0∞) * law q {ω : Config V | HasInfiniteTrifurcation ω x₀} := by
  rw [lintegral_trifurcationCount]
  have hprob (x : V) : law q {ω : Config V | HasInfiniteTrifurcation ω x} =
      law q {ω : Config V | HasInfiniteTrifurcation ω x₀} := by
    let g := -x₀ + x
    have hx : x₀ + g = x := by simp [g]
    rw [← hx]
    exact law_hasInfiniteTrifurcation_add_right q hq x₀ g
  rw [Finset.sum_congr rfl (fun x hx => hprob x)]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- In the translation-invariant `⊤` case the expected number of trifurcations
in every nonempty finite window is strictly positive. -/
theorem lintegral_trifurcationCount_pos_of_top [AddGroup V] [Countable V]
    (q : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, q s(x + g, y + g) = q s(x, y))
    (hp : ∀ {x y : V}, x ≠ y → 0 < q s(x, y) ∧ q s(x, y) < 1)
    (Λ : Finset V) (hΛ : Λ.Nonempty) (x₀ : V)
    (htop : ∀ᵐ ω ∂law q, giantCount ω = ⊤) :
    0 < ∫⁻ ω, (trifurcationCount Λ ω : ℝ≥0∞) ∂law q := by
  rw [lintegral_trifurcationCount_eq_card_mul q hq Λ x₀]
  apply ENNReal.mul_pos
  · exact_mod_cast (Finset.card_pos.mpr hΛ).ne'
  · exact (pos_hasInfiniteTrifurcation_of_top q hp x₀ htop).ne'

end PercLib.CriticalLRP.Uniqueness

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

open PercLib.Percolation.Bond
open PercLib.CriticalLRP
open PercLib.CriticalLRP.Uniqueness

/-- The actual arbitrary normalized critical source law has a
positive-probability fixed-centre trifurcation in the almost-sure `⊤` case.
Positive intensity supplies the genuine interior parameter of every non-loop
critical edge. -/
theorem pos_hasInfiniteTrifurcation_of_top (M : SourceModelData)
    (hβ : 0 < M.betaCrit) (x : M.V)
    (htop : ∀ᵐ ω ∂M.criticalLaw, giantCount ω = ⊤) :
    0 < M.criticalLaw {ω : Config M.V | HasInfiniteTrifurcation ω x} := by
  let q : Sym2 M.V → unitInterval :=
    bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit
  have hp : ∀ {y z : M.V}, y ≠ z → 0 < q s(y, z) ∧ q s(y, z) < 1 := by
    intro y z hyz
    exact PercLib.CriticalLRP.Uniqueness.SourceModelData.criticalProb_mem_Ioo_of_ne
      M hβ hyz
  change 0 < PercLib.Percolation.Bond.law q
    {ω : Config M.V | HasInfiniteTrifurcation ω x}
  exact PercLib.CriticalLRP.Uniqueness.pos_hasInfiniteTrifurcation_of_top q hp x htop


/-- Exact simultaneous finite-window trifurcation expectation at the actual
normalized source law. -/
theorem lintegral_trifurcationCount_eq_card_mul (M : SourceModelData)
    (Λ : Finset M.V) (x₀ : M.V) :
    (∫⁻ ω, (trifurcationCount Λ ω : ℝ≥0∞) ∂M.criticalLaw) =
      (Λ.card : ℝ≥0∞) *
        M.criticalLaw {ω : Config M.V | HasInfiniteTrifurcation ω x₀} := by
  let q : Sym2 M.V → unitInterval :=
    bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit
  have hq : ∀ x y g : M.V, q s(x + g, y + g) = q s(x, y) := by
    intro x y g
    exact bernoulliEdgeProb_shift (fun a e => M.kernel_shift a e)
      M.kernel_nonneg M.betaCrit g s(x, y)
  change (∫⁻ ω, (trifurcationCount Λ ω : ℝ≥0∞) ∂PercLib.Percolation.Bond.law q) = _
  exact PercLib.CriticalLRP.Uniqueness.lintegral_trifurcationCount_eq_card_mul
    q hq Λ x₀

/-- At positive critical intensity, the almost-sure `⊤` alternative forces a
strictly positive simultaneous expected trifurcation count in every nonempty
finite window of the actual source lattice. -/
theorem lintegral_trifurcationCount_pos_of_top (M : SourceModelData)
    (hβ : 0 < M.betaCrit) (Λ : Finset M.V) (hΛ : Λ.Nonempty) (x₀ : M.V)
    (htop : ∀ᵐ ω ∂M.criticalLaw, giantCount ω = ⊤) :
    0 < ∫⁻ ω, (trifurcationCount Λ ω : ℝ≥0∞) ∂M.criticalLaw := by
  let q : Sym2 M.V → unitInterval :=
    bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit
  have hq : ∀ x y g : M.V, q s(x + g, y + g) = q s(x, y) := by
    intro x y g
    exact bernoulliEdgeProb_shift (fun a e => M.kernel_shift a e)
      M.kernel_nonneg M.betaCrit g s(x, y)
  have hp : ∀ {y z : M.V}, y ≠ z → 0 < q s(y, z) ∧ q s(y, z) < 1 := by
    intro y z hyz
    exact PercLib.CriticalLRP.Uniqueness.SourceModelData.criticalProb_mem_Ioo_of_ne
      M hβ hyz
  change 0 < ∫⁻ ω, (trifurcationCount Λ ω : ℝ≥0∞)
    ∂PercLib.Percolation.Bond.law q
  exact PercLib.CriticalLRP.Uniqueness.lintegral_trifurcationCount_pos_of_top
    q hq hp Λ hΛ x₀ htop

end PercLib.CriticalLRP.Orchestration.SourceModelData

