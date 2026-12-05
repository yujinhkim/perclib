module
public import PercLib.CriticalLRP.Uniqueness.Count
public import PercLib.CriticalLRP.MomentMonotonicity.StrictCutoffEpsilon
public import PercLib.CriticalLRP.Analysis.KernelPower.Model
public import PercLib.CriticalLRP.Analysis.VolumeTailLatticePositivity

/-!
# B — finite multiplicities in the infinite-cluster trichotomy

Insertion tolerance and the deterministic giant-count merger exclude every
finite number of infinite clusters greater than one.  The `⊤` case is not
addressed here: no assertion of uniqueness or tail decay is made.
-/

open MeasureTheory Set PercLib.Probability
open scoped ENNReal NNReal

set_option autoImplicit false
set_option linter.hashCommand false

noncomputable section

@[expose] public section

namespace PercLib.CriticalLRP.Uniqueness

open PercLib.Percolation.Bond

variable {V : Type*} [Countable V]

/-- The two-root separation event is measurable. -/
lemma measurableSet_separated (x y : V) :
    MeasurableSet {ω : Config V | Separated ω x y} := by
  have hset : {ω : Config V | Separated ω x y} =
      {ω | (cluster ω x).Infinite} ∩
        ({ω | (cluster ω y).Infinite} ∩ (conn x y)ᶜ) := rfl
  rw [hset]
  exact (measurableSet_cluster_infinite x).inter
    ((measurableSet_cluster_infinite y).inter (measurableSet_conn x y).compl)

omit [Countable V] in
/-- Separated roots are distinct. -/
lemma Separated.ne {ω : Config V} {x y : V} (h : Separated ω x y) : x ≠ y := by
  intro hxy
  subst y
  exact h.2.2 (by rw [conn_self]; trivial)

/-- If the giant count is a fixed natural `n`, insertion tolerance forces
`n = 0` or `n = 1`.  A positive-probability fixed pair of separated roots is
selected by countable exhaustion; forcing their direct edge open then invokes
the actual finite-merger cardinality estimate. -/
theorem giantCount_nat_eq_zero_or_one_of_const
    (q : Sym2 V → unitInterval)
    (hp : ∀ {x y : V}, x ≠ y → 0 < q s(x, y) ∧ q s(x, y) < 1)
    (n : ℕ) (hc : ∀ᵐ ω ∂law q, giantCount ω = (n : ℕ∞)) :
    n = 0 ∨ n = 1 := by
  classical
  by_contra hn
  have hn2 : 2 ≤ n := by omega
  let A : Set (Config V) := {ω | giantCount ω = (n : ℕ∞)}
  have hAone : law q A = 1 := by
    change law q {ω | giantCount ω = (n : ℕ∞)} = 1
    simpa using (ae_mem_iff_measure_eq
      (measurableSet_giantCount_eq (n : ℕ∞)).nullMeasurableSet).mp hc
  have hcover : A ⊆ ⋃ x : V, ⋃ y : V,
      (A ∩ {ω : Config V | Separated ω x y}) := by
    intro ω hω
    have htwo : (2 : ℕ∞) ≤ giantCount ω := by
      rw [show giantCount ω = (n : ℕ∞) from hω]
      exact_mod_cast hn2
    obtain ⟨f, hinf, hsep⟩ := (hasManyGiants_iff ω 2).mp htwo
    refine Set.mem_iUnion.mpr ⟨f 0, Set.mem_iUnion.mpr ⟨f 1, ?_⟩⟩
    refine ⟨hω, hinf 0, hinf 1, ?_⟩
    exact hsep 0 1 (by decide)
  obtain ⟨x, y, hxypos⟩ : ∃ x y : V,
      0 < law q (A ∩ {ω : Config V | Separated ω x y}) := by
    by_contra h
    push Not at h
    have hz (x y : V) : law q (A ∩ {ω : Config V | Separated ω x y}) = 0 :=
      le_antisymm (h x y) bot_le
    have hUnull : law q (⋃ x : V, ⋃ y : V,
        (A ∩ {ω : Config V | Separated ω x y})) = 0 :=
      measure_iUnion_null fun x => measure_iUnion_null fun y => hz x y
    have hAnull : law q A = 0 := measure_mono_null hcover hUnull
    rw [hAone] at hAnull
    exact one_ne_zero hAnull
  have hxy : x ≠ y := by
    intro h
    subst y
    have hem : A ∩ {ω : Config V | Separated ω x x} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro _ hsep
      exact hsep.ne rfl
    rw [hem] at hxypos
    simp at hxypos
  have hAmeas : MeasurableSet (A ∩ {ω : Config V | Separated ω x y}) :=
    (measurableSet_giantCount_eq (n : ℕ∞)).inter (measurableSet_separated x y)
  have hBpos : 0 < law q {ω : Config V | giantCount ω + 1 ≤ (n : ℕ∞)} := by
    change 0 < prodBernoulli q {ω : Config V | giantCount ω + 1 ≤ (n : ℕ∞)}
    refine prodBernoulli_pos_of_forall_open_of_witness q {s(x, y)}
      hAmeas hxypos (fun i hi => ?_) ?_
    · rw [Finset.mem_singleton] at hi
      subst i
      exact hp hxy
    · intro η ω hη hout hF
      have hxη : (cluster η x).Infinite := hη.2.1
      have hyη : (cluster η y).Infinite := hη.2.2.1
      have hsepη : η ∉ conn x y := hη.2.2.2
      have heω : s(x, y) ∈ ω := hF (by simp)
      have heη : s(x, y) ∉ η := fun he => hsepη (mem_conn_of_mem hxy he)
      have hω : ω = insert s(x, y) η := by
        ext i
        by_cases hi : i = s(x, y)
        · subst i
          simp only [Set.mem_insert_iff, true_or, iff_true]
          exact heω
        · have hiF : i ∉ (({s(x, y)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
            simpa using hi
          have houti := Set.ext_iff.mp hout i
          simp only [Set.mem_sdiff, hiF, not_false_eq_true, and_true] at houti
          simp only [Set.mem_insert_iff, hi, false_or]
          exact houti.symm
      have hsub : η ⊆ ω := by
        rw [hω]
        exact Set.subset_insert _ _
      have hfin : (ω \ η).Finite := by
        apply (Set.finite_singleton s(x, y)).subset
        intro i hi
        rw [hω] at hi
        have hiη : i ∉ η := hi.2
        have hiins : i ∈ insert s(x, y) η := hi.1
        exact (Set.mem_insert_iff.mp hiins).resolve_right hiη
      have hjoin : ω ∈ conn x y := mem_conn_of_mem hxy heω
      have hdrop := giantCount_add_one_le_of_merged hsub hfin hxη hyη hsepη hjoin
      change giantCount ω + 1 ≤ (n : ℕ∞)
      exact hdrop.trans_eq hη.1
  have hBnull : law q {ω : Config V | giantCount ω + 1 ≤ (n : ℕ∞)} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hc] with ω hω hB
    change giantCount ω + 1 ≤ (n : ℕ∞) at hB
    rw [hω] at hB
    have hn' : n + 1 ≤ n := ENat.natCast_le_natCast.mp (by simpa using hB)
    omega
  exact (ne_of_gt hBpos) hBnull

/-- A constant extended-natural giant count is zero, one, or infinity. -/
theorem giantCount_eq_zero_or_one_or_top_of_const
    (q : Sym2 V → unitInterval)
    (hp : ∀ {x y : V}, x ≠ y → 0 < q s(x, y) ∧ q s(x, y) < 1)
    {c : ℕ∞} (hc : ∀ᵐ ω ∂law q, giantCount ω = c) :
    c = 0 ∨ c = 1 ∨ c = ⊤ := by
  cases c with
  | top => exact Or.inr (Or.inr rfl)
  | coe n =>
      rcases giantCount_nat_eq_zero_or_one_of_const q hp n hc with hn | hn
      · subst n
        exact Or.inl rfl
      · subst n
        exact Or.inr (Or.inl rfl)

/-- Newman–Schulman trichotomy for a translation-invariant, insertion-tolerant
independent bond law.  This theorem deliberately leaves the infinite-count
alternative open. -/
theorem ae_giantCount_trichotomy
    {G : Type*} [AddGroup G] [Infinite G] [Countable G]
    (q : Sym2 G → unitInterval)
    (hq : ∀ x y g : G, q s(x + g, y + g) = q s(x, y))
    (hp : ∀ {x y : G}, x ≠ y → 0 < q s(x, y) ∧ q s(x, y) < 1) :
    ∃ c : ℕ∞, (∀ᵐ ω ∂law q, giantCount ω = c) ∧
      (c = 0 ∨ c = 1 ∨ c = ⊤) := by
  obtain ⟨c, hc⟩ := ae_eq_const_of_translation_invariant q hq
    measurable_giantCount (fun g ω => giantCount_image (Equiv.addRight g) ω)
  exact ⟨c, hc, giantCount_eq_zero_or_one_or_top_of_const q hp hc⟩

end PercLib.CriticalLRP.Uniqueness

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

open PercLib.Percolation.Bond
open PercLib.CriticalLRP PercLib.CriticalLRP.Uniqueness

/-- The actual arbitrary normalized critical source law has giant count zero,
one, or infinity almost surely.  The positive-intensity branch uses every
source edge's genuine interior Bernoulli parameter; the zero branch is computed
at the empty configuration. -/
theorem ae_giantCount_trichotomy (M : SourceModelData) :
    ∃ c : ℕ∞, (∀ᵐ ω ∂M.criticalLaw, giantCount ω = c) ∧
      (c = 0 ∨ c = 1 ∨ c = ⊤) := by
  rcases eq_zero_or_pos M.betaCrit with hβ | hβ
  · refine ⟨0, ?_, Or.inl rfl⟩
    have hg : giants (∅ : Config M.V) = ∅ := by
      ext C
      simp only [giants, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hinf, x, rfl⟩
      have hs : ({x} : Set M.V).Infinite := by
        simpa only [cluster_empty] using hinf
      exact hs (Set.finite_singleton x)
    rw [SourceModelData.criticalLaw, SourceModelData.law, hβ,
      longRangeMeasure_zero]
    simp [giantCount, hg]
  · let _ : Infinite M.V := Infinite.of_injective
      (fun z : ℤ => fun _ : Fin M.d => z) (by
        intro a b hab
        exact congrFun hab ⟨0, M.hd⟩)
    let q : Sym2 M.V → unitInterval :=
      bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit
    have hq : ∀ x y g : M.V, q s(x + g, y + g) = q s(x, y) := by
      intro x y g
      exact bernoulliEdgeProb_shift (fun a e => M.kernel_shift a e)
        M.kernel_nonneg M.betaCrit g s(x, y)
    have hp : ∀ {x y : M.V}, x ≠ y → 0 < q s(x, y) ∧ q s(x, y) < 1 := by
      intro x y hxy
      constructor
      · rw [← Subtype.coe_lt_coe]
        change 0 < (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit s(x, y) : ℝ)
        apply bernoulliEdgeProb_pos M.kernel_nonneg hβ
        rw [SourceModelData.kernel, radialSym_mk, ite_eq_right hxy]
        exact M.K_pos (M.S.dist_pos hxy)
      · exact bernoulliEdgeProb_lt_one M.kernel_nonneg M.betaCrit _
    exact PercLib.CriticalLRP.Uniqueness.ae_giantCount_trichotomy q hq hp

end PercLib.CriticalLRP.Orchestration.SourceModelData

#print axioms PercLib.CriticalLRP.Uniqueness.giantCount_nat_eq_zero_or_one_of_const
#print axioms PercLib.CriticalLRP.Uniqueness.giantCount_eq_zero_or_one_or_top_of_const
#print axioms PercLib.CriticalLRP.Uniqueness.ae_giantCount_trichotomy
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.ae_giantCount_trichotomy
