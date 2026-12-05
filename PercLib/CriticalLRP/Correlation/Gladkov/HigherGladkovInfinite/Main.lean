/-
Native finite-to-infinite higher-Gladkov transport.
Original formalization for Ultramath `smx7w3hjd`, member `m4`.
-/

module

public import PercLib.CriticalLRP.Correlation.Gladkov.HigherGladkovInfinite.Basic
public import PercLib.CriticalLRP.Correlation.Gladkov.InfiniteAssembly
public import PercLib.CriticalLRP.Orchestration.Defs
public import Mathlib.Data.Set.FiniteExhaustion
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Higher Gladkov on the actual native product law

The finite-host theorem is first made loop-safe on every finite vertex type.
A measurable restriction identity then applies it to every finite window of an
arbitrary countable vertex type.  Only the left-hand joint probability needs a
limit: every window majorant is dominated by the fixed full majorant, so no
interchange of a limit with a sum, supremum, or infinite product is asserted.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.Higher

open MeasureTheory Set Filter PercLib.Probability
open PercLib.Percolation.Bond
open PercLib.CriticalLRP.Correlation.Gladkov
open PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
open scoped ENNReal BigOperators

noncomputable section

variable {V : Type*}

/-- A finite joint-connection event is measurable on a countable native bond space. -/
theorem measurableSet_jointConn_finite [Countable V] {A : Set V} (hA : A.Finite) :
    MeasurableSet (jointConn A) := by
  rw [show jointConn A = ⋂ x ∈ A, ⋂ y ∈ A, conn x y by
    ext ω
    simp [jointConn]]
  exact hA.measurableSet_biInter fun x _ =>
    hA.measurableSet_biInter fun y _ => measurableSet_conn x y

/-- Loop parameters do not affect finite joint-connection probabilities. -/
theorem law_jointConn_eq_of_offDiagonal [Countable V]
    (p q : Sym2 V → unitInterval)
    (hpq : ∀ e, ¬e.IsDiag → p e = q e) {A : Set V} (hA : A.Finite) :
    law p (jointConn A) = law q (jointConn A) := by
  apply law_event_eq_of_offDiagonal p q hpq (measurableSet_jointConn_finite hA)
  intro ω ω' h
  have hg : PercLib.Percolation.Bond.openGraph ω =
      PercLib.Percolation.Bond.openGraph ω' := by
    rw [← openGraph_sdiff_diagSet ω, h, openGraph_sdiff_diagSet]
  simp only [jointConn, Set.mem_ofPred_eq, mem_conn_iff, hg]

/-- Every native bond profile on a finite vertex type satisfies the general
higher-Gladkov estimate for every terminal set with at least three points. -/
theorem higherGladkov_sq_le_majorant_finite_native [Finite V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (A : Finset V) (root : V)
    (hroot : root ∈ A) (hcard : 3 ≤ A.card) :
    law p (jointConn (↑A : Set V)) ^ 2 ≤
      2 * ((A.card - 1 : ℕ) : ℝ≥0∞) ^ 2 *
        ((2 ^ (A.card - 2) - 1 : ℕ) : ℝ≥0∞) *
          higherGladkovMajorant p A root := by
  classical
  let _ := Fintype.ofFinite V
  let p₀ : Sym2 V → unitInterval := fun e => if e.IsDiag then 0 else p e
  have hoff : ∀ e, ¬e.IsDiag → p e = p₀ e := by
    intro e he
    simp [p₀, he]
  have hsupported : ∀ e, e ∉ (⊤ : SimpleGraph V).edgeSet → p₀ e = 0 := by
    intro e he
    rw [SimpleGraph.edgeSet_top] at he
    have hd : e.IsDiag := by
      simpa only [Set.mem_compl_iff, Sym2.mem_diagSet, not_not] using he
    simp [p₀, hd]
  have h := higherGladkov_sq_le_two_mul_card_sq_mul_pow_mul_majorant_native
    (⊤ : SimpleGraph V) p₀ A root hroot hcard hsupported
  have hjoint (B : Finset V) :
      law p (jointConn (↑B : Set V)) = law p₀ (jointConn (↑B : Set V)) :=
    law_jointConn_eq_of_offDiagonal p p₀ hoff B.finite_toSet
  have hmajor : higherGladkovMajorant p A root = higherGladkovMajorant p₀ A root := by
    unfold higherGladkovMajorant
    simp_rw [hjoint]
  rw [hjoint A, hmajor]
  exact h

/-- Internal joint connection implies joint connection in the full open graph. -/
theorem internalJointConn_subset_jointConn (S A : Set V) :
    internalJointConn S A ⊆ jointConn A := by
  intro ω hω x hxA y hyA
  obtain ⟨hx, hy, hxy⟩ := hω x hxA y hyA
  exact conn_of_localConn ω S ⟨x, hx⟩ ⟨y, hy⟩ hxy

/-- The finite-window law identity for arbitrary finite terminal sets in the
window.  This is the exact marginal of the original product law. -/
theorem law_internalJointConn_map_eq_restrict (p : Sym2 V → unitInterval)
    (S : Set V) [Finite S] (B : Finset S) :
    law p (internalJointConn S (↑(B.map (Function.Embedding.subtype S)) : Set V)) =
      law (p ∘ Sym2.map (Subtype.val : S → V)) (jointConn (↑B : Set S)) := by
  classical
  let ι : S ↪ V := Function.Embedding.subtype S
  have heq : internalJointConn S (↑(B.map ι) : Set V) =
      (fun ω : Config V => Sym2.map (Subtype.val : S → V) ⁻¹' ω) ⁻¹'
        jointConn (↑B : Set S) := by
    ext ω
    constructor
    · intro h x hxB y hyB
      have hx : (x : V) ∈ B.map ι := Finset.mem_map.mpr ⟨x, hxB, rfl⟩
      have hy : (y : V) ∈ B.map ι := Finset.mem_map.mpr ⟨y, hyB, rfl⟩
      obtain ⟨hxS, hyS, hxy⟩ := h (x : V) hx (y : V) hy
      change (PercLib.Percolation.Bond.openGraph
        (Sym2.map (Subtype.val : S → V) ⁻¹' ω)).Reachable x y
      rw [← openGraph_induce]
      simpa using hxy
    · intro h x hx y hy
      change x ∈ B.map ι at hx
      change y ∈ B.map ι at hy
      rw [Finset.mem_map] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      have hxy := h x' hx' y' hy'
      refine ⟨x'.property, y'.property, ?_⟩
      rw [openGraph_induce]
      change (PercLib.Percolation.Bond.openGraph
        (Sym2.map (Subtype.val : S → V) ⁻¹' ω)).Reachable x' y'
      exact hxy
  rw [heq]
  exact prodBernoulli_preimage_preimage p
    (Sym2.map.injective (Subtype.val_injective : Function.Injective
      (Subtype.val : S → V))) (measurableSet_jointConn_finite B.finite_toSet)

/-- Internal joint-connection events increase with the vertex window. -/
theorem monotone_internalJointConn {S : ℕ → Set V} (hS : Monotone S) (A : Set V) :
    Monotone (fun n => internalJointConn (S n) A) := by
  intro n m hnm ω hω x hxA y hyA
  obtain ⟨hx, hy, hxy⟩ := hω x hxA y hyA
  exact ⟨hS hnm hx, hS hnm hy,
    localConn_mono_domain ω (hS hnm) ⟨x, hx⟩ ⟨y, hy⟩ hxy⟩

/-- Finite intersections commute with unions along a directed family of
increasing approximating events.  This elementary set lemma is the only
finite-witness interchange used by the exhaustion argument. -/
theorem iInter_finset_eq_iUnion_iInter_of_monotone {α ι : Type*}
    (s : Finset ι) (E : ι → Set α) (L : ℕ → ι → Set α)
    (hmono : ∀ i, Monotone fun n => L n i)
    (hE : ∀ i ∈ s, E i = ⋃ n, L n i) :
    (⋂ i ∈ s, E i) = ⋃ n, ⋂ i ∈ s, L n i := by
  classical
  ext x
  simp only [Set.mem_iInter, Set.mem_iUnion]
  constructor
  · intro h
    have hi : ∀ i, ∃ n : ℕ, i ∈ s → x ∈ L n i := by
      intro i
      by_cases his : i ∈ s
      · have hx := h i his
        rw [hE i his] at hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun hmem => (his hmem).elim⟩
    choose f hf using hi
    refine ⟨∑ j ∈ s, f j, fun i hi => ?_⟩
    have hfi : f i ≤ ∑ j ∈ s, f j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) hi
    exact hmono i hfi (hf i hi)
  · rintro ⟨n, hn⟩ i hi
    rw [hE i hi]
    exact Set.mem_iUnion.mpr ⟨n, hn i hi⟩

/-- Every finite joint connection is exhausted by its internal-window events. -/
theorem jointConn_eq_iUnion_internalJointConn {S : ℕ → Set V}
    (hS : Monotone S) (hcover : ∀ v, ∃ n, v ∈ S n) (A : Finset V) :
    jointConn (↑A : Set V) = ⋃ n, internalJointConn (S n) (↑A : Set V) := by
  have h := iInter_finset_eq_iUnion_iInter_of_monotone
    (A ×ˢ A) (fun p : V × V => conn p.1 p.2)
    (fun n p => {ω : Config V | ∃ hx : p.1 ∈ S n, ∃ hy : p.2 ∈ S n,
      ((PercLib.Percolation.Bond.openGraph ω).induce (S n)).Reachable
        ⟨p.1, hx⟩ ⟨p.2, hy⟩})
    (fun p => monotone_localConn hS p.1 p.2)
    (fun p _ => conn_eq_iUnion_localConn hS hcover p.1 p.2)
  ext ω
  have hω := Set.ext_iff.mp h ω
  simp only [Set.mem_iInter, Set.mem_iUnion, Finset.mem_product, Prod.forall,
    Set.mem_ofPred_eq] at hω
  simp only [jointConn, internalJointConn, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro hj
    obtain ⟨n, hn⟩ := hω.mp (fun a b hab => hj a hab.1 b hab.2)
    exact ⟨n, fun a ha b hb => hn a b ⟨ha, hb⟩⟩
  · rintro ⟨n, hn⟩
    have hj := hω.mpr ⟨n, fun a b hab => hn a hab.1 b hab.2⟩
    exact fun a ha b hb => hj a b ⟨ha, hb⟩

/-- Native finite joint-connection probabilities converge along every
increasing vertex exhaustion.  The proof uses continuity of measures below. -/
theorem tendsto_internalJointConn_probability (p : Sym2 V → unitInterval)
    {S : ℕ → Set V} (hS : Monotone S) (hcover : ∀ v, ∃ n, v ∈ S n) (A : Finset V) :
    Tendsto (fun n => law p (internalJointConn (S n) (↑A : Set V))) atTop
      (nhds (law p (jointConn (↑A : Set V)))) := by
  have h := tendsto_measure_iUnion_atTop
    (μ := law p) (monotone_internalJointConn hS (↑A : Set V))
  simpa only [← jointConn_eq_iUnion_internalJointConn hS hcover A,
    Function.comp_def] using h

/-- A restricted finite-set connection probability is bounded by the
corresponding full connection probability. -/
theorem law_restrict_jointConn_le (p : Sym2 V → unitInterval)
    (S : Set V) [Finite S] (B : Finset S) :
    law (p ∘ Sym2.map (Subtype.val : S → V)) (jointConn (↑B : Set S)) ≤
      law p (jointConn (↑(B.map (Function.Embedding.subtype S)) : Set V)) := by
  rw [← law_internalJointConn_map_eq_restrict p S B]
  exact measure_mono (internalJointConn_subset_jointConn S _)

/-- The restricted higher-Gladkov majorant is dominated, term by term, by the
majorant for the mapped terminals under the original native law. -/
theorem higherGladkovMajorant_restrict_le [DecidableEq V]
    (p : Sym2 V → unitInterval) (S : Set V) [Finite S]
    (A : Finset S) (root : S) :
    higherGladkovMajorant (p ∘ Sym2.map (Subtype.val : S → V)) A root ≤
      higherGladkovMajorant p (A.map (Function.Embedding.subtype S))
        ((Function.Embedding.subtype S) root) := by
  classical
  let ι : S ↪ V := Function.Embedding.subtype S
  let q : Sym2 S → unitInterval := p ∘ Sym2.map (Subtype.val : S → V)
  apply Finset.sup_le
  intro missing hmissing
  apply Finset.sup_le
  intro T hT
  have hmissingV : ι missing ∈ (A.map ι).erase (ι root) := by
    rw [← Finset.map_erase]
    exact Finset.mem_map.mpr ⟨missing, hmissing, rfl⟩
  have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hT).1
  have hTV : T.map ι ∈ (((A.map ι).erase (ι root)).erase (ι missing)).powerset.erase ∅ := by
    apply Finset.mem_erase.mpr
    constructor
    · intro hempty
      obtain ⟨t, ht⟩ := hTne
      have ht0 : ι t ∈ (∅ : Finset V) := by
        rw [← hempty]
        exact Finset.mem_map.mpr ⟨t, ht, rfl⟩
      simp at ht0
    · apply Finset.mem_powerset.mpr
      intro v hv
      obtain ⟨t, htT, rfl⟩ := Finset.mem_map.mp hv
      have htB : t ∈ (A.erase root).erase missing :=
        (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)) htT
      rw [← Finset.map_erase, ← Finset.map_erase]
      exact Finset.mem_map.mpr ⟨t, htB, rfl⟩
  have hmono (B : Finset S) :
      law q (jointConn (↑B : Set S)) ≤
        law p (jointConn (↑(B.map ι) : Set V)) := by
    exact law_restrict_jointConn_le p S B
  calc
    law q (jointConn (↑(A.erase missing) : Set S)) *
        (law q (jointConn (↑(insert missing T) : Set S)) *
          law q (jointConn (↑(A \ T) : Set S))) ≤
      law p (jointConn (↑((A.erase missing).map ι) : Set V)) *
        (law p (jointConn (↑((insert missing T).map ι) : Set V)) *
          law p (jointConn (↑((A \ T).map ι) : Set V))) := by
      gcongr <;> exact hmono _
    _ ≤ higherGladkovMajorant p (A.map ι) (ι root) := by
      simpa only [Finset.map_erase, Finset.map_insert, Finset.map_sdiff] using
        weighted_split_le_higherGladkovMajorant p (A.map ι) (ι root)
          (ι missing) hmissingV (T.map ι) hTV

/-- The general higher-Gladkov estimate on a finite internal window, stated
entirely in probabilities of the original ambient native law. -/
theorem higherGladkov_sq_le_majorant_window [DecidableEq V]
    (p : Sym2 V → unitInterval) (S : Set V) [Finite S]
    (A : Finset S) (root : S) (hroot : root ∈ A) (hcard : 3 ≤ A.card) :
    law p (internalJointConn S (↑(A.map (Function.Embedding.subtype S)) : Set V)) ^ 2 ≤
      2 * (((A.map (Function.Embedding.subtype S)).card - 1 : ℕ) : ℝ≥0∞) ^ 2 *
        ((2 ^ ((A.map (Function.Embedding.subtype S)).card - 2) - 1 : ℕ) : ℝ≥0∞) *
          higherGladkovMajorant p (A.map (Function.Embedding.subtype S))
            ((Function.Embedding.subtype S) root) := by
  classical
  let ι : S ↪ V := Function.Embedding.subtype S
  let q : Sym2 S → unitInterval := p ∘ Sym2.map (Subtype.val : S → V)
  rw [law_internalJointConn_map_eq_restrict]
  calc
    law q (jointConn (↑A : Set S)) ^ 2 ≤
        2 * ((A.card - 1 : ℕ) : ℝ≥0∞) ^ 2 *
          ((2 ^ (A.card - 2) - 1 : ℕ) : ℝ≥0∞) * higherGladkovMajorant q A root :=
      higherGladkov_sq_le_majorant_finite_native q A root hroot hcard
    _ ≤ 2 * (((A.map ι).card - 1 : ℕ) : ℝ≥0∞) ^ 2 *
        ((2 ^ ((A.map ι).card - 2) - 1 : ℕ) : ℝ≥0∞) *
          higherGladkovMajorant p (A.map ι) (ι root) := by
      rw [Finset.card_map]
      gcongr
      exact higherGladkovMajorant_restrict_le p S A root

/-- Finite-to-infinite transport of higher Gladkov along an arbitrary increasing
finite vertex exhaustion of the actual native product law. -/
theorem higherGladkov_sq_le_majorant_of_finite_exhaustion [DecidableEq V]
    (p : Sym2 V → unitInterval) {S : ℕ → Set V}
    (hS : Monotone S) (hfin : ∀ n, (S n).Finite) (hcover : ∀ v, ∃ n, v ∈ S n)
    (A : Finset V) (root : V) (hroot : root ∈ A) (hcard : 3 ≤ A.card) :
    law p (jointConn (↑A : Set V)) ^ 2 ≤
      2 * ((A.card - 1 : ℕ) : ℝ≥0∞) ^ 2 *
        ((2 ^ (A.card - 2) - 1 : ℕ) : ℝ≥0∞) * higherGladkovMajorant p A root := by
  classical
  have hwindow : ∀ n, law p (internalJointConn (S n) (↑A : Set V)) ^ 2 ≤
      2 * ((A.card - 1 : ℕ) : ℝ≥0∞) ^ 2 *
        ((2 ^ (A.card - 2) - 1 : ℕ) : ℝ≥0∞) * higherGladkovMajorant p A root := by
    intro n
    let _ := (hfin n).fintype
    by_cases hAS : (↑A : Set V) ⊆ S n
    · let A' : Finset (S n) := A.subtype (fun x => x ∈ S n)
      let root' : S n := ⟨root, hAS hroot⟩
      have hroot' : root' ∈ A' := by
        exact Finset.mem_subtype.mpr hroot
      have hcard' : 3 ≤ A'.card := by
        have heq : A'.card = A.card := by
          simp only [A', Finset.card_subtype]
          rw [Finset.filter_eq_self.mpr (fun x hx => hAS hx)]
        simpa only [heq] using hcard
      have hmap : A'.map (Function.Embedding.subtype (S n)) = A := by
        ext x
        constructor
        · intro hx
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
          exact (Finset.mem_subtype (p := fun x => x ∈ S n) (s := A)).mp ha
        · intro hx
          exact Finset.mem_map.mpr
            ⟨⟨x, hAS hx⟩, Finset.mem_subtype.mpr hx, rfl⟩
      have hw := higherGladkov_sq_le_majorant_window p (S n) A' root' hroot' hcard'
      have hrootmap : (Function.Embedding.subtype (S n)) root' = root := rfl
      simpa only [hmap, hrootmap] using hw
    · have hempty : internalJointConn (S n) (↑A : Set V) = ∅ := by
        ext ω
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hω
        apply hAS
        intro x hxA
        obtain ⟨hxS, _, _⟩ := hω x hxA x hxA
        exact hxS
      rw [hempty]
      simp
  have ht := tendsto_internalJointConn_probability p hS hcover A
  exact le_of_tendsto_of_tendsto (ENNReal.Tendsto.pow ht) tendsto_const_nhds
    (Eventually.of_forall hwindow)

/-- The general higher-Gladkov estimate for every countable native bond profile. -/
theorem higherGladkov_sq_le_majorant_countable_native [Countable V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (A : Finset V) (root : V)
    (hroot : root ∈ A) (hcard : 3 ≤ A.card) :
    law p (jointConn (↑A : Set V)) ^ 2 ≤
      2 * ((A.card - 1 : ℕ) : ℝ≥0∞) ^ 2 *
        ((2 ^ (A.card - 2) - 1 : ℕ) : ℝ≥0∞) * higherGladkovMajorant p A root := by
  let K : Set.FiniteExhaustion (Set.univ : Set V) := Set.countable_univ.finiteExhaustion
  apply higherGladkov_sq_le_majorant_of_finite_exhaustion p (S := K)
    (fun _ _ h => K.mono h) (fun n => K.finite n) _ A root hroot hcard
  intro v
  have hv : v ∈ ⋃ n, K n := by
    rw [K.iUnion_eq]
    exact Set.mem_univ v
  exact Set.mem_iUnion.mp hv

/-- Four-terminal native higher Gladkov with the sharper finite-assembly
constant `54`. -/
theorem higherGladkov_four_sq_le_54_majorant_countable_native
    [Countable V] [DecidableEq V] (p : Sym2 V → unitInterval)
    (A : Finset V) (root : V) (hroot : root ∈ A) (hcard : A.card = 4) :
    law p (jointConn (↑A : Set V)) ^ 2 ≤ 54 * higherGladkovMajorant p A root := by
  have h := higherGladkov_sq_le_majorant_countable_native p A root hroot (by omega)
  norm_num [hcard] at h ⊢
  exact h

/-- Four-terminal native higher Gladkov with every ordered three-nonempty-block
partition retained. -/
theorem higherGladkov_four_sq_le_54_threePartitionMajorant_countable_native
    [Countable V] [DecidableEq V] (p : Sym2 V → unitInterval)
    (A : Finset V) (root : V) (hroot : root ∈ A) (hcard : A.card = 4) :
    law p (jointConn (↑A : Set V)) ^ 2 ≤ 54 * threePartitionMajorant p A := by
  calc
    law p (jointConn (↑A : Set V)) ^ 2 ≤ 54 * higherGladkovMajorant p A root :=
      higherGladkov_four_sq_le_54_majorant_countable_native p A root hroot hcard
    _ ≤ 54 * threePartitionMajorant p A := by
      exact mul_le_mul (le_refl _)
        (higherGladkovMajorant_le_threePartitionMajorant p A root hroot) bot_le bot_le

/-- The four-terminal, full-partition estimate on the source model's actual
cutoff law, at every cutoff radius and critical intensity. -/
theorem SourceModelData_higherGladkov_four_sq_le_54_threePartitionMajorant_cutLaw
    (M : PercLib.CriticalLRP.Orchestration.SourceModelData)
    (r : ℝ) (A : Finset M.V) (root : M.V)
    (hroot : root ∈ A) (hcard : A.card = 4) :
    M.cutLaw r (jointConn (↑A : Set M.V)) ^ 2 ≤
      54 * threePartitionMajorant
        (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit) A := by
  exact higherGladkov_four_sq_le_54_threePartitionMajorant_countable_native
    (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)
    A root hroot hcard

end

end PercLib.CriticalLRP.Correlation.Gladkov.Higher
