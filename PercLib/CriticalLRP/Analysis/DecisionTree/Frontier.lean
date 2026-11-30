/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Migration from accepted Ultramath candidate `smx2xm106/m4`, independently rebuilt by the
coordinator. Only production imports, module visibility, and namespace collision repairs were
changed; the candidate proofs are preserved.
-/
module

public import PercLib.CriticalLRP.Analysis.DecisionTree.StreamLaw
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.TailAssembly

/-! # Finite decision-tree frontiers and finite-support event data processing

At finite depth a general decision tree has genuinely finite transcript support, including
halted histories. These atoms underlie exact canonical prefix masses and event data processing.
No depth-k entropy-bound, source-orientation KL budget, cluster-event computation, or tail result
follows from this package.
-/


set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
-- `frontier` carries a `DecidableEq` instance that many of the statements below do not mention;
-- the long `longRangeMeasure` statements are kept on one line for readability.
set_option linter.unusedDecidableInType false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LRP
namespace Tree
namespace Audit

/-! ## The finite frontier of possible transcripts at depth `k`

The decision tree `T` queries at most one edge per step and branches only on the revealed bit, so
after `k` steps the transcript takes at most `2 ^ (k+1) - 1` values.  `frontier T k` is that finite
value set: every history in it either has length exactly `k`, or has already halted. -/

variable {E : Type*} [DecidableEq E]

/-- `transcript` is the `transcriptFrom` started from the empty prefix. -/
theorem transcript_eq_transcriptFrom_audit (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    transcript T u k = transcriptFrom T u [] k := rfl

/-- The finite set of possible transcripts at depth `k`. -/
noncomputable def frontier (T : DecisionTree E) : ℕ → Finset (List (E × Bool))
  | 0 => {[]}
  | k + 1 =>
      (frontier T k).biUnion fun z =>
        match T.step z with
        | none => {z}
        | some e => {(z ++ [(e, true)]), (z ++ [(e, false)])}

theorem frontier_succ_eq (T : DecisionTree E) (k : ℕ) :
    frontier T (k + 1) =
      (frontier T k).biUnion fun z =>
        match T.step z with
        | none => {z}
        | some e => {(z ++ [(e, true)]), (z ++ [(e, false)])} := rfl

@[simp] theorem frontier_zero (T : DecisionTree E) : frontier T 0 = {[]} := rfl

theorem mem_frontier_zero {T : DecisionTree E} {y : List (E × Bool)} :
    y ∈ frontier T 0 ↔ y = [] := by
  rw [frontier_zero]; simp

/-- Membership in the successor frontier. -/
theorem mem_frontier_succ {T : DecisionTree E} {k : ℕ} {y : List (E × Bool)} :
    y ∈ frontier T (k + 1) ↔ ∃ z ∈ frontier T k,
      (T.step z = none ∧ y = z) ∨
      (∃ e : E, T.step z = some e ∧ (y = z ++ [(e, true)] ∨ y = z ++ [(e, false)])) := by
  constructor
  · intro hy
    rw [frontier_succ_eq, Finset.mem_biUnion] at hy
    obtain ⟨z, hz, hy⟩ := hy
    by_cases h0 : T.step z = none
    · exact ⟨z, hz, Or.inl ⟨h0, by simpa [h0] using hy⟩⟩
    · obtain ⟨e, he⟩ := Option.ne_none_iff_exists' (o := T.step z).mp h0
      exact ⟨z, hz, Or.inr ⟨e, he, by simpa [he] using hy⟩⟩
  · rintro ⟨z, hz, hcase⟩
    rw [frontier_succ_eq, Finset.mem_biUnion]
    refine ⟨z, hz, ?_⟩
    rcases hcase with ⟨hs, rfl⟩ | ⟨e, hs, hy⟩
    · rw [hs]; simp
    · rw [hs]; simpa using hy

/-- A halted history stays in the frontier at every later depth. -/
theorem mem_frontier_succ_of_halt {T : DecisionTree E} {k : ℕ} {z : List (E × Bool)}
    (hz : z ∈ frontier T k) (hs : T.step z = none) : z ∈ frontier T (k + 1) :=
  mem_frontier_succ.2 ⟨z, hz, Or.inl ⟨hs, rfl⟩⟩

/-- An extended history is in the next frontier. -/
theorem mem_frontier_succ_of_step {T : DecisionTree E} {k : ℕ} {z : List (E × Bool)}
    (hz : z ∈ frontier T k) {e : E} (he : T.step z = some e) (b : Bool) :
    z ++ [(e, b)] ∈ frontier T (k + 1) :=
  mem_frontier_succ.2 ⟨z, hz, Or.inr ⟨e, he, by cases b <;> simp⟩⟩

/-- The actual transcript at depth `k` always lies in the frontier. -/
theorem transcript_mem_frontier (T : DecisionTree E) (u : E → Bool) :
    ∀ k, transcript T u k ∈ frontier T k
  | 0 => mem_frontier_zero.2 rfl
  | k + 1 => by
      have ih : transcriptFrom T u [] k ∈ frontier T k := transcript_mem_frontier T u k
      rw [show transcript T u (k + 1) = transcriptFrom T u [] (k + 1) from rfl,
        transcriptFrom_succ]
      rcases hs : T.step (transcriptFrom T u [] k) with _ | e
      · exact mem_frontier_succ_of_halt ih hs
      · exact mem_frontier_succ_of_step ih hs (u e)

/-- **Frontier invariant**: a possible transcript at depth `k` has length at most `k`, and either
has reached depth `k` or has halted. -/
theorem frontier_inv {T : DecisionTree E} {k : ℕ} {y : List (E × Bool)}
    (hy : y ∈ frontier T k) : y.length ≤ k ∧ (y.length = k ∨ T.step y = none) := by
  induction k generalizing y with
  | zero =>
      rw [mem_frontier_zero] at hy
      subst hy
      exact ⟨Nat.le_refl 0, Or.inl rfl⟩
  | succ k ih =>
      obtain ⟨z, hz, hcase⟩ := mem_frontier_succ.1 hy
      obtain ⟨h1, h2⟩ := ih hz
      rcases hcase with ⟨hzn, rfl⟩ | ⟨e, hs, hy'⟩
      · exact ⟨by omega, Or.inr hzn⟩
      · have hzk : z.length = k := by
          rcases h2 with h2 | h2
          · exact h2
          · exact absurd h2 (by rw [hs]; simp)
        rcases hy' with rfl | rfl
        · refine ⟨?_, Or.inl ?_⟩ <;>
            simp only [List.length_append, List.length_singleton] <;> omega
        · refine ⟨?_, Or.inl ?_⟩ <;>
            simp only [List.length_append, List.length_singleton] <;> omega

/-- Every element of the frontier is a lawful history. -/
theorem frontier_lawful {T : DecisionTree E} {k : ℕ} {y : List (E × Bool)}
    (hy : y ∈ frontier T k) : Lawful T y := by
  induction k generalizing y with
  | zero =>
      rw [mem_frontier_zero] at hy
      subst hy
      exact lawfulFrom_nil T []
  | succ k ih =>
      obtain ⟨z, hz, h | ⟨e, hs, h⟩⟩ := mem_frontier_succ.1 hy
      · obtain ⟨-, rfl⟩ := h
        exact ih hz
      · rcases h with rfl | rfl
        · exact (lawfulFrom_append_one T [] z (e, true)).2
            ⟨ih hz, by rw [List.nil_append]; exact hs⟩
        · exact (lawfulFrom_append_one T [] z (e, false)).2
            ⟨ih hz, by rw [List.nil_append]; exact hs⟩

theorem frontier_length_le {T : DecisionTree E} {k : ℕ} {y : List (E × Bool)}
    (hy : y ∈ frontier T k) : y.length ≤ k :=
  (frontier_inv hy).1

theorem frontier_length_eq_or_halt {T : DecisionTree E} {k : ℕ} {y : List (E × Bool)}
    (hy : y ∈ frontier T k) : y.length = k ∨ T.step y = none :=
  (frontier_inv hy).2

theorem frontier_halt_of_lt {T : DecisionTree E} {k : ℕ} {y : List (E × Bool)}
    (hy : y ∈ frontier T k) (hk : y.length < k) : T.step y = none := by
  rcases frontier_length_eq_or_halt hy with h | h
  · omega
  · exact h


/-! ## The depth-`k` transcript fibres on the canonical configuration space -/

section Fibres

variable {V : Type*} [Countable V] [DecidableEq V]

/-- The depth-`k` transcript fibre of the tree `T`. -/
def atom (T : DecisionTree (Sym2 V)) (k : ℕ) (y : List (Sym2 V × Bool)) :
    Set (PercLib.CriticalLRP.Config V) :=
  {ω | transcript T (LRP.Window.bitOf ω) k = y}

/-- Each depth-`k` fibre is measurable. -/
theorem measurableSet_atom (T : DecisionTree (Sym2 V)) (k : ℕ) (y : List (Sym2 V × Bool)) :
    MeasurableSet (atom T k y) :=
  LRP.Window.measurableSet_transcript T k y

/-- Distinct fibres are disjoint. -/
theorem atom_disjoint {T : DecisionTree (Sym2 V)} {k : ℕ} {y y' : List (Sym2 V × Bool)}
    (h : y ≠ y') : Disjoint (atom T k y) (atom T k y') := by
  refine Set.disjoint_left.2 fun ω h1 h2 => ?_
  simp only [atom, Set.mem_ofPred_eq] at h1 h2
  exact h (h1.symm.trans h2)

/-- The fibres at depth `k` cover the whole space. -/
theorem iUnion_atom (T : DecisionTree (Sym2 V)) (k : ℕ) :
    (⋃ y : List (Sym2 V × Bool), atom T k y) = univ := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨transcript T (LRP.Window.bitOf ω) k, rfl⟩

/-- A transcript whose length is below the time index was already frozen at its own length. -/
theorem transcript_eq_of_le {T : DecisionTree E} (u : E → Bool) {m k : ℕ} (hm : m ≤ k)
    {y : List (E × Bool)} (h : transcript T u k = y) (hlen : y.length = m) :
    transcript T u m = y := by
  rcases lt_or_eq_of_le hm with hlt | heq
  · have hlenk : (transcript T u k).length = m := by rw [h, hlen]
    have hex : ∃ t, t < k ∧ T.step (transcript T u t) = none := by
      by_contra hc
      push Not at hc
      have hfull : (transcript T u k).length = k := by
        rw [transcript_eq_transcriptFrom_audit]
        simpa only [List.length_nil, Nat.zero_add] using
          transcriptFrom_length_eq_of_not_halted T u [] (k := k) (fun t ht => hc t ht)
      omega
    classical
    -- minimality of `Nat.find hex`
    have hspec : Nat.find hex < k ∧ T.step (transcript T u (Nat.find hex)) = none :=
      Nat.find_spec hex
    have hmin : ∀ t < Nat.find hex, T.step (transcript T u t) ≠ none := by
      intro t ht hcontra
      exact Nat.find_min hex ht ⟨by omega, hcontra⟩
    have hlenj : (transcript T u (Nat.find hex)).length = Nat.find hex := by
      rw [transcript_eq_transcriptFrom_audit]
      simpa only [List.length_nil, Nat.zero_add] using
        transcriptFrom_length_eq_of_not_halted T u [] (k := Nat.find hex)
          (fun t ht => hmin t ht)
    have hjk : transcript T u k = transcript T u (Nat.find hex) :=
      transcriptFrom_halted T u [] hspec.2 (le_of_lt hspec.1)
    have hjm : Nat.find hex = m := by
      have h2 : (transcript T u k).length = (transcript T u (Nat.find hex)).length := by rw [hjk]
      rw [hlenk, hlenj] at h2
      omega
    rw [← hjm, ← hjk, h]
  · rw [heq]
    exact h

/-- Below its own length, the depth-`k` fibre of a halted history is the fibre at its length. -/
theorem atom_eq_of_lt {T : DecisionTree (Sym2 V)} {y : List (Sym2 V × Bool)} {k : ℕ}
    (hs : T.step y = none) (hk : y.length < k) :
    atom T k y = atom T y.length y := by
  ext ω
  simp only [atom, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact transcript_eq_of_le (T := T) (LRP.Window.bitOf ω) (le_of_lt hk) h rfl
  · intro h
    have hh : T.step (transcript T (LRP.Window.bitOf ω) y.length) = none := by
      rw [h]; exact hs
    have hfr := transcriptFrom_halted T (LRP.Window.bitOf ω) [] hh (le_of_lt hk)
    show transcriptFrom T (LRP.Window.bitOf ω) [] k = y
    rw [hfr]
    exact h

/-- The exact real mass of a fibre of full length. -/
theorem atom_mass_of_full {J : Sym2 V → ℝ} (hJ : ∀ e, 0 < J e) (β : ℝ≥0)
    {T : DecisionTree (Sym2 V)} {y : List (Sym2 V × Bool)} {k : ℕ}
    (hL : Lawful T y) (hnd : (y.map Prod.fst).Nodup) (hlen : y.length = k) :
    PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β (atom T k y) =
      (y.map fun q => ENNReal.ofReal (LRP.bem J (β : ℝ) q.1 q.2)).prod := by
  rw [← hlen]
  exact LRP.Window.longRangeMeasure_transcript_of_lawful J (fun e => (hJ e).le) β hL hnd

/-- The exact mass of a fibre of a halted history below the depth. -/
theorem atom_mass_of_lt {J : Sym2 V → ℝ} (hJ : ∀ e, 0 < J e) (β : ℝ≥0)
    {T : DecisionTree (Sym2 V)} {y : List (Sym2 V × Bool)} {k : ℕ}
    (hL : Lawful T y) (hnd : (y.map Prod.fst).Nodup) (hs : T.step y = none)
    (hk : y.length < k) :
    PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β (atom T k y) =
      (y.map fun q => ENNReal.ofReal (LRP.bem J (β : ℝ) q.1 q.2)).prod := by
  rw [atom_eq_of_lt (T := T) hs hk]
  exact atom_mass_of_full hJ β hL hnd rfl

/-- **The exact mass of every frontier fibre.** -/
theorem atom_mass {J : Sym2 V → ℝ} (hJ : ∀ e, 0 < J e) (β : ℝ≥0)
    {T : DecisionTree (Sym2 V)} (hT : NonRepeating T) {k : ℕ} {y : List (Sym2 V × Bool)}
    (hy : y ∈ frontier T k) :
    PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β (atom T k y) =
      (y.map fun q => ENNReal.ofReal (LRP.bem J (β : ℝ) q.1 q.2)).prod := by
  have hL : Lawful T y := frontier_lawful hy
  have hnd : (y.map Prod.fst).Nodup := (lawfulFrom_nodup T hT [] y hL).1
  have hle : y.length ≤ k := frontier_length_le hy
  by_cases heq : y.length = k
  · exact atom_mass_of_full hJ β hL hnd heq
  · exact atom_mass_of_lt hJ β hL hnd (frontier_halt_of_lt hy (by omega)) (by omega)

omit [DecidableEq V] in
/-- A product of `ofReal` Bernoulli weights has the product of the real weights as its `toReal`. -/
theorem toReal_prod_bem {J : Sym2 V → ℝ} (hJ : ∀ e, 0 < J e) (β : ℝ) (hβ : 0 ≤ β)
    (l : List (Sym2 V × Bool)) :
    ((l.map fun q => ENNReal.ofReal (LRP.bem J β q.1 q.2)).prod).toReal
      = (l.map fun q => LRP.bem J β q.1 q.2).prod := by
  induction l with
  | nil => simp
  | cons q t ih =>
      simp only [List.map_cons, List.prod_cons, ih, ENNReal.toReal_mul]
      rw [ENNReal.toReal_ofReal (LRP.Window.bem_nonneg J β (fun e => (hJ e).le) hβ q.1 q.2)]

omit [DecidableEq V] in
/-- A list product of Bernoulli weights is nonnegative. -/
theorem prod_bem_nonneg {J : Sym2 V → ℝ} (hJ : ∀ e, 0 < J e) (β : ℝ) (hβ : 0 ≤ β)
    (l : List (Sym2 V × Bool)) : 0 ≤ (l.map fun q => LRP.bem J β q.1 q.2).prod := by
  induction l with
  | nil => simp
  | cons q t ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_nonneg (LRP.Window.bem_nonneg J β (fun e => (hJ e).le) hβ q.1 q.2) ih

omit [DecidableEq V] in
/-- A list product of Bernoulli weights is strictly positive. -/
theorem prod_bem_pos {J : Sym2 V → ℝ} (hJ : ∀ e, 0 < J e) (β : ℝ) (hβ : 0 < β)
    (l : List (Sym2 V × Bool)) : 0 < (l.map fun q => LRP.bem J β q.1 q.2).prod := by
  induction l with
  | nil => simp
  | cons q t ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_pos (LRP.bem_pos hJ hβ q.1 q.2) ih

/-- The real mass of a frontier fibre is the product of the one-edge Bernoulli weights. -/
theorem atom_toReal {J : Sym2 V → ℝ} (hJ : ∀ e, 0 < J e) (β : ℝ≥0)
    {T : DecisionTree (Sym2 V)} (hT : NonRepeating T) {k : ℕ} {y : List (Sym2 V × Bool)}
    (hy : y ∈ frontier T k) :
    (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β (atom T k y)).toReal
      = (y.map fun q => LRP.bem J (β : ℝ) q.1 q.2).prod := by
  rw [atom_mass hJ β hT hy, toReal_prod_bem hJ (β : ℝ) β.2 y]

/-- **Normalisation of the depth-`k` frontier law.** -/
theorem sum_atom_mass {J : Sym2 V → ℝ} (hJ : ∀ e, 0 < J e) (β : ℝ≥0)
    {T : DecisionTree (Sym2 V)} (_hT : NonRepeating T) (k : ℕ) :
    ∑ y ∈ frontier T k,
        PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β (atom T k y) = 1 := by
  classical
  have hpd : (↑(frontier T k) : Set (List (Sym2 V × Bool))).PairwiseDisjoint (atom T k) :=
    fun a _ b _ hab => atom_disjoint hab
  have hm : ∀ y ∈ frontier T k, MeasurableSet (atom T k y) := fun y _ => measurableSet_atom T k y
  have hcov : (⋃ y ∈ frontier T k, atom T k y) = univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨transcript T (LRP.Window.bitOf ω) k,
      transcript_mem_frontier T (LRP.Window.bitOf ω) k, rfl⟩
  rw [← MeasureTheory.measure_biUnion_finset hpd hm, hcov, measure_univ]

/-- **The mass of a finite union of depth-`k` fibres, in the model's own weights.** -/
theorem measure_biUnion_atoms {J : Sym2 V → ℝ} (hJ : ∀ e, 0 < J e) (β : ℝ≥0)
    {T : DecisionTree (Sym2 V)} (hT : NonRepeating T) {k : ℕ}
    (S : Finset (List (Sym2 V × Bool))) (hS : S ⊆ frontier T k) :
    PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β (⋃ y ∈ S, atom T k y)
      = ∑ y ∈ S, (y.map fun q => ENNReal.ofReal (LRP.bem J (β : ℝ) q.1 q.2)).prod := by
  classical
  have hpd : (↑S : Set (List (Sym2 V × Bool))).PairwiseDisjoint (atom T k) :=
    fun a _ b _ hab => atom_disjoint hab
  have hm : ∀ y ∈ S, MeasurableSet (atom T k y) := fun y _ => measurableSet_atom T k y
  rw [MeasureTheory.measure_biUnion_finset hpd hm]
  exact Finset.sum_congr rfl fun y hy => atom_mass hJ β hT (hS hy)

/-- **Coarse-graining of the relative entropy to a subset of a finite support.**  This is the
`Finset` form of the two-bin Gibbs inequality, stated without a subtype index so that it applies
directly to the finite frontier of a decision tree. -/
theorem bkl_subset_le_sum {ι : Type*} (s t : Finset ι) (f g : ι → ℝ)
    (hf : ∀ x ∈ t, 0 ≤ f x) (hg : ∀ x ∈ t, 0 < g x)
    (hf1 : ∑ x ∈ t, f x = 1) (hg1 : ∑ x ∈ t, g x = 1) (hst : s ⊆ t) :
    LRP.bkl (∑ x ∈ s, f x) (∑ x ∈ s, g x) ≤ ∑ x ∈ t, f x * Real.log (f x / g x) := by
  classical
  have hdt : ∀ x ∈ t \ s, x ∈ t := fun x hx => (Finset.mem_sdiff.1 hx).1
  have h1 := LRP.log_sum_ineq (s := s) (f := f) (g := g)
    (fun x hx => hf x (hst hx)) (fun x hx => hg x (hst hx))
  have h2 := LRP.log_sum_ineq (s := t \ s) (f := f) (g := g)
    (fun x hx => hf x (hdt x hx)) (fun x hx => hg x (hdt x hx))
  have hfc : (∑ x ∈ t \ s, f x) = 1 - ∑ x ∈ s, f x := by
    have h := Finset.sum_sdiff hst (f := f)
    rw [hf1] at h
    linarith
  have hgc : (∑ x ∈ t \ s, g x) = 1 - ∑ x ∈ s, g x := by
    have h := Finset.sum_sdiff hst (f := g)
    rw [hg1] at h
    linarith
  have hsplit : ∑ x ∈ t, f x * Real.log (f x / g x)
      = ∑ x ∈ s, f x * Real.log (f x / g x)
        + ∑ x ∈ t \ s, f x * Real.log (f x / g x) := by
    have h := Finset.sum_sdiff hst (f := fun x => f x * Real.log (f x / g x))
    linarith
  rw [hsplit, LRP.bkl, ← hfc, ← hgc]
  linarith

/-- **Coarse-graining of the depth-`k` relative entropy (the canonical form of (3.2)).**

For the canonical product law on the infinite edge set `Sym2 V`, two intensities `β₁ β₂`, a
decision tree `T` and any union of depth-`k` transcript fibres, the binary divergence of the two
event masses is at most the depth-`k` relative entropy of the adaptive answer law, written as the
finite sum over the frontier.  The index set is the finite frontier, so no compactness, projective
limit or halting hypothesis is involved; the orientation is `D(P_{β₂} ‖ P_{β₁})`, which is the one
the assembly of `LRP.twoIntensity_tail_le_sum` consumes. -/
theorem bkl_atomUnion_le_depthKL {J : Sym2 V → ℝ} (hJ : ∀ e, 0 < J e)
    {T : DecisionTree (Sym2 V)} (hT : NonRepeating T) (k : ℕ) {β₁ β₂ : ℝ≥0}
    (hβ₁ : 0 < (β₁ : ℝ)) (_hβ₂ : 0 < (β₂ : ℝ))
    (S : Finset (List (Sym2 V × Bool))) (hS : S ⊆ frontier T k) :
    LRP.bkl
        ((PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
            (⋃ y ∈ S, atom T k y)).toReal)
        ((PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁
            (⋃ y ∈ S, atom T k y)).toReal)
      ≤ ∑ y ∈ frontier T k,
          (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂ (atom T k y)).toReal *
            Real.log
              ((PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
                  (atom T k y)).toReal /
               (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁
                  (atom T k y)).toReal) := by
  classical
  have hpd : (↑S : Set (List (Sym2 V × Bool))).PairwiseDisjoint (atom T k) :=
    fun a _ b _ hab => atom_disjoint hab
  have hm : ∀ y ∈ S, MeasurableSet (atom T k y) := fun y _ => measurableSet_atom T k y
  have hmass₂ : (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
        (⋃ y ∈ S, atom T k y)).toReal
      = ∑ y ∈ S, (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
          (atom T k y)).toReal := by
    rw [MeasureTheory.measure_biUnion_finset hpd hm,
      ENNReal.toReal_sum (fun y _ => measure_ne_top _ _)]
  have hmass₁ : (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁
        (⋃ y ∈ S, atom T k y)).toReal
      = ∑ y ∈ S, (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁
          (atom T k y)).toReal := by
    rw [MeasureTheory.measure_biUnion_finset hpd hm,
      ENNReal.toReal_sum (fun y _ => measure_ne_top _ _)]
  have hsum₂ : ∑ y ∈ frontier T k,
      (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂ (atom T k y)).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun y _ => measure_ne_top _ _), sum_atom_mass hJ β₂ hT k]
    simp
  have hsum₁ : ∑ y ∈ frontier T k,
      (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁ (atom T k y)).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun y _ => measure_ne_top _ _), sum_atom_mass hJ β₁ hT k]
    simp
  rw [hmass₂, hmass₁]
  exact bkl_subset_le_sum S (frontier T k)
    (fun y => (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂ (atom T k y)).toReal)
    (fun y => (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁ (atom T k y)).toReal)
    (fun y hy => by rw [atom_toReal hJ β₂ hT hy]; exact prod_bem_nonneg hJ (β₂ : ℝ) β₂.2 y)
    (fun y hy => by rw [atom_toReal hJ β₁ hT hy]; exact prod_bem_pos hJ (β₁ : ℝ) hβ₁ y)
    hsum₂ hsum₁ hS

/-- **The event-level squared form (3.2) at depth `k`**, in the exact shape of the `hDM` hypothesis
of `LRP.Reveal.finiteBox_comparison`: the squared difference of the two event masses is at most
twice the depth-`k` relative entropy times the larger mass.  The two interiority hypotheses are
supplied by the caller; `bkl_atomUnion_le_depthKL` has no such restriction. -/
theorem event_mass_sq_le_depthKL {J : Sym2 V → ℝ} (hJ : ∀ e, 0 < J e)
    {T : DecisionTree (Sym2 V)} (hT : NonRepeating T) (k : ℕ) {β₁ β₂ : ℝ≥0}
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ₂ : 0 < (β₂ : ℝ))
    (S : Finset (List (Sym2 V × Bool))) (hS : S ⊆ frontier T k)
    (hpos₁ : 0 < (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁
        (⋃ y ∈ S, atom T k y)).toReal)
    (hlt₁ : (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁
        (⋃ y ∈ S, atom T k y)).toReal < 1) :
    ((PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
          (⋃ y ∈ S, atom T k y)).toReal
        - (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁
          (⋃ y ∈ S, atom T k y)).toReal) ^ 2
      ≤ 2 * (∑ y ∈ frontier T k,
            (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂ (atom T k y)).toReal *
              Real.log
                ((PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂ (atom T k y)).toReal /
                 (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁ (atom T k y)).toReal))
          * max
              ((PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
                (⋃ y ∈ S, atom T k y)).toReal)
              ((PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁
                (⋃ y ∈ S, atom T k y)).toReal) := by
  classical
  have hb := bkl_atomUnion_le_depthKL (T := T) hJ hT k hβ₁ hβ₂ S hS
  have h₂0 : 0 ≤ (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
      (⋃ y ∈ S, atom T k y)).toReal := ENNReal.toReal_nonneg
  have h₂1 : (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
      (⋃ y ∈ S, atom T k y)).toReal ≤ 1 := by
    have hle : PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
        (⋃ y ∈ S, atom T k y) ≤ 1 := by
      have h := measure_mono (μ := PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂)
        (Set.subset_univ (⋃ y ∈ S, atom T k y))
      rwa [measure_univ] at h
    calc (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
          (⋃ y ∈ S, atom T k y)).toReal
        ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono (by simp) hle
      _ = 1 := by simp
  have hbin := LRP.binary_kl_sq_le' h₂0 h₂1 hpos₁ hlt₁
  have hmax0 : 0 ≤ max
      (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
        (⋃ y ∈ S, atom T k y)).toReal
      (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁
        (⋃ y ∈ S, atom T k y)).toReal := le_trans h₂0 (le_max_left _ _)
  calc ((PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
          (⋃ y ∈ S, atom T k y)).toReal
        - (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁
          (⋃ y ∈ S, atom T k y)).toReal) ^ 2
      ≤ 2 * max
          (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
            (⋃ y ∈ S, atom T k y)).toReal
          (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁
            (⋃ y ∈ S, atom T k y)).toReal
        * LRP.bkl
          (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
            (⋃ y ∈ S, atom T k y)).toReal
          (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁
            (⋃ y ∈ S, atom T k y)).toReal := hbin
    _ ≤ 2 * max
          (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
            (⋃ y ∈ S, atom T k y)).toReal
          (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁
            (⋃ y ∈ S, atom T k y)).toReal
        * (∑ y ∈ frontier T k,
            (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂ (atom T k y)).toReal *
              Real.log
                ((PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂ (atom T k y)).toReal /
                 (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁ (atom T k y)).toReal)) := by
        refine mul_le_mul_of_nonneg_left hb ?_
        linarith
    _ = 2 * (∑ y ∈ frontier T k,
            (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂ (atom T k y)).toReal *
              Real.log
                ((PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂ (atom T k y)).toReal /
                 (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁ (atom T k y)).toReal))
          * max
              ((PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
                (⋃ y ∈ S, atom T k y)).toReal)
              ((PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁
                (⋃ y ∈ S, atom T k y)).toReal) := by ring


/-! ## Degenerate-instance check: depth `1`

The smallest non-trivial instance of `bkl_atomUnion_le_depthKL` is a tree that queries one edge at
the root and then halts.  Its frontier at depth `1` is the two-element set of one-entry
transcripts, the depth-`1` relative entropy collapses to the source's per-edge Bernoulli divergence
`bkl (openProb β₂) (openProb β₁)`, and the per-edge estimate `LRP.bkl_openProb_le` closes the loop.
This decides the degenerate instance: the interface is not vacuous and its orientation coincides
with Lemma 3.3 of [2106.06400]. -/

section DepthOne

variable {E : Type*} [DecidableEq E]

/-- The tree that queries the single edge `e` at the root and then halts. -/
def rootTree (e : E) : DecisionTree E where
  step L := match L with
    | [] => some e
    | _ :: _ => none

@[simp] theorem rootTree_step_nil (e : E) : (rootTree e).step [] = some e := rfl

theorem rootTree_step_cons (e : E) (q : E × Bool) (t : List (E × Bool)) :
    (rootTree e).step (q :: t) = none := rfl

@[simp] theorem frontier_rootTree (e : E) :
    frontier (rootTree e) 1 = {[(e, true)], [(e, false)]} := by
  rw [frontier_succ_eq, frontier_zero, Finset.singleton_biUnion]
  simp [rootTree]

theorem rootTree_nonRepeating (e : E) : NonRepeating (rootTree e) := by
  intro L e' h p hp
  match L with
  | [] => simp at hp
  | q :: t => rw [rootTree_step_cons] at h; exact absurd h (by simp)

end DepthOne

section DepthOneKL

variable {V : Type*} [Countable V] [DecidableEq V]

/-- **The depth-`1` relative entropy is the source's per-edge Bernoulli divergence.** -/
theorem sum_rootTree_one {J : Sym2 V → ℝ} (hJ : ∀ e, 0 < J e) {e₀ : Sym2 V}
    {β₁ β₂ : ℝ≥0} (_hβ₁ : 0 < (β₁ : ℝ)) (_hβ₂ : 0 < (β₂ : ℝ)) :
    ∑ y ∈ frontier (rootTree e₀) 1,
        (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
            (atom (rootTree e₀) 1 y)).toReal *
          Real.log
            ((PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
                (atom (rootTree e₀) 1 y)).toReal /
             (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁
                (atom (rootTree e₀) 1 y)).toReal)
      = LRP.bkl (LRP.openProb J (β₂ : ℝ) e₀) (LRP.openProb J (β₁ : ℝ) e₀) := by
  classical
  have hT : NonRepeating (rootTree e₀) := rootTree_nonRepeating e₀
  have hm₁ : ([(e₀, true)] : List (Sym2 V × Bool)) ∈ frontier (rootTree e₀) 1 := by
    rw [frontier_rootTree]; simp
  have hm₂ : ([(e₀, false)] : List (Sym2 V × Bool)) ∈ frontier (rootTree e₀) 1 := by
    rw [frontier_rootTree]; simp
  rw [frontier_rootTree, Finset.sum_pair (by simp)]
  rw [atom_toReal hJ β₂ hT hm₁, atom_toReal hJ β₁ hT hm₁,
    atom_toReal hJ β₂ hT hm₂, atom_toReal hJ β₁ hT hm₂]
  simp [LRP.bem, LRP.bkl]

/-- **The depth-`1` instance of `bkl_atomUnion_le_depthKL` is Lemma 3.3 of the source.** -/
theorem sum_rootTree_one_le {J : Sym2 V → ℝ} (hJ : ∀ e, 0 < J e) {e₀ : Sym2 V}
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ12 : β₁ ≤ β₂) :
    ∑ y ∈ frontier (rootTree e₀) 1,
        (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
            (atom (rootTree e₀) 1 y)).toReal *
          Real.log
            ((PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₂
                (atom (rootTree e₀) 1 y)).toReal /
             (PercLib.CriticalLRP.longRangeMeasure J (fun e => (hJ e).le) β₁
                (atom (rootTree e₀) 1 y)).toReal)
      ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 * J e₀ / (2 * (β₁ : ℝ)) := by
  have hβ₂0 : 0 < (β₂ : ℝ) := lt_of_lt_of_le hβ₁ (by exact_mod_cast hβ12)
  rw [sum_rootTree_one hJ hβ₁ hβ₂0]
  exact LRP.bkl_openProb_le (J := J) (E := Sym2 V) (β₁ := (β₁ : ℝ)) (β₂ := (β₂ : ℝ))
    (hJ e₀) hβ₁ (by exact_mod_cast hβ12)

end DepthOneKL

end Fibres

end Audit
end Tree
end LRP

/-! ## Axiom audit -/

#print axioms LRP.Tree.Audit.transcript_mem_frontier
#print axioms LRP.Tree.Audit.frontier_inv
#print axioms LRP.Tree.Audit.atom_mass
#print axioms LRP.Tree.Audit.sum_atom_mass
#print axioms LRP.Tree.Audit.measure_biUnion_atoms
#print axioms LRP.Tree.Audit.bkl_subset_le_sum
#print axioms LRP.Tree.Audit.bkl_atomUnion_le_depthKL
#print axioms LRP.Tree.Audit.event_mass_sq_le_depthKL
#print axioms LRP.Tree.Audit.sum_rootTree_one
#print axioms LRP.Tree.Audit.sum_rootTree_one_le
