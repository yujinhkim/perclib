/-
Accepted and independently rebuilt from Ultramath `smx44ymlk`, member `m3`.
Production review base `1970065a79e6ee1752b40ff93d4b3c0c48410518`;
reviewed scratch source `.ultramath/smx44ymlk/m3/Basic.lean`.

Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Finite four-way decision-tree van den Berg--Kesten inequality,
Gladkov, arXiv:2408.08457v2, Definition 4.2 and Theorem 4.3.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.HK.FiniteTree.Basic
public import PercLib.Probability.DisjointOccurrence

/-!
# Finite-tree decision-tree vdBK

The event uses universal forcing certificates on the first copy and on the
actual adaptive amalgamation, with intersection contained in `Sᶜ`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open PercLib.Probability
open scoped ENNReal

namespace PercLib.GladkovAmalgam.FiniteTree

variable {ι : Type*}

/-- Gladkov's `A □_S B` for a finite four-way decision tree.  The second
certificate forces `B` in the actual first amalgamation, and the intersection
of the two certificates is contained in the complement of the built set. -/
noncomputable def vdbkEvent (t : FiniteTree ι) (A B : Set (Set ι)) :
    Set (Set (ι × Bool)) :=
  {ν | ∃ I J : Set ι,
    ForcesOn A (copy false ν) I ∧
    ForcesOn B (evalFirst t ν) J ∧
    I ∩ J ⊆ (evalSet t ν)ᶜ}

/-- A certificate on all coordinates is equivalent to membership. -/
theorem forcesOn_univ' {A : Set (Set ι)} {ω : Set ι} :
    ForcesOn A ω Set.univ ↔ ω ∈ A := by
  constructor
  · exact fun h => h.mem
  · intro h η hη
    have heq : η = ω := by
      ext i
      exact hη i (Set.mem_univ i)
    rwa [heq]

/-- A closed coordinate can be deleted from a forcing certificate for an
upward event.  The new certificate also forces the configuration with that
coordinate opened. -/
theorem forcesOn_writeVertex_true_of_false {A : Set (Set ι)}
    (hA : IsUpperSet A) {e : ι} {ω F : Set ι}
    (hF : ForcesOn A (writeVertex e false ω) F) :
    ForcesOn A (writeVertex e true ω) (F \ {e}) := by
  intro η hη
  apply hA Set.sdiff_subset
  apply hF (η \ {e})
  intro i hi
  by_cases hie : i = e
  · subst i
    simp
  · have hiF : i ∈ F \ {e} := by simp [hi, hie]
    have hmem := hη i hiF
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, hie, not_false_eq_true,
      and_true]
    rw [hmem]
    simp [writeVertex, hie]

@[simp] theorem fibre_self (ν : Set (ι × Bool)) (e : ι) :
    fibre ν e (bit ν (e, false)) (bit ν (e, true)) = ν := by
  ext x
  by_cases hx : x.1 = e
  · obtain ⟨i, c⟩ := x
    simp only at hx
    subst i
    cases c
    · rw [fibre_fst]
      exact bit_eq_true
    · rw [fibre_snd]
      exact bit_eq_true
  · exact fibre_mem_of_ne hx

/-- Exchanging the two copies only at `e` exchanges the two fibre bits. -/
theorem flipConfig_compl_singleton_fibre (ν : Set (ι × Bool)) (e : ι)
    (b₁ b₂ : Bool) :
    flipConfig ({e} : Set ι)ᶜ (fibre ν e b₁ b₂) = fibre ν e b₂ b₁ := by
  classical
  ext x
  obtain ⟨i, c⟩ := x
  by_cases hi : i = e
  · subst i
    cases c <;> cases b₁ <;> cases b₂ <;>
      simp [flipConfig, flipIdx, fibre, writeBit]
  · have hi' : (i, c) ≠ (e, true) := by simp [hi]
    have hi'' : (i, c) ≠ (e, false) := by simp [hi]
    cases b₁ <;> cases b₂ <;>
      simp [flipConfig, flipIdx, hi, fibre, writeBit, hi', hi'']

/-- The off-path event is unchanged by a deepest-class edit. -/
theorem vdbkEvent_flip_of_not_follows {t : FiniteTree ι}
    {p : List (Bool × Bool)} {ν : Set (ι × Bool)}
    (h : ¬ Follows t p ν) (A B : Set (Set ι)) :
    vdbkEvent (flipClassAt t p) A B ν ↔ vdbkEvent t A B ν := by
  change ν ∈ vdbkEvent (flipClassAt t p) A B ↔ ν ∈ vdbkEvent t A B
  simp only [vdbkEvent, Set.mem_ofPred_eq, evalSet_flip_of_not_follows h,
    evalFirst_flip_of_not_follows h]

/-- On a deepest fibre, the complement-`S` hypothesis for the original tree
implies the corresponding hypothesis for the edited tree, for either choice
of the two new bits. -/
theorem inter_subset_evalSet_flip_compl {t : FiniteTree ι}
    {p : List (Bool × Bool)} {ν : Set (ι × Bool)} {e : ι}
    (hf : WellFormed t) (hd : DeepestAt t p e) (hfol : Follows t p ν)
    {I J : Set ι} {b₁ b₂ c₁ c₂ : Bool}
    (hIJ : I ∩ J ⊆ (evalSet t (fibre ν e b₁ b₂))ᶜ) :
    I ∩ J ⊆ (evalSet (flipClassAt t p) (fibre ν e c₁ c₂))ᶜ := by
  intro i hi
  have hnot : i ∉ evalSet t (fibre ν e b₁ b₂) := hIJ hi
  intro himem
  have hout : i ∉ evalSet (flipClassAt t p) (fibre ν e c₁ c₂) := by
    intro htarget
    by_cases hie : i = e
    · subst i
      exact evalSet_flip_fibre_not_mem hf hd hfol c₁ c₂ htarget
    · have hs := evalSet_fibre_sdiff hf hd hfol b₁ b₂ c₁ c₂
      have hs' := Set.ext_iff.1 hs i
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, hie, not_false_eq_true,
        and_true] at hs'
      exact hnot (hs'.2 htarget)
  exact hout himem

/-- Outside the open/closed fibre, original tree-disjoint occurrence is
contained in tree-disjoint occurrence for the edited tree. -/
theorem mem_vdbkEvent_flip_of_original {t : FiniteTree ι}
    {p : List (Bool × Bool)} {ν : Set (ι × Bool)} {e : ι}
    (hf : WellFormed t) (hd : DeepestAt t p e) (hfol : Follows t p ν)
    {A B : Set (Set ι)} (hB : IsUpperSet B) {b₁ b₂ : Bool}
    (hb : b₁ = false ∨ b₂ = true)
    (h : fibre ν e b₁ b₂ ∈ vdbkEvent t A B) :
    fibre ν e b₁ b₂ ∈ vdbkEvent (flipClassAt t p) A B := by
  let C₀ := evalFirst (flipClassAt t p) (fibre ν e false false) \ {e}
  have horig (a₁ a₂ : Bool) : evalFirst t (fibre ν e a₁ a₂) =
      writeVertex e a₁ C₀ := evalFirst_original_fibre hf hd hfol a₁ a₂
  have hflip (a₁ a₂ : Bool) : evalFirst (flipClassAt t p) (fibre ν e a₁ a₂) =
      writeVertex e a₂ C₀ := evalFirst_flip_fibre hf hd hfol a₁ a₂
  rcases h with ⟨I, J, hI, hJ, hIJ⟩
  cases b₁ <;> cases b₂
  · refine ⟨I, J, hI, ?_, inter_subset_evalSet_flip_compl hf hd hfol hIJ⟩
    simpa only [horig, hflip] using hJ
  · refine ⟨I, J \ {e}, hI, ?_, ?_⟩
    · have hJ' : ForcesOn B (writeVertex e false C₀) J := by
        simpa only [horig] using hJ
      have hnew := forcesOn_writeVertex_true_of_false hB hJ'
      simpa only [hflip] using hnew
    · intro i hi
      exact inter_subset_evalSet_flip_compl hf hd hfol hIJ ⟨hi.1, hi.2.1⟩
  · simp at hb
  · refine ⟨I, J, hI, ?_, inter_subset_evalSet_flip_compl hf hd hfol hIJ⟩
    simpa only [horig, hflip] using hJ

/-- Gladkov's exceptional-fibre involution, with the actual adaptive
certificates.  An original certificate which is not a certificate for the
edited tree must lie on the open/closed fibre.  Exchanging the two bits gives
an edited certificate which cannot be an original certificate. -/
theorem vdbk_excess_fibre {t : FiniteTree ι}
    {p : List (Bool × Bool)} {ν : Set (ι × Bool)} {e : ι}
    (hf : WellFormed t) (hd : DeepestAt t p e) (hfol : Follows t p ν)
    {A B : Set (Set ι)} (hA : IsUpperSet A) (hB : IsUpperSet B) {b₁ b₂ : Bool}
    (hO : fibre ν e b₁ b₂ ∈ vdbkEvent t A B)
    (hN : fibre ν e b₁ b₂ ∉ vdbkEvent (flipClassAt t p) A B) :
    fibre ν e b₂ b₁ ∈ vdbkEvent (flipClassAt t p) A B ∧
      fibre ν e b₂ b₁ ∉ vdbkEvent t A B := by
  have hb : b₁ = true ∧ b₂ = false := by
    cases b₁ <;> cases b₂
    · exact (hN (mem_vdbkEvent_flip_of_original hf hd hfol hB (Or.inl rfl) hO)).elim
    · exact (hN (mem_vdbkEvent_flip_of_original hf hd hfol hB (Or.inl rfl) hO)).elim
    · exact ⟨rfl, rfl⟩
    · exact (hN (mem_vdbkEvent_flip_of_original hf hd hfol hB (Or.inr rfl) hO)).elim
  obtain ⟨rfl, rfl⟩ := hb
  let C₀ := evalFirst (flipClassAt t p) (fibre ν e false false) \ {e}
  have horig (a₁ a₂ : Bool) : evalFirst t (fibre ν e a₁ a₂) =
      writeVertex e a₁ C₀ := evalFirst_original_fibre hf hd hfol a₁ a₂
  have hflip (a₁ a₂ : Bool) : evalFirst (flipClassAt t p) (fibre ν e a₁ a₂) =
      writeVertex e a₂ C₀ := evalFirst_flip_fibre hf hd hfol a₁ a₂
  rcases hO with ⟨I, J, hI, hJ, hIJ⟩
  have heS : e ∈ evalSet t (fibre ν e true false) :=
    evalSet_fibre_mem hf hd hfol true false
  have heJ : e ∈ J := by
    by_contra heJ
    apply hN
    refine ⟨I, J, hI, ?_, inter_subset_evalSet_flip_compl hf hd hfol hIJ⟩
    have hJs : ForcesOn B (writeVertex e true C₀) J := by
      simpa only [horig] using hJ
    have hJt : ForcesOn B (writeVertex e false C₀) J := by
      intro η hη
      apply hJs
      intro i hi
      have hie : i ≠ e := by
        intro hie
        subst i
        exact heJ hi
      calc
        i ∈ η ↔ i ∈ writeVertex e false C₀ := hη i hi
        _ ↔ i ∈ writeVertex e true C₀ := by simp [writeVertex, hie]
    simpa only [hflip] using hJt
  have heI : e ∉ I := by
    intro heI
    exact (hIJ ⟨heI, heJ⟩) heS
  constructor
  · refine ⟨I, J, ?_, ?_, inter_subset_evalSet_flip_compl hf hd hfol hIJ⟩
    · have hIs : ForcesOn A (writeVertex e true (copy false ν)) I := by
        simpa only [copy_false_fibre] using hI
      have hIt : ForcesOn A (writeVertex e false (copy false ν)) I := by
        intro η hη
        apply hIs
        intro i hi
        have hie : i ≠ e := by
          intro hie
          subst i
          exact heI hi
        calc
          i ∈ η ↔ i ∈ writeVertex e false (copy false ν) := hη i hi
          _ ↔ i ∈ writeVertex e true (copy false ν) := by simp [writeVertex, hie]
      simpa only [copy_false_fibre] using hIt
    · have hJs : ForcesOn B (writeVertex e true C₀) J := by
        simpa only [horig] using hJ
      simpa only [hflip] using hJs
  · intro hO'
    rcases hO' with ⟨I', J', hI', hJ', hIJ'⟩
    apply hN
    refine ⟨I' \ {e}, J', ?_, ?_, ?_⟩
    · have hIs : ForcesOn A (writeVertex e false (copy false ν)) I' := by
        simpa only [copy_false_fibre] using hI'
      have hnew := forcesOn_writeVertex_true_of_false hA hIs
      simpa only [copy_false_fibre] using hnew
    · have hJs : ForcesOn B (writeVertex e false C₀) J' := by
        simpa only [horig] using hJ'
      simpa only [hflip] using hJs
    · intro i hi
      exact inter_subset_evalSet_flip_compl hf hd hfol hIJ' ⟨hi.1.1, hi.2⟩

/-- In the all-complement case tree-disjoint occurrence is exactly the plain
product event; no upper-event hypothesis is needed for this set identity. -/
theorem vdbkEvent_of_allCompl {t : FiniteTree ι} (ht : AllCompl t)
    (A B : Set (Set ι)) : vdbkEvent t A B = joint t A B := by
  ext ν
  simp only [vdbkEvent, joint, Set.mem_ofPred_eq, allCompl_evalFirst ht,
    allCompl_evalSet ht, Set.compl_empty, Set.subset_univ, and_true]
  constructor
  · rintro ⟨I, J, hI, hJ⟩
    exact ⟨hI.mem, hJ.mem⟩
  · rintro ⟨hA, hB⟩
    exact ⟨Set.univ, Set.univ, forcesOn_univ'.2 hA, forcesOn_univ'.2 hB⟩

/-- The copy-exchange involution maps the excess of the original event into
the excess of the edited event. -/
theorem flipConfig_vdbk_excess {t : FiniteTree ι}
    {p : List (Bool × Bool)} {e : ι} (hf : WellFormed t) (hd : DeepestAt t p e)
    {A B : Set (Set ι)} (hA : IsUpperSet A) (hB : IsUpperSet B)
    {ν : Set (ι × Bool)} (hO : ν ∈ vdbkEvent t A B)
    (hN : ν ∉ vdbkEvent (flipClassAt t p) A B) :
    flipConfig ({e} : Set ι)ᶜ ν ∈ vdbkEvent (flipClassAt t p) A B ∧
      flipConfig ({e} : Set ι)ᶜ ν ∉ vdbkEvent t A B := by
  by_cases hpath : Follows t p ν
  · let b₁ := bit ν (e, false)
    let b₂ := bit ν (e, true)
    have hrepr : fibre ν e b₁ b₂ = ν := by
      simpa only [b₁, b₂] using fibre_self ν e
    rw [← hrepr] at hO hN ⊢
    rw [flipConfig_compl_singleton_fibre]
    exact vdbk_excess_fibre hf hd hpath hA hB hO hN
  · exact (hN ((vdbkEvent_flip_of_not_follows hpath A B).2 hO)).elim

/-- An involutive exchange preserves the measure of the image of an event. -/
theorem prodBernoulli_flipConfig_image' [Finite ι] (q : ι → unitInterval)
    (T : Set ι) (D : Set (Set (ι × Bool))) :
    prodBernoulli (twoProfile q) (flipConfig T '' D) =
      prodBernoulli (twoProfile q) D := by
  classical
  have himage : flipConfig T '' D = flipConfig T ⁻¹' D := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change flipConfig T (flipConfig T y) ∈ D
      rwa [flipConfig_involutive]
    · intro hx
      exact ⟨flipConfig T x, hx, flipConfig_involutive T x⟩
  rw [himage]
  have hm := Measure.map_apply (μ := prodBernoulli (twoProfile q))
    (measurable_flipConfig T) (MeasurableSet.of_discrete : MeasurableSet D)
  rw [flipConfig_map] at hm
  exact hm.symm

/-- One complete deepest-`S` induction step for decision-tree vdBK. -/
theorem prodBernoulli_vdbk_flip_le [Finite ι] {t : FiniteTree ι}
    {p : List (Bool × Bool)} {e : ι} (hf : WellFormed t) (hd : DeepestAt t p e)
    (q : ι → unitInterval) {A B : Set (Set ι)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prodBernoulli (twoProfile q) (vdbkEvent t A B) ≤
      prodBernoulli (twoProfile q) (vdbkEvent (flipClassAt t p) A B) := by
  classical
  let O := vdbkEvent t A B
  let N := vdbkEvent (flipClassAt t p) A B
  have hsub : flipConfig ({e} : Set ι)ᶜ '' (O \ N) ⊆ N \ O := by
    rintro x ⟨y, ⟨hyO, hyN⟩, rfl⟩
    exact flipConfig_vdbk_excess hf hd hA hB hyO hyN
  have hd : prodBernoulli (twoProfile q) (O \ N) ≤
      prodBernoulli (twoProfile q) (N \ O) := by
    calc
      prodBernoulli (twoProfile q) (O \ N) =
          prodBernoulli (twoProfile q) (flipConfig ({e} : Set ι)ᶜ '' (O \ N)) :=
        (prodBernoulli_flipConfig_image' q ({e} : Set ι)ᶜ (O \ N)).symm
      _ ≤ prodBernoulli (twoProfile q) (N \ O) := measure_mono hsub
  have hO := measure_inter_add_sdiff (μ := prodBernoulli (twoProfile q)) O
    (MeasurableSet.of_discrete : MeasurableSet N)
  have hN := measure_inter_add_sdiff (μ := prodBernoulli (twoProfile q)) N
    (MeasurableSet.of_discrete : MeasurableSet O)
  change prodBernoulli (twoProfile q) O ≤ prodBernoulli (twoProfile q) N
  calc
    prodBernoulli (twoProfile q) O =
        prodBernoulli (twoProfile q) (O ∩ N) +
          prodBernoulli (twoProfile q) (O \ N) := hO.symm
    _ = prodBernoulli (twoProfile q) (N ∩ O) +
          prodBernoulli (twoProfile q) (O \ N) := by rw [Set.inter_comm]
    _ ≤ prodBernoulli (twoProfile q) (N ∩ O) +
          prodBernoulli (twoProfile q) (N \ O) := add_le_add_right hd _
    _ = prodBernoulli (twoProfile q) N := hN

/-- Decision-tree vdBK with the induction count exposed. -/
theorem prodBernoulli_finiteTree_vdbk_aux [Finite ι] (q : ι → unitInterval)
    {A B : Set (Set ι)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    ∀ n : ℕ, ∀ t : FiniteTree ι, sCount t = n → WellFormed t →
      prodBernoulli (twoProfile q) (vdbkEvent t A B) ≤
        prodBernoulli q A * prodBernoulli q B := by
  intro n
  induction n with
  | zero =>
      intro t hn hf
      have ht : AllCompl t := sCount_eq_zero_iff.1 hn
      rw [vdbkEvent_of_allCompl ht, prodBernoulli_joint_of_allCompl t ht]
  | succ n ih =>
      intro t hn hf
      have hnot : ¬ AllCompl t := by
        intro ht
        have hz : sCount t = 0 := sCount_eq_zero_iff.2 ht
        omega
      obtain ⟨p, e, hd⟩ := exists_deepest_of_not_allCompl hnot
      have hcount : sCount (flipClassAt t p) = n := by
        have hs := sCount_flipClassAt_add_one hd
        omega
      exact (prodBernoulli_vdbk_flip_le hf hd q hA hB).trans
        (ih (flipClassAt t p) hcount (fresh_flipClassAt hf p))

/-- **Decision-tree van den Berg--Kesten inequality for arbitrary finite
four-way trees.**  The witnesses intersect only in the complement of the
actual adaptively built set, and the upper bound has the exact source
normalization `μ(A) μ(B)`. -/
theorem prodBernoulli_finiteTree_vdbk [Finite ι] (t : FiniteTree ι)
    (hf : WellFormed t) (q : ι → unitInterval) {A B : Set (Set ι)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prodBernoulli (twoProfile q) (vdbkEvent t A B) ≤
      prodBernoulli q A * prodBernoulli q B :=
  prodBernoulli_finiteTree_vdbk_aux q hA hB (sCount t) t rfl hf

/-- The empty tree gives a non-vacuous exact product instance. -/
example [Finite ι] (q : ι → unitInterval) (A B : Set (Set ι)) :
    prodBernoulli (twoProfile q) (vdbkEvent stop A B) =
      prodBernoulli q A * prodBernoulli q B := by
  rw [vdbkEvent_of_allCompl (by trivial : AllCompl (stop : FiniteTree ι)),
    prodBernoulli_joint_of_allCompl stop (by trivial)]

/-- The general bound applies to the existing depth-two adaptive example,
whose selected set can contain both an ancestor and its descendant. -/
example (q : Fin 3 → unitInterval) {A B : Set (Set (Fin 3))}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prodBernoulli (twoProfile q) (vdbkEvent adaptiveDeepTree A B) ≤
      prodBernoulli q A * prodBernoulli q B :=
  prodBernoulli_finiteTree_vdbk adaptiveDeepTree adaptiveDeepTree_wellFormed q hA hB

end PercLib.GladkovAmalgam.FiniteTree

set_option linter.hashCommand false

#print axioms PercLib.GladkovAmalgam.FiniteTree.vdbkEvent
#print axioms PercLib.GladkovAmalgam.FiniteTree.forcesOn_writeVertex_true_of_false
#print axioms PercLib.GladkovAmalgam.FiniteTree.flipConfig_compl_singleton_fibre
#print axioms PercLib.GladkovAmalgam.FiniteTree.inter_subset_evalSet_flip_compl
#print axioms PercLib.GladkovAmalgam.FiniteTree.vdbkEvent_of_allCompl
#print axioms PercLib.GladkovAmalgam.FiniteTree.mem_vdbkEvent_flip_of_original
#print axioms PercLib.GladkovAmalgam.FiniteTree.vdbk_excess_fibre
#print axioms PercLib.GladkovAmalgam.FiniteTree.flipConfig_vdbk_excess
#print axioms PercLib.GladkovAmalgam.FiniteTree.prodBernoulli_flipConfig_image'
#print axioms PercLib.GladkovAmalgam.FiniteTree.prodBernoulli_vdbk_flip_le
#print axioms PercLib.GladkovAmalgam.FiniteTree.prodBernoulli_finiteTree_vdbk_aux
#print axioms PercLib.GladkovAmalgam.FiniteTree.prodBernoulli_finiteTree_vdbk
