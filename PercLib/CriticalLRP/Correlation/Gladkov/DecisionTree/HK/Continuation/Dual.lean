/-
The decreasing dual of Gladkov's continuation/HK inequality.  Global
complementation is coupled to swapping the answer branches of the finite tree,
so the actual adaptive joint event and its product law are preserved exactly.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.HK.Continuation.Main
public import PercLib.Probability.HarrisDecreasing

/-!
# Decreasing continuation/HK by answer duality

Complementing only the events does not commute with an adaptive decision tree.
The tree must also swap its four answer branches.  Under this simultaneous
operation, every run, the evaluated set `S`, the first amalgamation, and the
joint continuation event have exact dual forms.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open PercLib.Probability
open scoped ENNReal BigOperators

namespace PercLib.GladkovAmalgam.FiniteTree.GladkovCS

variable {ι : Type*}

@[simp] theorem bit_compl (ν : Set (ι × Bool)) (x : ι × Bool) :
    bit νᶜ x = !bit ν x := by
  by_cases hx : x ∈ ν
  · rw [bit_eq_true.2 hx, bit_eq_false.2 (by simp [hx])]
    rfl
  · rw [bit_eq_false.2 hx, bit_eq_true.2 (by simp [hx])]
    rfl

@[simp] theorem copy_compl (b : Bool) (ν : Set (ι × Bool)) :
    copy b νᶜ = (copy b ν)ᶜ := by
  ext i
  simp [copy]

@[simp] theorem amalFirst_compl (T : Set ι) (ν : Set (ι × Bool)) :
    amalFirst T νᶜ = (amalFirst T ν)ᶜ := by
  ext i
  by_cases hi : i ∈ T <;>
    by_cases h₁ : (i, false) ∈ ν <;>
      by_cases h₂ : (i, true) ∈ ν <;>
        simp [amalFirst, hi, h₁, h₂]

/-- Answer duality leaves the evaluated `S`-set unchanged when the input is
complemented. -/
@[simp] theorem evalSet_dualTree (t : FiniteTree ι) (ν : Set (ι × Bool)) :
    evalSet (dualTree t) νᶜ = evalSet t ν := by
  induction t with
  | stop => rfl
  | node e c k ih =>
      simp [dualTree, evalSet, ih]

/-- The first amalgamation dualizes exactly, including on the adaptive set `S`. -/
@[simp] theorem evalFirst_dualTree (t : FiniteTree ι) (ν : Set (ι × Bool)) :
    evalFirst (dualTree t) νᶜ = (evalFirst t ν)ᶜ := by
  simp [evalFirst]

/-- The dual joint continuation event is precisely the complement preimage of
the original joint event. -/
theorem joint_dualTree (t : FiniteTree ι) (A B : Set (Set ι)) :
    joint (dualTree t) (dualEvent A) (dualEvent B) =
      {ν | νᶜ ∈ joint t A B} := by
  ext ν
  change (copy false ν ∈ dualEvent A ∧
      evalFirst (dualTree t) ν ∈ dualEvent B) ↔ νᶜ ∈ joint t A B
  have hfirst' : copy false ν = (copy false νᶜ)ᶜ := by simp
  have heval' : evalFirst (dualTree t) ν = (evalFirst t νᶜ)ᶜ := by
    simpa using evalFirst_dualTree t νᶜ
  change ((copy false ν)ᶜ ∈ A ∧ (evalFirst (dualTree t) ν)ᶜ ∈ B) ↔
    (copy false νᶜ ∈ A ∧ evalFirst t νᶜ ∈ B)
  rw [hfirst', heval']
  simp

/-- Complement duality has exactly the same normalization on both copies. -/
theorem prodBernoulli_dualEvent [Finite ι] (q : ι → unitInterval)
    (A : Set (Set ι)) :
    prodBernoulli (fun i => unitInterval.symm (q i)) (dualEvent A) =
      prodBernoulli q A := by
  simpa [dualEvent] using
    (prodBernoulli_preimage_compl (fun i => unitInterval.symm (q i))
      (MeasurableSet.of_discrete : MeasurableSet A))

/-- The two-copy product mass of the genuinely adaptive joint event is
preserved by answer duality. -/
theorem prodBernoulli_joint_dualTree [Finite ι] (q : ι → unitInterval)
    (t : FiniteTree ι) (A B : Set (Set ι)) :
    prodBernoulli (twoProfile (fun i => unitInterval.symm (q i)))
        (joint (dualTree t) (dualEvent A) (dualEvent B)) =
      prodBernoulli (twoProfile q) (joint t A B) := by
  rw [joint_dualTree]
  change prodBernoulli (twoProfile (fun i => unitInterval.symm (q i)))
      {ν | νᶜ ∈ joint t A B} =
    prodBernoulli (fun x : ι × Bool => q x.1) (joint t A B)
  simpa only [twoProfile, unitInterval.symm_symm] using
    (prodBernoulli_preimage_compl
      (twoProfile (fun i => unitInterval.symm (q i)))
      (MeasurableSet.of_discrete : MeasurableSet (joint t A B)))

theorem continues_dualTree {t₁ t₂ : FiniteTree ι} (h : Continues t₁ t₂) :
    Continues (dualTree t₁) (dualTree t₂) := by
  induction t₁ generalizing t₂ with
  | stop => trivial
  | node e c k ih =>
      cases t₂ with
      | stop => exact h.elim
      | node f d l =>
          obtain ⟨rfl, rfl, h⟩ := h
          exact ⟨rfl, rfl, fun b₁ b₂ => ih _ _ (h (!b₁) (!b₂))⟩

theorem allS_dualTree {t : FiniteTree ι} (h : AllS t) : AllS (dualTree t) := by
  induction t with
  | stop => trivial
  | node e c k ih =>
      exact ⟨h.1, fun b₁ b₂ => ih _ _ (h.2 (!b₁) (!b₂))⟩

theorem fresh_dualTree {seen : List ι} {t : FiniteTree ι} (h : Fresh seen t) :
    Fresh seen (dualTree t) := by
  induction t generalizing seen with
  | stop => trivial
  | node e c k ih =>
      exact ⟨h.1, fun b₁ b₂ => ih _ _ (h.2 (!b₁) (!b₂))⟩

@[simp] theorem follows_dualTree (t : FiniteTree ι) (p : List (Bool × Bool))
    (ν : Set (ι × Bool)) :
    Follows (dualTree t) p ν ↔ Follows t (dualPath p) νᶜ := by
  induction p generalizing t with
  | nil => simp [Follows, dualPath]
  | cons b p ih =>
      obtain ⟨b₁, b₂⟩ := b
      cases t with
      | stop => simp [Follows, dualPath, dualTree]
      | node e c k =>
          simp [Follows, dualPath, dualTree, ih]

@[simp] theorem subtree_dualTree (t : FiniteTree ι) (p : List (Bool × Bool)) :
    subtree (dualTree t) p = dualTree (subtree t (dualPath p)) := by
  induction p generalizing t with
  | nil => simp [dualPath, subtree]
  | cons b p ih =>
      obtain ⟨b₁, b₂⟩ := b
      cases t with
      | stop => rfl
      | node e c k =>
          simp [subtree, dualPath, dualTree, ih]

@[simp] theorem dualTree_eq_stop {t : FiniteTree ι} :
    dualTree t = .stop ↔ t = .stop := by
  cases t <;> simp [dualTree]

/-- Complete-run paths, including arrival at a leaf, dualize exactly. -/
@[simp] theorem runPath_dualTree (t : FiniteTree ι) (p : List (Bool × Bool))
    (ν : Set (ι × Bool)) :
    RunPath (dualTree t) p ν ↔ RunPath t (dualPath p) νᶜ := by
  simp [RunPath]

/-- Complete-run decidability is transported to the answer-dual tree. -/
theorem decides_dualTree {t : FiniteTree ι} {A : Set (Set ι)}
    (h : Decides t A) : Decides (dualTree t) (dualEvent A) := by
  intro ν p hν η hη
  have H := h ((runPath_dualTree t p ν).1 hν) ((runPath_dualTree t p η).1 hη)
  simpa [dualEvent] using H

@[simp] theorem dualEvent_inter (A D : Set (Set ι)) :
    dualEvent (A ∩ D) = dualEvent A ∩ dualEvent D := by
  ext ω
  simp [dualEvent]

/-- **Gladkov Theorem 5.2, decreasing-refinement case.**  There is no
upper- or lower-closed premise on either `A` or `B`. -/
theorem continuation_hk_sq_of_isLowerSet [Finite ι] (q : ι → unitInterval)
    (t₁ t₂ : FiniteTree ι) (hcont : Continues t₁ t₂) (hS : AllS t₁)
    (hf₁ : WellFormed t₁) (hf₂ : WellFormed t₂)
    {A B D : Set (Set ι)} (hdec₁ : Decides t₁ A) (hdec₂ : Decides t₂ B)
    (hBD : B = A ∩ D) (hD : IsLowerSet D) :
    prodBernoulli q B ^ 2 ≤ prodBernoulli q A *
      prodBernoulli (twoProfile q) (joint t₂ B B) := by
  have h := continuation_hk_sq_of_isUpperSet (fun i => unitInterval.symm (q i))
    (dualTree t₁) (dualTree t₂) (continues_dualTree hcont) (allS_dualTree hS)
    (fresh_dualTree hf₁) (fresh_dualTree hf₂)
    (A := dualEvent A) (B := dualEvent B) (D := dualEvent D)
    (decides_dualTree hdec₁) (decides_dualTree hdec₂)
    (by rw [← dualEvent_inter, ← hBD])
    (by simpa [dualEvent] using isUpperSet_preimage_compl hD)
  simpa only [prodBernoulli_dualEvent, prodBernoulli_joint_dualTree] using h

/-- Literal ratio form of the decreasing-refinement continuation inequality. -/
theorem continuation_hk_of_isLowerSet [Finite ι] (q : ι → unitInterval)
    (t₁ t₂ : FiniteTree ι) (hcont : Continues t₁ t₂) (hS : AllS t₁)
    (hf₁ : WellFormed t₁) (hf₂ : WellFormed t₂)
    {A B D : Set (Set ι)} (hdec₁ : Decides t₁ A) (hdec₂ : Decides t₂ B)
    (hBD : B = A ∩ D) (hD : IsLowerSet D) :
    prodBernoulli q B ^ 2 / prodBernoulli q A ≤
      prodBernoulli (twoProfile q) (joint t₂ B B) := by
  have h := continuation_hk_of_isUpperSet (fun i => unitInterval.symm (q i))
    (dualTree t₁) (dualTree t₂) (continues_dualTree hcont) (allS_dualTree hS)
    (fresh_dualTree hf₁) (fresh_dualTree hf₂)
    (A := dualEvent A) (B := dualEvent B) (D := dualEvent D)
    (decides_dualTree hdec₁) (decides_dualTree hdec₂)
    (by rw [← dualEvent_inter, ← hBD])
    (by simpa [dualEvent] using isUpperSet_preimage_compl hD)
  simpa only [prodBernoulli_dualEvent, prodBernoulli_joint_dualTree] using h

/-- Full finite-tree form of Gladkov Theorem 5.2: the refinement event can be
increasing or decreasing. -/
theorem continuation_hk_sq_of_isUpperSet_or_isLowerSet [Finite ι]
    (q : ι → unitInterval) (t₁ t₂ : FiniteTree ι) (hcont : Continues t₁ t₂)
    (hS : AllS t₁) (hf₁ : WellFormed t₁) (hf₂ : WellFormed t₂)
    {A B D : Set (Set ι)} (hdec₁ : Decides t₁ A) (hdec₂ : Decides t₂ B)
    (hBD : B = A ∩ D) (hD : IsUpperSet D ∨ IsLowerSet D) :
    prodBernoulli q B ^ 2 ≤ prodBernoulli q A *
      prodBernoulli (twoProfile q) (joint t₂ B B) := by
  rcases hD with hD | hD
  · exact continuation_hk_sq_of_isUpperSet q t₁ t₂ hcont hS hf₁ hf₂
      hdec₁ hdec₂ hBD hD
  · exact continuation_hk_sq_of_isLowerSet q t₁ t₂ hcont hS hf₁ hf₂
      hdec₁ hdec₂ hBD hD

/-- Full ratio form of Gladkov Theorem 5.2 for either monotone alternative. -/
theorem continuation_hk_of_isUpperSet_or_isLowerSet [Finite ι]
    (q : ι → unitInterval) (t₁ t₂ : FiniteTree ι) (hcont : Continues t₁ t₂)
    (hS : AllS t₁) (hf₁ : WellFormed t₁) (hf₂ : WellFormed t₂)
    {A B D : Set (Set ι)} (hdec₁ : Decides t₁ A) (hdec₂ : Decides t₂ B)
    (hBD : B = A ∩ D) (hD : IsUpperSet D ∨ IsLowerSet D) :
    prodBernoulli q B ^ 2 / prodBernoulli q A ≤
      prodBernoulli (twoProfile q) (joint t₂ B B) := by
  rcases hD with hD | hD
  · exact continuation_hk_of_isUpperSet q t₁ t₂ hcont hS hf₁ hf₂
      hdec₁ hdec₂ hBD hD
  · exact continuation_hk_of_isLowerSet q t₁ t₂ hcont hS hf₁ hf₂
      hdec₁ hdec₂ hBD hD

/-- A one-query source leaf decides the nontrivial decreasing event that its
coordinate is closed. -/
theorem decides_leaf_not_mem (e : ι) :
    Decides (leaf e true) {ω | e ∉ ω} := by
  have h := decides_dualTree (t := leaf e true) (A := {ω | e ∈ ω})
    (decides_leaf_mem e)
  simpa [dualTree, dualEvent] using h

/-- Non-vacuity: a zero-query first tree and a genuine one-query continuation
give the lower bound for an arbitrary closed-coordinate event. -/
example [Finite ι] (q : ι → unitInterval) (e : ι) :
    prodBernoulli q {ω | e ∉ ω} ^ 2 ≤ prodBernoulli q Set.univ *
      prodBernoulli (twoProfile q) (joint (leaf e true) {ω | e ∉ ω} {ω | e ∉ ω}) := by
  refine continuation_hk_sq_of_isLowerSet (A := Set.univ) (D := {ω | e ∉ ω})
    q .stop (leaf e true) trivial trivial trivial
    ⟨by simp, fun _ _ => trivial⟩ ?_ ?_ (by simp) ?_
  · intro ν p hν η hη
    simp
  · exact decides_leaf_not_mem e
  · intro ω η hωη hη heω
    exact hη (hωη heω)

end PercLib.GladkovAmalgam.FiniteTree.GladkovCS

set_option linter.hashCommand false

namespace PercLib.GladkovAmalgam.FiniteTree.GladkovCS
#print axioms evalFirst_dualTree
#print axioms prodBernoulli_joint_dualTree
#print axioms runPath_dualTree
#print axioms continuation_hk_sq_of_isLowerSet
#print axioms continuation_hk_of_isLowerSet
#print axioms continuation_hk_sq_of_isUpperSet_or_isLowerSet
#print axioms continuation_hk_of_isUpperSet_or_isLowerSet
#print axioms decides_leaf_not_mem
end PercLib.GladkovAmalgam.FiniteTree.GladkovCS
