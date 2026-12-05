module

public import PercLib.CriticalLRP.TreeExpansion.I416.Defs

/-!
# Counting and evaluation of global compressed atlases
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

open scoped ENNReal BigOperators

open MeasureTheory Measure ProbabilityTheory unitInterval
open PercLib.CriticalLRP
open PercLib.CriticalLRP.Percolation

namespace CompressedAtlas

open PercLib.CriticalLRP (connSet edgeMeasure)
open PercLib.CriticalLRP.TreeExpansion (RTree)
open PercLib.CriticalLRP.TreeExpansion.FivePoint (jointP secondMoment firstMoment)

variable {α : Type} {V : Type*}

/-- The exact factor conservation law at an incoming-factor diagram. -/
theorem g_factor_count {t : RTree α} (m : GMark t) :
    gTau m + 3 * gJoints m + 1 = 2 * t.numLeaves := by
  exact GMark.rec
    (motive_1 := fun t m => gTau m + 3 * gJoints m + 1 = 2 * t.numLeaves)
    (motive_2 := fun t m => uTau m + 3 * uJoints m + 2 = 2 * t.numLeaves)
    (fun a => by simp [gTau, gJoints, RTree.numLeaves])
    (fun ml mr ihl ihr => by
      simp only [gTau, gJoints, RTree.numLeaves_node]
      omega)
    (fun ml mr ihl ihr => by
      simp only [gTau, gJoints, RTree.numLeaves_node]
      omega)
    (fun a => by simp [uTau, uJoints, RTree.numLeaves])
    (fun ml mr ihl ihr => by
      simp only [uTau, uJoints, RTree.numLeaves_node]
      omega)
    m

/-- The exact factor conservation law when the root position is supplied by
an enclosing joint factor. -/
theorem u_factor_count {t : RTree α} (m : UMark t) :
    uTau m + 3 * uJoints m + 2 = 2 * t.numLeaves := by
  exact UMark.rec
    (motive_1 := fun t m => gTau m + 3 * gJoints m + 1 = 2 * t.numLeaves)
    (motive_2 := fun t m => uTau m + 3 * uJoints m + 2 = 2 * t.numLeaves)
    (fun a => by simp [gTau, gJoints, RTree.numLeaves])
    (fun ml mr ihl ihr => by
      simp only [gTau, gJoints, RTree.numLeaves_node]
      omega)
    (fun ml mr ihl ihr => by
      simp only [gTau, gJoints, RTree.numLeaves_node]
      omega)
    (fun a => by simp [uTau, uJoints, RTree.numLeaves])
    (fun ml mr ihl ihr => by
      simp only [uTau, uJoints, RTree.numLeaves_node]
      omega)
    m

/-- The two alternating diagrams together select every internal vertex.  The
second clause is the root-fixed form needed under a joint parent; its hypothesis
says exactly that the parent and child parities differ. -/
theorem parity_joints_sum (current : Bool) (t : RTree α) :
    (gJoints (gParity false current t) + gJoints (gParity true current t) =
      t.numLeaves - 1) ∧
    (∀ select : Bool, current ≠ select →
      uJoints (uParity select current t) + gJoints (gParity (!select) current t) =
        t.numLeaves - 1) := by
  induction t generalizing current with
  | leaf a => simp [gParity, uParity, gJoints, uJoints]
  | node l r ihl ihr =>
    have hlp := RTree.numLeaves_pos l
    have hrp := RTree.numLeaves_pos r
    constructor
    · obtain ⟨-, hcl⟩ := ihl (!current)
      obtain ⟨-, hcr⟩ := ihr (!current)
      have hl := hcl current (by cases current <;> simp)
      have hr := hcr current (by cases current <;> simp)
      cases current <;>
        simp only [gParity, gJoints, RTree.numLeaves_node,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, reduceIte,
          Bool.true_eq_false] at hl hr ⊢ <;>
        omega
    · intro select hne
      obtain ⟨-, hcl⟩ := ihl (!current)
      obtain ⟨-, hcr⟩ := ihr (!current)
      have hl := hcl (!select) (by cases current <;> cases select <;> simp_all)
      have hr := hcr (!select) (by cases current <;> cases select <;> simp_all)
      cases current <;> cases select <;>
        simp only [gParity, uParity, gJoints, uJoints, RTree.numLeaves_node,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, reduceIte,
          Bool.true_eq_false, ne_eq, not_true_eq_false,
          not_false_eq_true] at hl hr hne ⊢ <;>
        omega

/-- The row sum of the canonical two-point function. -/
theorem conn_row_sum [Countable V] [AddCommGroup V] [DecidableEq V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (p : V) :
    (∑' y : V, edgeMeasure π (connSet p y)) =
      PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π 0 := by
  calc
    (∑' y : V, edgeMeasure π (connSet p y)) =
        ∑' y : V, PercLib.Percolation.Bond.tau π p y :=
      tsum_congr fun y => HubJointEval.edgeMeasure_connSet_eq_tau π p y
    _ = PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π 0 :=
      HubJointEval.tau_row_sum π hq p

/-- Tonelli and factorization in the form of a joint node with two residual
root-fixed subtrees. -/
theorem tsum_four_factor [Countable V] {ι κ : Type*}
    (F : V → V → ℝ≥0∞) (A : ι → V → ℝ≥0∞) (B : κ → V → ℝ≥0∞) :
    (∑' i : ι, ∑' j : κ, ∑' u : V, ∑' v : V, F u v * A i u * B j v) =
      ∑' u : V, ∑' v : V, F u v * ((∑' i : ι, A i u) * (∑' j : κ, B j v)) := by
  have h1 : (∑' i : ι, ∑' j : κ, ∑' u : V, ∑' v : V, F u v * A i u * B j v) =
      ∑' i : ι, ∑' u : V, ∑' v : V, ∑' j : κ, F u v * A i u * B j v := by
    refine tsum_congr fun i => ?_
    calc
      (∑' j : κ, ∑' u : V, ∑' v : V, F u v * A i u * B j v) =
          ∑' u : V, ∑' j : κ, ∑' v : V, F u v * A i u * B j v :=
        ENNReal.tsum_comm
      _ = ∑' u : V, ∑' v : V, ∑' j : κ, F u v * A i u * B j v :=
        tsum_congr fun u => ENNReal.tsum_comm
  have h2 : (∑' i : ι, ∑' u : V, ∑' v : V, ∑' j : κ, F u v * A i u * B j v) =
      ∑' u : V, ∑' v : V, ∑' i : ι, ∑' j : κ, F u v * A i u * B j v := by
    calc
      (∑' i : ι, ∑' u : V, ∑' v : V, ∑' j : κ, F u v * A i u * B j v) =
          ∑' u : V, ∑' i : ι, ∑' v : V, ∑' j : κ, F u v * A i u * B j v :=
        ENNReal.tsum_comm
      _ = ∑' u : V, ∑' v : V, ∑' i : ι, ∑' j : κ, F u v * A i u * B j v :=
        tsum_congr fun u => ENNReal.tsum_comm
  rw [h1, h2]
  refine tsum_congr fun u => tsum_congr fun v => ?_
  calc
    (∑' i : ι, ∑' j : κ, F u v * A i u * B j v) =
        ∑' i : ι, (F u v * A i u) * (∑' j : κ, B j v) := by
      refine tsum_congr fun i => ?_
      exact ENNReal.tsum_mul_left
    _ = (∑' i : ι, F u v * A i u) * (∑' j : κ, B j v) :=
      ENNReal.tsum_mul_right
    _ = F u v * ((∑' i : ι, A i u) * (∑' j : κ, B j v)) := by
      rw [ENNReal.tsum_mul_left, mul_assoc]

section Evaluation

variable [DecidableEq V] [Countable V]

private theorem eval_g_leaf (π : Sym2 V → unitInterval) (x0 : V)
    (hrow : ∀ p : V, (∑' y : V, edgeMeasure π (connSet p y)) = firstMoment π x0)
    (a : α) (p : V) :
    (∑' y : (RTree.leaf a).LeafPos → V, gWeight π (GMark.leaf a) y p) =
      (secondMoment π x0) ^ gJoints (GMark.leaf a) *
        (PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π x0) ^
          gTau (GMark.leaf a) := by
  simp only [gWeight, gJoints, gTau, pow_zero, pow_one, one_mul]
  calc
    (∑' y : (RTree.leaf a).LeafPos → V, edgeMeasure π (connSet p (y PUnit.unit))) =
        ∑' z : V, edgeMeasure π (connSet p z) :=
      Equiv.tsum_eq (Equiv.funUnique PUnit V) (fun z => edgeMeasure π (connSet p z))
    _ = PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π x0 :=
      hrow p

private theorem eval_u_leaf (a : α) (p : V) :
    (∑' y : (RTree.leaf a).LeafPos → V,
        if p = y PUnit.unit then (1 : ℝ≥0∞) else 0) = 1 := by
  calc
    (∑' y : (RTree.leaf a).LeafPos → V, if p = y PUnit.unit then 1 else 0) =
        ∑' z : V, if p = z then (1 : ℝ≥0∞) else 0 :=
      Equiv.tsum_eq (Equiv.funUnique PUnit V) (fun z => if p = z then 1 else 0)
    _ = 1 := by
      refine (tsum_eq_single p ?_).trans (by simp)
      intro z hz
      simp only [ite_eq_right_iff]
      intro hp
      exact False.elim (hz hp.symm)

private theorem eval_g_node (π : Sym2 V → unitInterval)
    (x0 : V) (hrow : ∀ p : V, (∑' y : V, edgeMeasure π (connSet p y)) = firstMoment π x0)
    {l r : RTree α} (ml : GMark l) (mr : GMark r)
    (ihl : ∀ p : V, (∑' y : l.LeafPos → V, gWeight π ml y p) =
      (secondMoment π x0) ^ gJoints ml *
        (PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π x0) ^ gTau ml)
    (ihr : ∀ p : V, (∑' y : r.LeafPos → V, gWeight π mr y p) =
      (secondMoment π x0) ^ gJoints mr *
        (PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π x0) ^ gTau mr)
    (p : V) :
    (∑' y : (RTree.node l r).LeafPos → V, gWeight π (GMark.node ml mr) y p) =
      (secondMoment π x0) ^ gJoints (GMark.node ml mr) *
        (PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π x0) ^
          gTau (GMark.node ml mr) := by
  have hsplit : (∑' y : (RTree.node l r).LeafPos → V,
        gWeight π (GMark.node ml mr) y p) =
      ∑' z : ((l.LeafPos → V) × (r.LeafPos → V)), ∑' w : V,
        edgeMeasure π (connSet p w) * gWeight π ml z.1 w * gWeight π mr z.2 w := by
    refine (Equiv.tsum_eq
      (Equiv.sumArrowEquivProdArrow l.LeafPos r.LeafPos V).symm
      (fun y => ∑' w : V, edgeMeasure π (connSet p w) *
        gWeight π ml (fun q => y (Sum.inl q)) w *
        gWeight π mr (fun q => y (Sum.inr q)) w)).symm.trans ?_
    exact tsum_congr fun z => rfl
  rw [hsplit, ENNReal.tsum_prod']
  rw [RTree.tsum_tsum_tsum_factor (fun w => edgeMeasure π (connSet p w))
    (fun yl w => gWeight π ml yl w) (fun yr w => gWeight π mr yr w)]
  simp_rw [ihl, ihr, ENNReal.tsum_mul_right, hrow]
  simp only [gJoints, gTau, pow_add, pow_one]
  ring

private theorem eval_g_joint (π : Sym2 V → unitInterval)
    (x0 : V) (hsecond : ∀ p : V, secondMoment π p = secondMoment π x0)
    {l r : RTree α} (ml : UMark l) (mr : UMark r)
    (ihl : ∀ p : V, (∑' y : l.LeafPos → V, uWeight π ml y p) =
      (secondMoment π x0) ^ uJoints ml *
        (PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π x0) ^ uTau ml)
    (ihr : ∀ p : V, (∑' y : r.LeafPos → V, uWeight π mr y p) =
      (secondMoment π x0) ^ uJoints mr *
        (PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π x0) ^ uTau mr)
    (p : V) :
    (∑' y : (RTree.node l r).LeafPos → V, gWeight π (GMark.joint ml mr) y p) =
      (secondMoment π x0) ^ gJoints (GMark.joint ml mr) *
        (PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π x0) ^
          gTau (GMark.joint ml mr) := by
  have hsplit : (∑' y : (RTree.node l r).LeafPos → V,
        gWeight π (GMark.joint ml mr) y p) =
      ∑' z : ((l.LeafPos → V) × (r.LeafPos → V)), ∑' u : V, ∑' v : V,
        jointP π u v p * uWeight π ml z.1 u * uWeight π mr z.2 v := by
    refine (Equiv.tsum_eq
      (Equiv.sumArrowEquivProdArrow l.LeafPos r.LeafPos V).symm
      (fun y => ∑' u : V, ∑' v : V, jointP π u v p *
        uWeight π ml (fun q => y (Sum.inl q)) u *
        uWeight π mr (fun q => y (Sum.inr q)) v)).symm.trans ?_
    exact tsum_congr fun z => rfl
  rw [hsplit, ENNReal.tsum_prod']
  rw [tsum_four_factor (fun u v => jointP π u v p)
    (fun yl u => uWeight π ml yl u) (fun yr v => uWeight π mr yr v)]
  simp_rw [ihl, ihr, ENNReal.tsum_mul_right]
  rw [← PercLib.CriticalLRP.TreeExpansion.FivePoint.secondMoment_eq π p,
    hsecond p]
  simp only [gJoints, gTau, pow_add, pow_one]
  ring

private theorem eval_u_node (π : Sym2 V → unitInterval) (x0 : V)
    {l r : RTree α} (ml : GMark l) (mr : GMark r)
    (ihl : ∀ p : V, (∑' y : l.LeafPos → V, gWeight π ml y p) =
      (secondMoment π x0) ^ gJoints ml *
        (PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π x0) ^ gTau ml)
    (ihr : ∀ p : V, (∑' y : r.LeafPos → V, gWeight π mr y p) =
      (secondMoment π x0) ^ gJoints mr *
        (PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π x0) ^ gTau mr)
    (p : V) :
    (∑' y : (RTree.node l r).LeafPos → V, uWeight π (UMark.node ml mr) y p) =
      (secondMoment π x0) ^ uJoints (UMark.node ml mr) *
        (PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π x0) ^
          uTau (UMark.node ml mr) := by
  have hsplit : (∑' y : (RTree.node l r).LeafPos → V,
        uWeight π (UMark.node ml mr) y p) =
      ∑' z : ((l.LeafPos → V) × (r.LeafPos → V)),
        gWeight π ml z.1 p * gWeight π mr z.2 p := by
    refine (Equiv.tsum_eq
      (Equiv.sumArrowEquivProdArrow l.LeafPos r.LeafPos V).symm
      (fun y => gWeight π ml (fun q => y (Sum.inl q)) p *
        gWeight π mr (fun q => y (Sum.inr q)) p)).symm.trans ?_
    exact tsum_congr fun z => rfl
  rw [hsplit, ENNReal.tsum_prod']
  calc
    (∑' yl : l.LeafPos → V, ∑' yr : r.LeafPos → V,
        gWeight π ml yl p * gWeight π mr yr p) =
        ∑' yl : l.LeafPos → V, gWeight π ml yl p *
          (∑' yr : r.LeafPos → V, gWeight π mr yr p) :=
      tsum_congr fun yl => ENNReal.tsum_mul_left
    _ = (∑' yl : l.LeafPos → V, gWeight π ml yl p) *
        (∑' yr : r.LeafPos → V, gWeight π mr yr p) := ENNReal.tsum_mul_right
    _ = (secondMoment π x0) ^ uJoints (UMark.node ml mr) *
        (PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π x0) ^
          uTau (UMark.node ml mr) := by
      simp_rw [ihl, ihr]
      simp only [uJoints, uTau, pow_add]
      ring

/-- Exact summed evaluation of a compressed atlas. -/
theorem g_tsum_weight (π : Sym2 V → unitInterval) (x0 : V)
    (hrow : ∀ p : V, (∑' y : V, edgeMeasure π (connSet p y)) = firstMoment π x0)
    (hsecond : ∀ p : V, secondMoment π p = secondMoment π x0)
    {t : RTree α} (m : GMark t) (p : V) :
    (∑' y : t.LeafPos → V, gWeight π m y p) =
      (secondMoment π x0) ^ gJoints m *
        (PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π x0) ^ gTau m := by
  exact GMark.rec
    (motive_1 := fun t m => ∀ p : V, (∑' y : t.LeafPos → V, gWeight π m y p) =
      (secondMoment π x0) ^ gJoints m *
        (PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π x0) ^ gTau m)
    (motive_2 := fun t m => ∀ p : V, (∑' y : t.LeafPos → V, uWeight π m y p) =
      (secondMoment π x0) ^ uJoints m *
        (PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π x0) ^ uTau m)
    (fun a => by
      intro p
      exact eval_g_leaf π x0 hrow a p)
    (fun ml mr ihl ihr => by
      intro p
      exact eval_g_node π x0 hrow ml mr ihl ihr p)
    (fun ml mr ihl ihr => by
      intro p
      exact eval_g_joint π x0 hsecond ml mr ihl ihr p)
    (fun a => by
      intro p
      simpa only [uWeight, uJoints, uTau, pow_zero, one_mul] using eval_u_leaf a p)
    (fun ml mr ihl ihr => by
      intro p
      exact eval_u_node π x0 ml mr ihl ihr p)
    m p

/-- Root-fixed form of `g_tsum_weight`. -/
theorem u_tsum_weight (π : Sym2 V → unitInterval) (x0 : V)
    (hrow : ∀ p : V, (∑' y : V, edgeMeasure π (connSet p y)) = firstMoment π x0)
    (hsecond : ∀ p : V, secondMoment π p = secondMoment π x0)
    {t : RTree α} (m : UMark t) (p : V) :
    (∑' y : t.LeafPos → V, uWeight π m y p) =
      (secondMoment π x0) ^ uJoints m *
        (PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π x0) ^ uTau m := by
  exact UMark.rec
    (motive_1 := fun t m => ∀ p : V, (∑' y : t.LeafPos → V, gWeight π m y p) =
      (secondMoment π x0) ^ gJoints m *
        (PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π x0) ^ gTau m)
    (motive_2 := fun t m => ∀ p : V, (∑' y : t.LeafPos → V, uWeight π m y p) =
      (secondMoment π x0) ^ uJoints m *
        (PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π x0) ^ uTau m)
    (fun a => by
      intro p
      exact eval_g_leaf π x0 hrow a p)
    (fun ml mr ihl ihr => by
      intro p
      exact eval_g_node π x0 hrow ml mr ihl ihr p)
    (fun ml mr ihl ihr => by
      intro p
      exact eval_g_joint π x0 hsecond ml mr ihl ihr p)
    (fun a => by
      intro p
      simpa only [uWeight, uJoints, uTau, pow_zero, one_mul] using eval_u_leaf a p)
    (fun ml mr ihl ihr => by
      intro p
      exact eval_u_node π x0 ml mr ihl ihr p)
    m p

end Evaluation

section Measure

variable [DecidableEq V] [Countable V]

/-- Global compressed events are increasing. -/
theorem gEvent_upper {t : RTree α} (m : GMark t) (y : t.LeafPos → V) (p : V) :
    IsUpperSet (gEvent m y p) := by
  cases m with
  | leaf a => exact PercLib.CriticalLRP.isUpper_connSet _ _
  | node ml mr =>
      exact isUpperSet_iUnion fun w => Percolation.disjFam_upper _
  | joint ml mr =>
      exact isUpperSet_iUnion fun u => isUpperSet_iUnion fun v =>
        Percolation.disjFam_upper _

@[inherit_doc gEvent_upper]
theorem uEvent_upper {t : RTree α} (m : UMark t) (y : t.LeafPos → V) (p : V) :
    IsUpperSet (uEvent m y p) := by
  cases m with
  | leaf a =>
      by_cases h : p = y PUnit.unit
      · simpa [uEvent, h] using (isUpperSet_univ : IsUpperSet (Set.univ : Set (Config V)))
      · simpa [uEvent, h] using (isUpperSet_empty : IsUpperSet (∅ : Set (Config V)))
  | node ml mr => exact Percolation.disjFam_upper _

/-- Every realization of a global compressed event has a finite open witness. -/
theorem gEvent_finiteWitness {t : RTree α} (m : GMark t) (y : t.LeafPos → V) (p : V) :
    Percolation.FiniteWitness (gEvent m y p) := by
  intro ω hω
  cases m with
  | leaf a => exact PercLib.CriticalLRP.finiteWitness_connSet _ _ ω hω
  | node ml mr =>
      simp only [gEvent, Set.mem_iUnion] at hω
      obtain ⟨w, hω⟩ := hω
      obtain ⟨s, hs, hmem⟩ := Percolation.disjFam_finiteWitness _ ω hω
      exact ⟨s, hs, Set.mem_iUnion.mpr ⟨w, hmem⟩⟩
  | joint ml mr =>
      simp only [gEvent, Set.mem_iUnion] at hω
      obtain ⟨u, v, hω⟩ := hω
      obtain ⟨s, hs, hmem⟩ := Percolation.disjFam_finiteWitness _ ω hω
      exact ⟨s, hs, Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨v, hmem⟩⟩⟩

@[inherit_doc gEvent_finiteWitness]
theorem uEvent_finiteWitness {t : RTree α} (m : UMark t) (y : t.LeafPos → V) (p : V) :
    Percolation.FiniteWitness (uEvent m y p) := by
  intro ω hω
  cases m with
  | leaf a =>
      by_cases h : p = y PUnit.unit
      · refine ⟨∅, by simp, ?_⟩
        simp [uEvent, h]
      · simp [uEvent, h] at hω
  | node ml mr =>
      obtain ⟨s, hs, hmem⟩ := Percolation.disjFam_finiteWitness _ ω hω
      exact ⟨s, hs, hmem⟩

private theorem measure_g_leaf (π : Sym2 V → unitInterval) (a : α)
    (y : (RTree.leaf a).LeafPos → V) (p : V) :
    edgeMeasure π (gEvent (GMark.leaf a) y p) ≤ gWeight π (GMark.leaf a) y p := by
  exact le_rfl

private theorem measure_u_leaf (π : Sym2 V → unitInterval) (a : α)
    (y : (RTree.leaf a).LeafPos → V) (p : V) :
    edgeMeasure π (uEvent (UMark.leaf a) y p) ≤ uWeight π (UMark.leaf a) y p := by
  by_cases h : p = y PUnit.unit <;> simp [uEvent, uWeight, h]

private theorem measure_g_node (π : Sym2 V → unitInterval) (hπ : ∀ e, π e < 1)
    {l r : RTree α} (ml : GMark l) (mr : GMark r)
    (ihl : ∀ (y : l.LeafPos → V) (p : V),
      edgeMeasure π (gEvent ml y p) ≤ gWeight π ml y p)
    (ihr : ∀ (y : r.LeafPos → V) (p : V),
      edgeMeasure π (gEvent mr y p) ≤ gWeight π mr y p)
    (y : (RTree.node l r).LeafPos → V) (p : V) :
    edgeMeasure π (gEvent (GMark.node ml mr) y p) ≤
      gWeight π (GMark.node ml mr) y p := by
  simp only [gEvent, gWeight]
  refine (measure_iUnion_le fun w => _).trans (ENNReal.tsum_le_tsum fun w => ?_)
  have hbk := Percolation.bk_disjFam π hπ
    (A := fun i : Fin 3 => ![connSet p w,
      gEvent ml (fun q => y (Sum.inl q)) w,
      gEvent mr (fun q => y (Sum.inr q)) w] i)
    (fun i => by
      fin_cases i
      · exact PercLib.CriticalLRP.isUpper_connSet _ _
      · exact gEvent_upper _ _ _
      · exact gEvent_upper _ _ _)
    (fun i => by
      fin_cases i
      · exact PercLib.CriticalLRP.finiteWitness_connSet _ _
      · exact gEvent_finiteWitness _ _ _
      · exact gEvent_finiteWitness _ _ _)
  refine hbk.trans ?_
  simp only [Fin.prod_univ_three]
  exact mul_le_mul (mul_le_mul le_rfl (ihl _ w) (by simp) (by simp)) (ihr _ w)
    (by simp) (by simp)

private theorem measure_g_joint (π : Sym2 V → unitInterval) (hπ : ∀ e, π e < 1)
    {l r : RTree α} (ml : UMark l) (mr : UMark r)
    (ihl : ∀ (y : l.LeafPos → V) (p : V),
      edgeMeasure π (uEvent ml y p) ≤ uWeight π ml y p)
    (ihr : ∀ (y : r.LeafPos → V) (p : V),
      edgeMeasure π (uEvent mr y p) ≤ uWeight π mr y p)
    (y : (RTree.node l r).LeafPos → V) (p : V) :
    edgeMeasure π (gEvent (GMark.joint ml mr) y p) ≤
      gWeight π (GMark.joint ml mr) y p := by
  simp only [gEvent, gWeight]
  refine (measure_iUnion_le fun u => _).trans (ENNReal.tsum_le_tsum fun u => ?_)
  refine (measure_iUnion_le fun v => _).trans (ENNReal.tsum_le_tsum fun v => ?_)
  have hbk := Percolation.bk_disjFam π hπ
    (A := fun i : Fin 3 => ![HubJointEval.hubPairJoint u v p,
      uEvent ml (fun q => y (Sum.inl q)) u,
      uEvent mr (fun q => y (Sum.inr q)) v] i)
    (fun i => by
      fin_cases i
      · exact HubJointEval.isUpperSet_hubPairJoint _ _ _
      · exact uEvent_upper _ _ _
      · exact uEvent_upper _ _ _)
    (fun i => by
      fin_cases i
      · exact HubJointEval.finiteWitness_hubPairJoint _ _ _
      · exact uEvent_finiteWitness _ _ _
      · exact uEvent_finiteWitness _ _ _)
  refine hbk.trans ?_
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← HubJointEval.jointP_eq_edgeMeasure_hubPairJoint]
  exact mul_le_mul (mul_le_mul le_rfl (ihl _ u) (by simp) (by simp)) (ihr _ v)
    (by simp) (by simp)

private theorem measure_u_node (π : Sym2 V → unitInterval) (hπ : ∀ e, π e < 1)
    {l r : RTree α} (ml : GMark l) (mr : GMark r)
    (ihl : ∀ (y : l.LeafPos → V) (p : V),
      edgeMeasure π (gEvent ml y p) ≤ gWeight π ml y p)
    (ihr : ∀ (y : r.LeafPos → V) (p : V),
      edgeMeasure π (gEvent mr y p) ≤ gWeight π mr y p)
    (y : (RTree.node l r).LeafPos → V) (p : V) :
    edgeMeasure π (uEvent (UMark.node ml mr) y p) ≤
      uWeight π (UMark.node ml mr) y p := by
  have hbk := Percolation.bk_disjFam π hπ
    (A := fun i : Fin 2 =>
      ![gEvent ml (fun q => y (Sum.inl q)) p,
        gEvent mr (fun q => y (Sum.inr q)) p] i)
    (fun i => by
      fin_cases i
      · exact gEvent_upper _ _ _
      · exact gEvent_upper _ _ _)
    (fun i => by
      fin_cases i
      · exact gEvent_finiteWitness _ _ _
      · exact gEvent_finiteWitness _ _ _)
  refine hbk.trans ?_
  simp only [uWeight, Fin.prod_univ_two]
  exact mul_le_mul (ihl _ p) (ihr _ p) (by simp) (by simp)

/-- Canonical BK bounds every compressed event by its evaluated numeric weight. -/
theorem measure_gEvent_le_gWeight (π : Sym2 V → unitInterval) (hπ : ∀ e, π e < 1)
    {t : RTree α} (m : GMark t) (y : t.LeafPos → V) (p : V) :
    edgeMeasure π (gEvent m y p) ≤ gWeight π m y p := by
  exact GMark.rec
    (motive_1 := fun t m => ∀ (y : t.LeafPos → V) (p : V),
      edgeMeasure π (gEvent m y p) ≤ gWeight π m y p)
    (motive_2 := fun t m => ∀ (y : t.LeafPos → V) (p : V),
      edgeMeasure π (uEvent m y p) ≤ uWeight π m y p)
    (fun a => by intro y p; exact measure_g_leaf π a y p)
    (fun ml mr ihl ihr => by intro y p; exact measure_g_node π hπ ml mr ihl ihr y p)
    (fun ml mr ihl ihr => by intro y p; exact measure_g_joint π hπ ml mr ihl ihr y p)
    (fun a => by intro y p; exact measure_u_leaf π a y p)
    (fun ml mr ihl ihr => by intro y p; exact measure_u_node π hπ ml mr ihl ihr y p)
    m y p

@[inherit_doc measure_gEvent_le_gWeight]
theorem measure_uEvent_le_uWeight (π : Sym2 V → unitInterval) (hπ : ∀ e, π e < 1)
    {t : RTree α} (m : UMark t) (y : t.LeafPos → V) (p : V) :
    edgeMeasure π (uEvent m y p) ≤ uWeight π m y p := by
  exact UMark.rec
    (motive_1 := fun t m => ∀ (y : t.LeafPos → V) (p : V),
      edgeMeasure π (gEvent m y p) ≤ gWeight π m y p)
    (motive_2 := fun t m => ∀ (y : t.LeafPos → V) (p : V),
      edgeMeasure π (uEvent m y p) ≤ uWeight π m y p)
    (fun a => by intro y p; exact measure_g_leaf π a y p)
    (fun ml mr ihl ihr => by intro y p; exact measure_g_node π hπ ml mr ihl ihr y p)
    (fun ml mr ihl ihr => by intro y p; exact measure_g_joint π hπ ml mr ihl ihr y p)
    (fun a => by intro y p; exact measure_u_leaf π a y p)
    (fun ml mr ihl ihr => by intro y p; exact measure_u_node π hπ ml mr ihl ihr y p)
    m y p

end Measure

section RealizationSplit

open CanonAtlas
open PercLib.CriticalLRP.TreeExpansion.Real

variable [DecidableEq V] [Countable V] [DecidableEq α]

private theorem canon_phi_eq {l r : RTree α} (φ : (RTree.node l r).IPos → V) :
    φ = pushPhi (nodeCentre φ) (leftPhi φ) (rightPhi φ) := by
  funext u
  rcases u with (u | u | ⟨⟩) <;> rfl

/-- Split the left sub-atlas out of a binary canonical realization. -/
theorem canon_left_realization {l r : RTree α} {ω : Config V} {y : α → V} {c : V}
    {φ : (RTree.node l r).IPos → V} {W : AEdge (RTree.node l r) → Finset (Sym2 V)}
    (h : IsCanonRealization ω y c φ W) :
    IsCanonRealization ω y (nodeCentre φ) (leftPhi φ) (leftWit W) := by
  rw [canon_phi_eq φ] at h
  refine { subset := ?_, disjoint := ?_, conn := ?_ }
  · intro a
    exact h.subset (aedgeSumInv (Sum.inl a))
  · intro a b hab
    apply h.disjoint
    intro hidx
    apply hab
    have hs : (Sum.inl a : AEdge l ⊕ AEdge r ⊕ PUnit) = Sum.inl b := by
      rw [← aedgeSumFun_inv (Sum.inl a), ← aedgeSumFun_inv (Sum.inl b)]
      exact congrArg aedgeSumFun hidx
    exact Sum.inl.inj hs
  · intro a
    have hc := h.conn (aedgeSumInv (Sum.inl a))
    rw [srcPos_piece_inl, dstPos_piece_inl] at hc
    exact hc

/-- Split the right sub-atlas out of a binary canonical realization. -/
theorem canon_right_realization {l r : RTree α} {ω : Config V} {y : α → V} {c : V}
    {φ : (RTree.node l r).IPos → V} {W : AEdge (RTree.node l r) → Finset (Sym2 V)}
    (h : IsCanonRealization ω y c φ W) :
    IsCanonRealization ω y (nodeCentre φ) (rightPhi φ) (rightWit W) := by
  rw [canon_phi_eq φ] at h
  refine { subset := ?_, disjoint := ?_, conn := ?_ }
  · intro a
    exact h.subset (aedgeSumInv (Sum.inr (Sum.inl a)))
  · intro a b hab
    apply h.disjoint
    intro hidx
    apply hab
    have hs : (Sum.inr (Sum.inl a) : AEdge l ⊕ AEdge r ⊕ PUnit) =
        Sum.inr (Sum.inl b) := by
      rw [← aedgeSumFun_inv (Sum.inr (Sum.inl a)),
        ← aedgeSumFun_inv (Sum.inr (Sum.inl b))]
      exact congrArg aedgeSumFun hidx
    exact Sum.inl.inj (Sum.inr.inj hs)
  · intro a
    have hc := h.conn (aedgeSumInv (Sum.inr (Sum.inl a)))
    rw [srcPos_piece_inr_inl, dstPos_piece_inr_inl] at hc
    exact hc

/-- The root-edge witness of a binary canonical realization. -/
theorem canon_parent_connection {l r : RTree α} {ω : Config V} {y : α → V} {c : V}
    {φ : (RTree.node l r).IPos → V} {W : AEdge (RTree.node l r) → Finset (Sym2 V)}
    (h : IsCanonRealization ω y c φ W) :
    Connects (parentWit W : Set (Sym2 V)) c (nodeCentre φ) := by
  rw [canon_phi_eq φ] at h
  have hc := h.conn (aedgeSumInv (Sum.inr (Sum.inr PUnit.unit)))
  rw [srcPos_piece_none, dstPos_piece_none] at hc
  exact hc

/-- Full and root-fixed supports remain inside the realized configuration. -/
theorem atlasSupport_subset {t : RTree α} {ω : Config V} {y : α → V} {c : V}
    {φ : t.IPos → V} {W : AEdge t → Finset (Sym2 V)}
    (h : IsCanonRealization ω y c φ W) :
    (atlasSupport W : Set (Sym2 V)) ⊆ ω := by
  intro e he
  obtain ⟨a, -, ha⟩ := Finset.mem_sup.mp he
  exact h.subset a ha

@[inherit_doc atlasSupport_subset]
theorem atlasBodySupport_subset {t : RTree α} {ω : Config V} {y : α → V} {c : V}
    {φ : t.IPos → V} {W : AEdge t → Finset (Sym2 V)}
    (h : IsCanonRealization ω y c φ W) :
    (atlasBodySupport W : Set (Sym2 V)) ⊆ ω := by
  intro e he
  obtain ⟨a, -, ha⟩ := Finset.mem_sup.mp he
  exact h.subset a ha

private theorem atlasBody_subset_support {t : RTree α}
    (W : AEdge t → Finset (Sym2 V)) : atlasBodySupport W ⊆ atlasSupport W := by
  intro e he
  obtain ⟨a, -, ha⟩ := Finset.mem_sup.mp he
  exact Finset.mem_sup.mpr ⟨a, Finset.mem_univ a, ha⟩

private theorem disjoint_mono_finset {A B C D : Finset (Sym2 V)}
    (h : Disjoint A B) (hC : C ⊆ A) (hD : D ⊆ B) : Disjoint C D := by
  refine Finset.disjoint_left.mpr fun e heC heD => ?_
  exact (Finset.disjoint_left.mp h) (hC heC) (hD heD)

/-- The parent witness is disjoint from all left witnesses. -/
theorem parent_disjoint_left {l r : RTree α} {ω : Config V} {y : α → V} {c : V}
    {φ : (RTree.node l r).IPos → V} {W : AEdge (RTree.node l r) → Finset (Sym2 V)}
    (h : IsCanonRealization ω y c φ W) :
    Disjoint (parentWit W) (atlasSupport (leftWit W)) := by
  refine Finset.disjoint_left.mpr fun e he0 heL => ?_
  obtain ⟨a, -, ha⟩ := Finset.mem_sup.mp heL
  have hne : (aedgeSumInv (Sum.inr (Sum.inr PUnit.unit)) : AEdge (RTree.node l r)) ≠
      aedgeSumInv (Sum.inl a) := by
    intro heq
    have hs : (Sum.inr (Sum.inr PUnit.unit) : AEdge l ⊕ AEdge r ⊕ PUnit) =
        Sum.inl a := by
      rw [← aedgeSumFun_inv (Sum.inr (Sum.inr PUnit.unit)),
        ← aedgeSumFun_inv (Sum.inl a)]
      exact congrArg aedgeSumFun heq
    cases hs
  exact (Finset.disjoint_left.mp (h.disjoint _ _ hne)) he0 ha

/-- The parent witness is disjoint from all right witnesses. -/
theorem parent_disjoint_right {l r : RTree α} {ω : Config V} {y : α → V} {c : V}
    {φ : (RTree.node l r).IPos → V} {W : AEdge (RTree.node l r) → Finset (Sym2 V)}
    (h : IsCanonRealization ω y c φ W) :
    Disjoint (parentWit W) (atlasSupport (rightWit W)) := by
  refine Finset.disjoint_left.mpr fun e he0 heR => ?_
  obtain ⟨a, -, ha⟩ := Finset.mem_sup.mp heR
  have hne : (aedgeSumInv (Sum.inr (Sum.inr PUnit.unit)) : AEdge (RTree.node l r)) ≠
      aedgeSumInv (Sum.inr (Sum.inl a)) := by
    intro heq
    have hs : (Sum.inr (Sum.inr PUnit.unit) : AEdge l ⊕ AEdge r ⊕ PUnit) =
        Sum.inr (Sum.inl a) := by
      rw [← aedgeSumFun_inv (Sum.inr (Sum.inr PUnit.unit)),
        ← aedgeSumFun_inv (Sum.inr (Sum.inl a))]
      exact congrArg aedgeSumFun heq
    cases hs
  exact (Finset.disjoint_left.mp (h.disjoint _ _ hne)) he0 ha

/-- Left and right witness supports are disjoint. -/
theorem left_disjoint_right {l r : RTree α} {ω : Config V} {y : α → V} {c : V}
    {φ : (RTree.node l r).IPos → V} {W : AEdge (RTree.node l r) → Finset (Sym2 V)}
    (h : IsCanonRealization ω y c φ W) :
    Disjoint (atlasSupport (leftWit W)) (atlasSupport (rightWit W)) := by
  refine Finset.disjoint_left.mpr fun e heL heR => ?_
  obtain ⟨a, -, ha⟩ := Finset.mem_sup.mp heL
  obtain ⟨b, -, hb⟩ := Finset.mem_sup.mp heR
  have hne : (aedgeSumInv (Sum.inl a) : AEdge (RTree.node l r)) ≠
      aedgeSumInv (Sum.inr (Sum.inl b)) := by
    intro heq
    have hs : (Sum.inl a : AEdge l ⊕ AEdge r ⊕ PUnit) = Sum.inr (Sum.inl b) := by
      rw [← aedgeSumFun_inv (Sum.inl a), ← aedgeSumFun_inv (Sum.inr (Sum.inl b))]
      exact congrArg aedgeSumFun heq
    cases hs
  exact (Finset.disjoint_left.mp (h.disjoint _ _ hne)) ha hb

/-- After absorbing a child's root edge into a joint parent, its remaining body
is disjoint from that root edge. -/
theorem leftRoot_disjoint_body {l r : RTree α} {ω : Config V} {y : α → V} {c : V}
    {φ : (RTree.node l r).IPos → V} {W : AEdge (RTree.node l r) → Finset (Sym2 V)}
    (h : IsCanonRealization ω y c φ W) :
    Disjoint (leftRootWit W) (atlasBodySupport (leftWit W)) := by
  have hL := canon_left_realization h
  refine Finset.disjoint_left.mpr fun e he0 heB => ?_
  obtain ⟨a, ha, hea⟩ := Finset.mem_sup.mp heB
  have hane : (Sum.inr PUnit.unit : AEdge _) ≠ a :=
    (Finset.mem_erase.mp ha).1.symm
  exact (Finset.disjoint_left.mp (hL.disjoint _ _ hane)) he0 hea

/-- Right-root counterpart of `leftRoot_disjoint_body`. -/
theorem rightRoot_disjoint_body {l r : RTree α} {ω : Config V} {y : α → V} {c : V}
    {φ : (RTree.node l r).IPos → V} {W : AEdge (RTree.node l r) → Finset (Sym2 V)}
    (h : IsCanonRealization ω y c φ W) :
    Disjoint (rightRootWit W) (atlasBodySupport (rightWit W)) := by
  have hR := canon_right_realization h
  refine Finset.disjoint_left.mpr fun e he0 heB => ?_
  obtain ⟨a, ha, hea⟩ := Finset.mem_sup.mp heB
  have hane : (Sum.inr PUnit.unit : AEdge _) ≠ a :=
    (Finset.mem_erase.mp ha).1.symm
  exact (Finset.disjoint_left.mp (hR.disjoint _ _ hane)) he0 hea

private theorem leftRoot_subset_support {l r : RTree α}
    (W : AEdge (RTree.node l r) → Finset (Sym2 V)) :
    leftRootWit W ⊆ atlasSupport (leftWit W) := by
  intro e he
  exact Finset.mem_sup.mpr ⟨Sum.inr PUnit.unit, Finset.mem_univ _, he⟩

private theorem rightRoot_subset_support {l r : RTree α}
    (W : AEdge (RTree.node l r) → Finset (Sym2 V)) :
    rightRootWit W ⊆ atlasSupport (rightWit W) := by
  intro e he
  exact Finset.mem_sup.mpr ⟨Sum.inr PUnit.unit, Finset.mem_univ _, he⟩

/-- Combined disjointness of the three star arms and the two child bodies. -/
theorem joint_disjoint_left {l r : RTree α} {ω : Config V} {y : α → V} {c : V}
    {φ : (RTree.node l r).IPos → V} {W : AEdge (RTree.node l r) → Finset (Sym2 V)}
    (h : IsCanonRealization ω y c φ W) :
    Disjoint (parentWit W ∪ leftRootWit W ∪ rightRootWit W)
      (atlasBodySupport (leftWit W)) := by
  have hp := disjoint_mono_finset (parent_disjoint_left h) (fun _ => id)
    (atlasBody_subset_support (leftWit W))
  have hl := leftRoot_disjoint_body h
  have hr : Disjoint (rightRootWit W) (atlasBodySupport (leftWit W)) :=
    disjoint_mono_finset (left_disjoint_right h).symm (rightRoot_subset_support W)
      (atlasBody_subset_support _)
  exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hp, hl⟩, hr⟩

/-- Right-body counterpart of `joint_disjoint_left`. -/
theorem joint_disjoint_right {l r : RTree α} {ω : Config V} {y : α → V} {c : V}
    {φ : (RTree.node l r).IPos → V} {W : AEdge (RTree.node l r) → Finset (Sym2 V)}
    (h : IsCanonRealization ω y c φ W) :
    Disjoint (parentWit W ∪ leftRootWit W ∪ rightRootWit W)
      (atlasBodySupport (rightWit W)) := by
  have hp := disjoint_mono_finset (parent_disjoint_right h) (fun _ => id)
    (atlasBody_subset_support (rightWit W))
  have hl : Disjoint (leftRootWit W) (atlasBodySupport (rightWit W)) :=
    disjoint_mono_finset (left_disjoint_right h) (leftRoot_subset_support W)
      (atlasBody_subset_support _)
  have hr := rightRoot_disjoint_body h
  exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hp, hl⟩, hr⟩

/-- The two root-fixed child bodies are disjoint. -/
theorem body_disjoint_body {l r : RTree α} {ω : Config V} {y : α → V} {c : V}
    {φ : (RTree.node l r).IPos → V} {W : AEdge (RTree.node l r) → Finset (Sym2 V)}
    (h : IsCanonRealization ω y c φ W) :
    Disjoint (atlasBodySupport (leftWit W)) (atlasBodySupport (rightWit W)) :=
  disjoint_mono_finset (left_disjoint_right h) (atlasBody_subset_support _)
    (atlasBody_subset_support _)

end RealizationSplit

section CompressedCover

open CanonAtlas
open PercLib.CriticalLRP.TreeExpansion.Real

variable [DecidableEq V] [Countable V] [DecidableEq α]

private theorem leftSupport_subset_body {l r : RTree α}
    (W : AEdge (RTree.node l r) → Finset (Sym2 V)) :
    atlasSupport (leftWit W) ⊆ atlasBodySupport W := by
  intro e he
  obtain ⟨a, -, ha⟩ := Finset.mem_sup.mp he
  apply Finset.mem_sup.mpr
  have hne : (aedgeSumInv (Sum.inl a) : AEdge (RTree.node l r)) ≠
      aedgeSumInv (Sum.inr (Sum.inr PUnit.unit)) := by
    intro heq
    have hs : (Sum.inl a : AEdge l ⊕ AEdge r ⊕ PUnit) =
        Sum.inr (Sum.inr PUnit.unit) := by
      rw [← aedgeSumFun_inv (Sum.inl a),
        ← aedgeSumFun_inv (Sum.inr (Sum.inr PUnit.unit))]
      exact congrArg aedgeSumFun heq
    cases hs
  refine ⟨aedgeSumInv (Sum.inl a), ?_, ha⟩
  exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩

private theorem rightSupport_subset_body {l r : RTree α}
    (W : AEdge (RTree.node l r) → Finset (Sym2 V)) :
    atlasSupport (rightWit W) ⊆ atlasBodySupport W := by
  intro e he
  obtain ⟨a, -, ha⟩ := Finset.mem_sup.mp he
  apply Finset.mem_sup.mpr
  have hne : (aedgeSumInv (Sum.inr (Sum.inl a)) : AEdge (RTree.node l r)) ≠
      aedgeSumInv (Sum.inr (Sum.inr PUnit.unit)) := by
    intro heq
    have hs : (Sum.inr (Sum.inl a) : AEdge l ⊕ AEdge r ⊕ PUnit) =
        Sum.inr (Sum.inr PUnit.unit) := by
      rw [← aedgeSumFun_inv (Sum.inr (Sum.inl a)),
        ← aedgeSumFun_inv (Sum.inr (Sum.inr PUnit.unit))]
      exact congrArg aedgeSumFun heq
    cases hs
  refine ⟨aedgeSumInv (Sum.inr (Sum.inl a)), ?_, ha⟩
  exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩

private theorem witness_subset_support {t : RTree α}
    (W : AEdge t → Finset (Sym2 V)) (a : AEdge t) : W a ⊆ atlasSupport W := by
  intro e he
  exact Finset.mem_sup.mpr ⟨a, Finset.mem_univ a, he⟩

private theorem leftSupport_subset_support {l r : RTree α}
    (W : AEdge (RTree.node l r) → Finset (Sym2 V)) :
    atlasSupport (leftWit W) ⊆ atlasSupport W := by
  intro e he
  obtain ⟨a, -, ha⟩ := Finset.mem_sup.mp he
  exact witness_subset_support W (aedgeSumInv (Sum.inl a)) ha

private theorem rightSupport_subset_support {l r : RTree α}
    (W : AEdge (RTree.node l r) → Finset (Sym2 V)) :
    atlasSupport (rightWit W) ⊆ atlasSupport W := by
  intro e he
  obtain ⟨a, -, ha⟩ := Finset.mem_sup.mp he
  exact witness_subset_support W (aedgeSumInv (Sum.inr (Sum.inl a))) ha

private theorem cover_g_leaf {a : α} (y : α → V) (c : V)
    {ω : Config V} {φ : (RTree.leaf a).IPos → V}
    {W : AEdge (RTree.leaf a) → Finset (Sym2 V)}
    (h : IsCanonRealization ω y c φ W) :
    (atlasSupport W : Set (Sym2 V)) ∈ gLabelEvent (GMark.leaf a) y c := by
  apply PercLib.CriticalLRP.isUpper_connSet c (y a) ?_ (h.conn (Sum.inr PUnit.unit))
  intro e he
  exact Finset.mem_sup.mpr ⟨Sum.inr PUnit.unit, Finset.mem_univ _, he⟩

private theorem cover_u_leaf {a : α} (y : α → V)
    {ω : Config V} (c : V) {φ : (RTree.leaf a).IPos → V}
    {W : AEdge (RTree.leaf a) → Finset (Sym2 V)}
    (_h : IsCanonRealization ω y c φ W) :
    (atlasBodySupport W : Set (Sym2 V)) ∈
      uLabelEvent (UMark.leaf a) y (rootPos (RTree.leaf a) φ y) := by
  simp [uLabelEvent, uEvent, rootPos, RTree.leafOfPos]

private theorem cover_g_node {l r : RTree α} (y : α → V)
    (ml : GMark l) (mr : GMark r)
    (ihl : ∀ {ω : Config V} {c : V} {φ : l.IPos → V}
      {W : AEdge l → Finset (Sym2 V)}, IsCanonRealization ω y c φ W →
      (atlasSupport W : Set (Sym2 V)) ∈ gLabelEvent ml y c)
    (ihr : ∀ {ω : Config V} {c : V} {φ : r.IPos → V}
      {W : AEdge r → Finset (Sym2 V)}, IsCanonRealization ω y c φ W →
      (atlasSupport W : Set (Sym2 V)) ∈ gLabelEvent mr y c)
    {ω : Config V} {c : V} {φ : (RTree.node l r).IPos → V}
    {W : AEdge (RTree.node l r) → Finset (Sym2 V)}
    (h : IsCanonRealization ω y c φ W) :
    (atlasSupport W : Set (Sym2 V)) ∈ gLabelEvent (GMark.node ml mr) y c := by
  let w := nodeCentre φ
  let SL := atlasSupport (leftWit W)
  let SR := atlasSupport (rightWit W)
  have hLmem : (SL : Set (Sym2 V)) ∈ gLabelEvent ml y w := ihl (canon_left_realization h)
  have hRmem : (SR : Set (Sym2 V)) ∈ gLabelEvent mr y w := ihr (canon_right_realization h)
  apply Set.mem_iUnion.mpr
  refine ⟨w, ![parentWit W, SL, SR], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact witness_subset_support W _
    · exact leftSupport_subset_support W
    · exact rightSupport_subset_support W
  · intro i
    fin_cases i
    · exact canon_parent_connection h
    · exact hLmem
    · exact hRmem
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact parent_disjoint_left h
    · exact parent_disjoint_right h
    · exact (parent_disjoint_left h).symm
    · exact absurd rfl hij
    · exact left_disjoint_right h
    · exact (parent_disjoint_right h).symm
    · exact (left_disjoint_right h).symm
    · exact absurd rfl hij

private theorem cover_g_joint {l r : RTree α} (y : α → V)
    (ml : UMark l) (mr : UMark r)
    (ihl : ∀ {ω : Config V} {c : V} {φ : l.IPos → V}
      {W : AEdge l → Finset (Sym2 V)}, IsCanonRealization ω y c φ W →
      (atlasBodySupport W : Set (Sym2 V)) ∈ uLabelEvent ml y (rootPos l φ y))
    (ihr : ∀ {ω : Config V} {c : V} {φ : r.IPos → V}
      {W : AEdge r → Finset (Sym2 V)}, IsCanonRealization ω y c φ W →
      (atlasBodySupport W : Set (Sym2 V)) ∈ uLabelEvent mr y (rootPos r φ y))
    {ω : Config V} {c : V} {φ : (RTree.node l r).IPos → V}
    {W : AEdge (RTree.node l r) → Finset (Sym2 V)}
    (h : IsCanonRealization ω y c φ W) :
    (atlasSupport W : Set (Sym2 V)) ∈ gLabelEvent (GMark.joint ml mr) y c := by
  let w := nodeCentre φ
  let u := rootPos l (leftPhi φ) y
  let v := rootPos r (rightPhi φ) y
  let WJ := parentWit W ∪ leftRootWit W ∪ rightRootWit W
  let BL := atlasBodySupport (leftWit W)
  let BR := atlasBodySupport (rightWit W)
  have hLmem : (BL : Set (Sym2 V)) ∈ uLabelEvent ml y u := ihl (canon_left_realization h)
  have hRmem : (BR : Set (Sym2 V)) ∈ uLabelEvent mr y v := ihr (canon_right_realization h)
  have hLroot : Connects (leftRootWit W : Set (Sym2 V)) w u := by
    have hc := (canon_left_realization h).conn (Sum.inr PUnit.unit)
    exact hc
  have hRroot : Connects (rightRootWit W : Set (Sym2 V)) w v := by
    have hc := (canon_right_realization h).conn (Sum.inr PUnit.unit)
    exact hc
  have h0sub : (parentWit W : Set (Sym2 V)) ⊆ (WJ : Set (Sym2 V)) := by
    intro e he
    exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
  have hLsub : (leftRootWit W : Set (Sym2 V)) ⊆ (WJ : Set (Sym2 V)) := by
    intro e he
    exact Finset.mem_union_left _ (Finset.mem_union_right _ he)
  have hRsub : (rightRootWit W : Set (Sym2 V)) ⊆ (WJ : Set (Sym2 V)) := by
    intro e he
    exact Finset.mem_union_right _ he
  have h0 : Connects (WJ : Set (Sym2 V)) c w :=
    PercLib.CriticalLRP.connects_mono h0sub (canon_parent_connection h)
  have hL : Connects (WJ : Set (Sym2 V)) w u :=
    PercLib.CriticalLRP.connects_mono hLsub hLroot
  have hR : Connects (WJ : Set (Sym2 V)) w v :=
    PercLib.CriticalLRP.connects_mono hRsub hRroot
  apply Set.mem_iUnion.mpr
  refine ⟨u, Set.mem_iUnion.mpr ?_⟩
  refine ⟨v, ![WJ, BL, BR], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change (WJ : Set (Sym2 V)) ⊆ atlasSupport W
      intro e he
      change e ∈ WJ at he
      simp only [WJ, Finset.mem_union] at he
      rcases he with (he | he) | he
      · exact witness_subset_support W _ he
      · exact witness_subset_support W _ he
      · exact witness_subset_support W _ he
    · change (BL : Set (Sym2 V)) ⊆ atlasSupport W
      exact fun e he => leftSupport_subset_support W
        (atlasBody_subset_support (leftWit W) he)
    · change (BR : Set (Sym2 V)) ⊆ atlasSupport W
      exact fun e he => rightSupport_subset_support W
        (atlasBody_subset_support (rightWit W) he)
  · intro i
    fin_cases i
    · exact ⟨PercLib.CriticalLRP.connects_trans (PercLib.CriticalLRP.connects_symm hL)
          (PercLib.CriticalLRP.connects_symm h0),
        PercLib.CriticalLRP.connects_trans (PercLib.CriticalLRP.connects_symm hR)
          (PercLib.CriticalLRP.connects_symm h0)⟩
    · exact hLmem
    · exact hRmem
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact joint_disjoint_left h
    · exact joint_disjoint_right h
    · exact (joint_disjoint_left h).symm
    · exact absurd rfl hij
    · exact body_disjoint_body h
    · exact (joint_disjoint_right h).symm
    · exact (body_disjoint_body h).symm
    · exact absurd rfl hij

private theorem cover_u_node {l r : RTree α} (y : α → V)
    (ml : GMark l) (mr : GMark r)
    (ihl : ∀ {ω : Config V} {c : V} {φ : l.IPos → V}
      {W : AEdge l → Finset (Sym2 V)}, IsCanonRealization ω y c φ W →
      (atlasSupport W : Set (Sym2 V)) ∈ gLabelEvent ml y c)
    (ihr : ∀ {ω : Config V} {c : V} {φ : r.IPos → V}
      {W : AEdge r → Finset (Sym2 V)}, IsCanonRealization ω y c φ W →
      (atlasSupport W : Set (Sym2 V)) ∈ gLabelEvent mr y c)
    {ω : Config V} {c : V} {φ : (RTree.node l r).IPos → V}
    {W : AEdge (RTree.node l r) → Finset (Sym2 V)}
    (h : IsCanonRealization ω y c φ W) :
    (atlasBodySupport W : Set (Sym2 V)) ∈
      uLabelEvent (UMark.node ml mr) y (rootPos (RTree.node l r) φ y) := by
  let w := nodeCentre φ
  let SL := atlasSupport (leftWit W)
  let SR := atlasSupport (rightWit W)
  have hLmem : (SL : Set (Sym2 V)) ∈ gLabelEvent ml y w := ihl (canon_left_realization h)
  have hRmem : (SR : Set (Sym2 V)) ∈ gLabelEvent mr y w := ihr (canon_right_realization h)
  refine ⟨![SL, SR], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact leftSupport_subset_body W
    · exact rightSupport_subset_body W
  · intro i
    fin_cases i
    · exact hLmem
    · exact hRmem
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact left_disjoint_right h
    · exact (left_disjoint_right h).symm
    · exact absurd rfl hij

/-- Every canonical realization yields a realization of its global compressed
atlas on the same support. -/
theorem compressed_support_g {t : RTree α} (m : GMark t) (y : α → V)
    {ω : Config V} {c : V} {φ : t.IPos → V} {W : AEdge t → Finset (Sym2 V)}
    (h : IsCanonRealization ω y c φ W) :
    (atlasSupport W : Set (Sym2 V)) ∈ gLabelEvent m y c := by
  exact GMark.rec
    (motive_1 := fun t m => ∀ {ω : Config V} {c : V} {φ : t.IPos → V}
      {W : AEdge t → Finset (Sym2 V)}, IsCanonRealization ω y c φ W →
      (atlasSupport W : Set (Sym2 V)) ∈ gLabelEvent m y c)
    (motive_2 := fun t m => ∀ {ω : Config V} {c : V} {φ : t.IPos → V}
      {W : AEdge t → Finset (Sym2 V)}, IsCanonRealization ω y c φ W →
      (atlasBodySupport W : Set (Sym2 V)) ∈ uLabelEvent m y (rootPos t φ y))
    (fun a => by intro ω c φ W h; exact cover_g_leaf y c h)
    (fun ml mr ihl ihr => by intro ω c φ W h; exact cover_g_node y ml mr ihl ihr h)
    (fun ml mr ihl ihr => by intro ω c φ W h; exact cover_g_joint y ml mr ihl ihr h)
    (fun a => by intro ω c φ W h; exact cover_u_leaf y c h)
    (fun ml mr ihl ihr => by intro ω c φ W h; exact cover_u_node y ml mr ihl ihr h)
    m h

/-- Root-fixed realization transport, with the incoming root edge removed from
the support exactly as required by the joint BK block. -/
theorem compressed_support_u {t : RTree α} (m : UMark t) (y : α → V)
    {ω : Config V} {c : V} {φ : t.IPos → V} {W : AEdge t → Finset (Sym2 V)}
    (h : IsCanonRealization ω y c φ W) :
    (atlasBodySupport W : Set (Sym2 V)) ∈ uLabelEvent m y (rootPos t φ y) := by
  exact UMark.rec
    (motive_1 := fun t m => ∀ {ω : Config V} {c : V} {φ : t.IPos → V}
      {W : AEdge t → Finset (Sym2 V)}, IsCanonRealization ω y c φ W →
      (atlasSupport W : Set (Sym2 V)) ∈ gLabelEvent m y c)
    (motive_2 := fun t m => ∀ {ω : Config V} {c : V} {φ : t.IPos → V}
      {W : AEdge t → Finset (Sym2 V)}, IsCanonRealization ω y c φ W →
      (atlasBodySupport W : Set (Sym2 V)) ∈ uLabelEvent m y (rootPos t φ y))
    (fun a => by intro ω c φ W h; exact cover_g_leaf y c h)
    (fun ml mr ihl ihr => by intro ω c φ W h; exact cover_g_node y ml mr ihl ihr h)
    (fun ml mr ihl ihr => by intro ω c φ W h; exact cover_g_joint y ml mr ihl ihr h)
    (fun a => by intro ω c φ W h; exact cover_u_leaf y c h)
    (fun ml mr ihl ihr => by intro ω c φ W h; exact cover_u_node y ml mr ihl ihr h)
    m h

/-- The canonical atlas event is contained in each of its two alternating
compressions. -/
theorem canonAtlasEvent_subset_gLabelEvent {t : RTree α} (m : GMark t)
    (y : α → V) (c : V) (φ : t.IPos → V) :
    CanonAtlasEvent y c t φ ⊆ gLabelEvent m y c := by
  rintro ω ⟨W, hW⟩
  have hm := compressed_support_g m y hW
  exact gEvent_upper _ _ _ (atlasSupport_subset hW) hm

end CompressedCover

section Assembly

open CanonAtlas
open PercLib.CriticalLRP.TreeExpansion.Real

/-- The globally selected alternating diagram has at least the source's maximal
number of joint factors. -/
theorem ceil_half_le_bestJoints {α : Type} (t : RTree α) :
    (t.numLeaves - 1 + 1) / 2 ≤ gJoints (bestMark t) := by
  have hs := (parity_joints_sum false t).1
  have hp := RTree.numLeaves_pos t
  by_cases h : gJoints (gParity false false t) ≤ gJoints (gParity true false t)
  · simp only [bestMark, bestParity, h, reduceIte]
    omega
  · have h' : gJoints (gParity true false t) ≤ gJoints (gParity false false t) :=
      Nat.le_of_not_ge h
    simp only [bestMark, bestParity, h, reduceIte]
    omega

/-- Reindex a compressed summation from leaf positions to a fully labelled
terminal tuple. -/
theorem tsum_gWeight_labelled {α : Type} [Fintype α] [DecidableEq α]
    [DecidableEq V] [Countable V]
    (π : Sym2 V → unitInterval)
    (x0 : V)
    (hrow : ∀ p : V, (∑' y : V, edgeMeasure π (connSet p y)) = firstMoment π x0)
    (hsecond : ∀ p : V, secondMoment π p = secondMoment π x0)
    {t : RTree α} (m : GMark t) (ht : RTree.FullyLabelled t) (p : V) :
    (∑' x : α → V, gWeight π m (fun q => x (RTree.leafOfPos t q)) p) =
      (secondMoment π x0) ^ gJoints m *
        (PercLib.CriticalLRP.TreeExpansion.FivePoint.firstMoment π x0) ^ gTau m := by
  have hbij : Function.Bijective (RTree.leafOfPos t) :=
    ⟨RTree.leafOfPos_injective ht.1,
      fun a => RTree.exists_leafOfPos t a (RTree.mem_leaves_of_fullyLabelled ht a)⟩
  set e : t.LeafPos ≃ α := Equiv.ofBijective (RTree.leafOfPos t) hbij with he
  have h1 : (∑' x : α → V, gWeight π m (fun q => x (RTree.leafOfPos t q)) p) =
      ∑' x : α → V, gWeight π m ((Equiv.arrowCongr e (Equiv.refl V)).symm x) p := by
    exact tsum_congr fun x => rfl
  rw [h1]
  exact (Equiv.tsum_eq (Equiv.arrowCongr e (Equiv.refl V)).symm
    (fun y : t.LeafPos → V => gWeight π m y p)).trans (g_tsum_weight π x0 hrow hsecond m p)

/-- The union bound over the genuine non-plane transversal, with no sum over
eliminated centres. -/
theorem measure_labelEvent_le_bestWeight {q : ℕ}
    [DecidableEq V] [Countable V]
    (π : Sym2 V → unitInterval) (hπ : ∀ e, π e < 1) (hq : 1 ≤ q)
    (x : V) (f : Fin q → V) :
    edgeMeasure π (PercLib.CriticalLRP.I417A.labelEvent x f) ≤
      ∑ r ∈ RTree.transversal (Fin q),
        gWeight π (bestMark r) (fun u => f (RTree.leafOfPos r u)) x := by
  classical
  have hcount : (↑(RTree.transversal (Fin q)) : Set (RTree (Fin q))).Countable :=
    (RTree.transversal (Fin q)).countable_toSet
  calc edgeMeasure π (PercLib.CriticalLRP.I417A.labelEvent x f)
      ≤ edgeMeasure π (CanonCover q f x) :=
        MeasureTheory.measure_mono (labelEvent_subset_canonCover x hq f)
    _ ≤ edgeMeasure π
          (⋃ r ∈ RTree.transversal (Fin q), ⋃ φ : r.IPos → V,
            CanonAtlasEvent f x r φ) :=
        MeasureTheory.measure_mono (canonCover_subset_transversal_iUnion x f)
    _ ≤ ∑' r : {r : RTree (Fin q) // r ∈ RTree.transversal (Fin q)},
          edgeMeasure π (⋃ φ : r.1.IPos → V, CanonAtlasEvent f x r.1 φ) :=
        MeasureTheory.measure_biUnion_le (edgeMeasure π) hcount
          (fun r => ⋃ φ : r.IPos → V, CanonAtlasEvent f x r φ)
    _ ≤ ∑' r : {r : RTree (Fin q) // r ∈ RTree.transversal (Fin q)},
          edgeMeasure π (gLabelEvent (bestMark r.1) f x) := by
        refine ENNReal.tsum_le_tsum fun r => ?_
        apply MeasureTheory.measure_mono
        exact Set.iUnion_subset fun φ => canonAtlasEvent_subset_gLabelEvent _ _ _ _
    _ ≤ ∑' r : {r : RTree (Fin q) // r ∈ RTree.transversal (Fin q)},
          gWeight π (bestMark r.1) (fun u => f (RTree.leafOfPos r.1 u)) x := by
        exact ENNReal.tsum_le_tsum fun r => measure_gEvent_le_gWeight π hπ _ _ _
    _ = ∑ r ∈ RTree.transversal (Fin q),
          gWeight π (bestMark r) (fun u => f (RTree.leafOfPos r u)) x := by
        rw [tsum_fintype]
        exact Finset.sum_coe_sort (RTree.transversal (Fin q))
          (fun r => gWeight π (bestMark r) (fun u => f (RTree.leafOfPos r u)) x)

end Assembly

section GeneralizedTreeGraph

open CanonAtlas
open PercLib.CriticalLRP.TreeExpansion.Real
open PercLib.CriticalLRP.TreeExpansion.FivePoint (secondMoment firstMoment)

variable [DecidableEq V] [Countable V]

/-- The ordinary tree-graph theorem at order two is precisely `M₂ ≤ χ³`. -/
theorem secondMoment_le_firstMoment_cube (π : Sym2 V → unitInterval)
    (hπ : ∀ e, π e < 1) (x0 : V)
    (hrow : ∀ p : V, (∑' y : V, edgeMeasure π (connSet p y)) = firstMoment π x0) :
    secondMoment π x0 ≤ (firstMoment π x0) ^ 3 := by
  have h := CanonAtlas.Measure.lintegral_cardFun_pow_le_dfactorial π hπ
    (q := 2) (by omega) x0 (firstMoment π x0) hrow
  simpa [secondMoment] using h

/-- Demote a diagram with more than `k` joints to the `k`-mixed monomial.
Each excess second moment is replaced by three susceptibility factors. -/
theorem demote_weight {α : Type} {t : RTree α} (m : GMark t)
    (M2 χ : ℝ≥0∞) (hM : M2 ≤ χ ^ 3) {k : ℕ} (hk : k ≤ gJoints m) :
    M2 ^ gJoints m * χ ^ gTau m ≤
      M2 ^ k * χ ^ (2 * t.numLeaves - 1 - 3 * k) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  have hc := g_factor_count m
  have he : 2 * t.numLeaves - 1 - 3 * k = gTau m + 3 * d := by omega
  have hMd : M2 ^ d ≤ χ ^ (3 * d) := by
    calc
      M2 ^ d ≤ (χ ^ 3) ^ d := pow_le_pow_left' hM d
      _ = χ ^ (3 * d) := (pow_mul χ 3 d).symm
  calc
    M2 ^ gJoints m * χ ^ gTau m = M2 ^ k * (M2 ^ d * χ ^ gTau m) := by
      rw [hd, pow_add]
      ring
    _ ≤ M2 ^ k * (χ ^ (3 * d) * χ ^ gTau m) := by
      exact mul_le_mul le_rfl (mul_le_mul hMd le_rfl (by simp) (by simp))
        (by simp) (by simp)
    _ = M2 ^ k * χ ^ (gTau m + 3 * d) := by
      rw [pow_add]
      ring
    _ = M2 ^ k * χ ^ (2 * t.numLeaves - 1 - 3 * k) := by rw [he]

/-- **Lemma I.4.16**, at every translation-invariant canonical law and for
every admissible `k`, in the native extended-real moment form. -/
theorem lintegral_cardFun_pow_le_generalized (π : Sym2 V → unitInterval)
    (hπ : ∀ e, π e < 1) (x0 : V)
    (hrow : ∀ p : V, (∑' y : V, edgeMeasure π (connSet p y)) = firstMoment π x0)
    (hsecond : ∀ p : V, secondMoment π p = secondMoment π x0)
    {q k : ℕ} (hq2 : 2 ≤ q) (hk : k ≤ (q - 1 + 1) / 2) (x : V) :
    ∫⁻ ω, PercLib.CriticalLRP.Percolation.cardFun
        (PercLib.Percolation.Bond.cluster ω x) ^ q ∂(edgeMeasure π) ≤
      (PercLib.CriticalLRP.VolumeMoments.M (q - 1) : ℝ≥0∞) *
        (secondMoment π x0) ^ k * (firstMoment π x0) ^ (2 * q - 1 - 3 * k) := by
  have hM := secondMoment_le_firstMoment_cube π hπ x0 hrow
  rw [PercLib.CriticalLRP.I417A.lintegral_cardFun_pow_eq_tsum]
  calc
    (∑' f : Fin q → V, edgeMeasure π (PercLib.CriticalLRP.I417A.labelEvent x f)) ≤
        ∑' f : Fin q → V, ∑ r ∈ RTree.transversal (Fin q),
          gWeight π (bestMark r) (fun u => f (RTree.leafOfPos r u)) x :=
      ENNReal.tsum_le_tsum fun f => measure_labelEvent_le_bestWeight π hπ (by omega) x f
    _ = ∑ r ∈ RTree.transversal (Fin q), ∑' f : Fin q → V,
          gWeight π (bestMark r) (fun u => f (RTree.leafOfPos r u)) x := by
      calc
        (∑' f : Fin q → V, ∑ r ∈ RTree.transversal (Fin q),
            gWeight π (bestMark r) (fun u => f (RTree.leafOfPos r u)) x) =
            ∑' f : Fin q → V,
              ∑' r : {r : RTree (Fin q) // r ∈ RTree.transversal (Fin q)},
                gWeight π (bestMark r.1) (fun u => f (RTree.leafOfPos r.1 u)) x := by
          refine tsum_congr fun f => ?_
          rw [tsum_fintype]
          exact (Finset.sum_coe_sort (RTree.transversal (Fin q))
            (fun r => gWeight π (bestMark r) (fun u => f (RTree.leafOfPos r u)) x)).symm
        _ = ∑' r : {r : RTree (Fin q) // r ∈ RTree.transversal (Fin q)},
              ∑' f : Fin q → V,
                gWeight π (bestMark r.1) (fun u => f (RTree.leafOfPos r.1 u)) x :=
          ENNReal.tsum_comm
        _ = ∑ r ∈ RTree.transversal (Fin q), ∑' f : Fin q → V,
              gWeight π (bestMark r) (fun u => f (RTree.leafOfPos r u)) x := by
          rw [tsum_fintype]
          exact Finset.sum_coe_sort (RTree.transversal (Fin q))
            (fun r => ∑' f : Fin q → V,
              gWeight π (bestMark r) (fun u => f (RTree.leafOfPos r u)) x)
    _ = ∑ r ∈ RTree.transversal (Fin q),
          (secondMoment π x0) ^ gJoints (bestMark r) *
            (firstMoment π x0) ^ gTau (bestMark r) := by
      apply Finset.sum_congr rfl
      intro r hr
      apply tsum_gWeight_labelled π x0 hrow hsecond
      exact RTree.fullyLabelled_of_mem_transversal hr
    _ ≤ ∑ r ∈ RTree.transversal (Fin q),
          (secondMoment π x0) ^ k * (firstMoment π x0) ^ (2 * q - 1 - 3 * k) := by
      apply Finset.sum_le_sum
      intro r hr
      have hb := ceil_half_le_bestJoints r
      have hn := RTree.fullyLabelled_of_mem_transversal hr
      have hnq : r.numLeaves = q := by
        have hh := hn.2
        rwa [Fintype.card_fin] at hh
      have hk' : k ≤ (r.numLeaves - 1 + 1) / 2 := by simpa only [hnq] using hk
      have hd := demote_weight (bestMark r) _ _ hM (hk'.trans hb)
      simpa only [hnq] using hd
    _ = (PercLib.CriticalLRP.VolumeMoments.M (q - 1) : ℝ≥0∞) *
          (secondMoment π x0) ^ k * (firstMoment π x0) ^ (2 * q - 1 - 3 * k) := by
      rw [Finset.sum_const, nsmul_eq_mul,
        RTree.transversal_card_fin_eq_dfactorial q (by omega)]
      ring

end GeneralizedTreeGraph

section GeneralTransport

open PercLib.CriticalLRP.TreeExpansion.FivePoint (jointP secondMoment firstMoment)
open PercLib.Percolation.Bond (law conn)

variable [DecidableEq V] [Countable V]

/-- Automorphism invariance of the second moment under the source's general
notion of transitivity. -/
theorem secondMoment_root_independent_of_transitive (π : Sym2 V → unitInterval)
    (x : V) (htrans : ∀ v : V, ∃ g : V ≃ V,
      (∀ e : Sym2 V, π (Sym2.map g e) = π e) ∧ g x = v) (v : V) :
    secondMoment π v = secondMoment π x := by
  obtain ⟨g, hg, hgx⟩ := htrans v
  have hmap : (law π).map (fun ω : Config V => Sym2.map g '' ω) = law π :=
    PercLib.Probability.prodBernoulli_map_image_sym2_invariant π g hg
  have hjoint : ∀ a b c : V, jointP π (g a) (g b) (g c) = jointP π a b c := by
    intro a b c
    rw [jointP, jointP]
    calc
      law π (conn (g a) (g c) ∩ conn (g b) (g c)) =
          (law π).map (fun ω : Config V => Sym2.map g '' ω)
            (conn (g a) (g c) ∩ conn (g b) (g c)) := by rw [hmap]
      _ = law π ((fun ω : Config V => Sym2.map g '' ω) ⁻¹'
            (conn (g a) (g c) ∩ conn (g b) (g c))) :=
        PercLib.Percolation.Bond.map_image_sym2Map_apply _ _ _
      _ = law π (conn a c ∩ conn b c) := by
        rw [Set.preimage_inter,
          PercLib.Percolation.Bond.preimage_conn_image,
          PercLib.Percolation.Bond.preimage_conn_image]
  rw [PercLib.CriticalLRP.TreeExpansion.FivePoint.secondMoment_eq π v,
    PercLib.CriticalLRP.TreeExpansion.FivePoint.secondMoment_eq π x]
  rw [← Equiv.tsum_eq g (fun a => ∑' b : V, jointP π a b v)]
  refine tsum_congr fun a => ?_
  rw [← Equiv.tsum_eq g (fun b => jointP π (g a) b v)]
  refine tsum_congr fun b => ?_
  have h := hjoint a b x
  rwa [hgx] at h

/-- Full row-sum constancy from general profile-preserving transitivity. -/
theorem conn_row_sum_of_transitive (π : Sym2 V → unitInterval)
    (x : V) (htrans : ∀ v : V, ∃ g : V ≃ V,
      (∀ e : Sym2 V, π (Sym2.map g e) = π e) ∧ g x = v) (v : V) :
    (∑' y : V, edgeMeasure π (connSet v y)) = firstMoment π x := by
  have h := CanonAtlas.Measure.twoPoint_tsum_eq_meanVol_of_transitive π x htrans v
  have hm : PercLib.CriticalLRP.I417.meanVol π x = firstMoment π x := by
    rw [PercLib.CriticalLRP.I417.meanVol,
      PercLib.CriticalLRP.I417.tsum_connSet_eq_lintegral, firstMoment]
    apply lintegral_congr
    intro ω
    rw [PercLib.CriticalLRP.clusterVol_eq_encard,
      PercLib.CriticalLRP.Percolation.cardFun_eq_encard]
  rw [hm] at h
  exact h

end GeneralTransport


section SourceTransitive

open PercLib.CriticalLRP.TreeExpansion.FivePoint (secondMoment firstMoment)

variable [DecidableEq V] [Countable V]

/-- Lemma I.4.16 under its literal general transitivity hypothesis. -/
theorem lintegral_cardFun_pow_le_generalized_of_transitive (π : Sym2 V → unitInterval)
    (hπ : ∀ e, π e < 1) {q k : ℕ} (hq2 : 2 ≤ q) (hk : k ≤ (q - 1 + 1) / 2)
    (x : V) (htrans : ∀ v : V, ∃ g : V ≃ V,
      (∀ e : Sym2 V, π (Sym2.map g e) = π e) ∧ g x = v) :
    ∫⁻ ω, PercLib.CriticalLRP.Percolation.cardFun
        (PercLib.Percolation.Bond.cluster ω x) ^ q ∂(edgeMeasure π) ≤
      (PercLib.CriticalLRP.VolumeMoments.M (q - 1) : ℝ≥0∞) *
        (secondMoment π x) ^ k * (firstMoment π x) ^ (2 * q - 1 - 3 * k) := by
  exact lintegral_cardFun_pow_le_generalized π hπ x
    (conn_row_sum_of_transitive π x htrans)
    (secondMoment_root_independent_of_transitive π x htrans) hq2 hk x

end SourceTransitive

end CompressedAtlas

namespace PercLib.CriticalLRP.TreeExpansion

open scoped ENNReal NNReal

/-- The full generalized tree-graph inequality at the canonical power-law law. -/
theorem latticeLongRange_cardFun_pow_le_generalized (d : ℕ) (α : ℝ) (β : NNReal)
    {q k : ℕ} (hq2 : 2 ≤ q) (hk : k ≤ (q - 1 + 1) / 2) :
    ∫⁻ ω, PercLib.CriticalLRP.Percolation.cardFun
        (PercLib.Percolation.Bond.cluster ω (0 : Fin d → ℤ)) ^ q
        ∂(latticeLongRangeMeasure d α β) ≤
      (VolumeMoments.M (q - 1) : ℝ≥0∞) *
        (FivePoint.secondMoment
          (bernoulliEdgeProb (lrKernel d α) (lrKernel_nonneg d α) β)
          (0 : Fin d → ℤ)) ^ k *
        (FivePoint.firstMoment
          (bernoulliEdgeProb (lrKernel d α) (lrKernel_nonneg d α) β)
          (0 : Fin d → ℤ)) ^ (2 * q - 1 - 3 * k) := by
  let π := bernoulliEdgeProb (lrKernel d α) (lrKernel_nonneg d α) β
  have hπ : ∀ e, π e < 1 := fun e => bernoulliEdgeProb_lt_one (lrKernel_nonneg d α) β e
  have hq : ∀ x y g : Fin d → ℤ, π s(x + g, y + g) = π s(x, y) :=
    fun x y g => lrKernel_unitInterval_translation_of_pair d α β x y g
  have h := CompressedAtlas.lintegral_cardFun_pow_le_generalized π hπ (0 : Fin d → ℤ)
    (CompressedAtlas.conn_row_sum π hq)
    (FivePoint.secondMoment_root_independent π hq) hq2 hk (0 : Fin d → ℤ)
  simpa only [π, latticeLongRangeMeasure, longRangeMeasure] using h

end PercLib.CriticalLRP.TreeExpansion

set_option linter.hashCommand false

#print axioms CompressedAtlas.lintegral_cardFun_pow_le_generalized
#print axioms CompressedAtlas.lintegral_cardFun_pow_le_generalized_of_transitive
#print axioms PercLib.CriticalLRP.TreeExpansion.latticeLongRange_cardFun_pow_le_generalized
