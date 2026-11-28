/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0lefju/m1`, direction D.

# An unconditional instance of the source-oriented comparison at the one-edge model

`FiniteBoxSource.finiteBox_comparison_of_sourceKL` reduces the accepted finite-box comparison to
the event-mass identification and the source's relative entropy budget (3.7).  On the two-vertex,
one-edge box of production's `LRP.Reveal` every ingredient is computable, and this file discharges
them, obtaining the two-intensity comparison of the source with **no hypothesis left**, for every
`0 < β₁ ≤ β₂` and at the source orientation (`D` from the `β₁` transcript to the `β₂` one):

`P_{β₂}(|K_root| ≥ 2) ≤ (2/2 + (4/β₁)(β₂-β₁)²) E_{β₁}|K_root|`,

and in closed form `1 - e^{-β₂} ≤ (1 + 4(β₂-β₁)²/β₁)(1 + (1 - e^{-β₁}))`.

The ingredients:

* the transcript of depth `#E = 1` queries the only edge (`E = Unit`), so its mass is the Bernoulli
  weight of the single bit and its divergence is the binary divergence `bkl p₁ p₂`
  (`prefMass_one_unit`, `sum_prefMass_kl_unit`);
* `bkl (1-e^{-β₁}) (1-e^{-β₂}) ≤ (β₂-β₁)²/(2β₁)` is Lemma 3.3 in the source orientation
  (`LRP.unitOpen_kl_le` of `WitnessSource.lean`);
* the revealment budget is `1` (production's `LRP.Reveal.ex_rev_one`);
* the event `{|K_root| ≥ 2}` is "the edge is open" (`clusterF_card_oneEdge`, adapted from the
  accepted `ex_clusterF_card` of `.ultramath/smx01s0xw/m2/Added.lean`), its mass is the open
  probability (`evProb_oneEdge_eq_sum`), and its expected volume is `1 + (1 - e^{-β₁})`
  (`expect_card_oneEdge`).

The event masses differ strictly when `β₁ < β₂` (`LRP.unitOpen_lt_unitOpen`), so this is a
non-degenerate instance with `β₁ < β₂`.  Nothing here is assumed: the only inputs are the
per-edge estimate (Lemma 3.3) and the finite computation of the one-edge box.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.FiniteBoxSource
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.WitnessSource

/-!
# The one-edge box, unconditionally
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace LRP
namespace Reveal

/-- The constant plan on the one-edge box; every plan queries the only edge anyway. -/
def trivPlan : QueryPlan Unit := fun _ _ => ()

/-! ### Reachability and the cluster of the one-edge box -/

theorem adj_oneEdge_eq_false {ω : Unit → Bool} (h : ω () = false) {x y : Bool}
    (hadj : Adj exLft exRgt ω x y) : False := by
  obtain ⟨e, hop, -⟩ := hadj
  rw [Subsingleton.elim e ()] at hop
  rw [h] at hop
  exact Bool.false_ne_true hop

theorem reach_oneEdge_false {ω : Unit → Bool} (h : ω () = false) {v : Bool}
    (hv : Reach exLft exRgt ω false v) : v = false := by
  induction hv with
  | refl => rfl
  | tail _ hadj _ => exact absurd hadj (adj_oneEdge_eq_false h)

/-- The root cluster of the two-vertex, one-edge box, open case: every vertex is reachable.
Adapted from `ex_clusterF` of the accepted finite-box package. -/
theorem clusterF_oneEdge_true {ω : Unit → Bool} (h : ω () = true) :
    clusterF exLft exRgt ω false = (Finset.univ : Finset Bool) := by
  classical
  ext v
  rw [mem_clusterF]
  simp only [Finset.mem_univ, iff_true]
  match v with
  | false => exact reach_refl exLft exRgt ω false
  | true => exact reach_of_adj ⟨(), h, Or.inl ⟨rfl, rfl⟩⟩

/-- The root cluster of the two-vertex, one-edge box, closed case: only the root. -/
theorem clusterF_oneEdge_false {ω : Unit → Bool} (h : ω () = false) :
    clusterF exLft exRgt ω false = ({false} : Finset Bool) := by
  classical
  ext v
  rw [mem_clusterF, Finset.mem_singleton]
  exact ⟨fun hr => reach_oneEdge_false h hr, fun hv => hv ▸ reach_refl exLft exRgt ω false⟩

/-- The cardinality of the root cluster of the one-edge box, open case. -/
theorem clusterF_card_oneEdge_true {ω : Unit → Bool} (h : ω () = true) :
    (clusterF exLft exRgt ω false).card = 2 := by
  rw [clusterF_oneEdge_true h]
  simp

/-- The cardinality of the root cluster of the one-edge box, closed case. -/
theorem clusterF_card_oneEdge_false {ω : Unit → Bool} (h : ω () = false) :
    (clusterF exLft exRgt ω false).card = 1 := by
  rw [clusterF_oneEdge_false h]
  simp

/-- The mass of a configuration of the one-edge box. -/
theorem confWeight_oneEdge (ω : Unit → Bool) (β : ℝ) :
    confWeight exJ β ω = bem exJ β () (ω ()) := by
  have huniv : (Finset.univ : Finset Unit) = {()} := by ext e; simp
  rw [confWeight, huniv, Finset.prod_singleton]

/-! ### The depth-one transcript of a plan on a single edge -/

section SingleEdge

variable {σ : QueryPlan Unit}

/-- On the one-edge box every query of every plan is the only edge. -/
theorem qe_unit {n : ℕ} (x : Fin n → Bool) (j : Fin n) : qe σ x j = () :=
  Subsingleton.elim _ _

/-- The weight of a depth-one path is the Bernoulli weight of its single bit. -/
theorem prefMass_one_unit (J : Unit → ℝ) (β : ℝ) (x : Fin 1 → Bool) :
    prefMass J β σ 1 x = bem J β () (x 0) := by
  rw [prefMass, Fin.prod_univ_one, qe_unit]

/-- The relative entropy of the depth-one transcript on the single-edge box is the binary
divergence of the two Bernoulli weights. -/
theorem sum_prefMass_kl_unit (J : Unit → ℝ) (β₁ β₂ : ℝ) {σ : QueryPlan Unit} :
    (∑ x : Fin 1 → Bool,
        prefMass J β₁ σ 1 x * Real.log (prefMass J β₁ σ 1 x / prefMass J β₂ σ 1 x))
      = bkl (bem J β₁ () true) (bem J β₂ () true) := by
  have hterm : ∀ x : Fin 1 → Bool,
      prefMass J β₁ σ 1 x * Real.log (prefMass J β₁ σ 1 x / prefMass J β₂ σ 1 x)
        = (fun b : Bool => bem J β₁ () b * Real.log (bem J β₁ () b / bem J β₂ () b)) (x 0) := by
    intro x
    rw [prefMass_one_unit, prefMass_one_unit]
  rw [Finset.sum_congr rfl fun x _ => hterm x]
  have hsum : (∑ x : Fin 1 → Bool,
        (fun b : Bool => bem J β₁ () b * Real.log (bem J β₁ () b / bem J β₂ () b)) (x 0))
      = ∑ b : Bool, bem J β₁ () b * Real.log (bem J β₁ () b / bem J β₂ () b) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
      (fun x : Fin 1 → Bool =>
        (fun b : Bool => bem J β₁ () b * Real.log (bem J β₁ () b / bem J β₂ () b)) (x 0))
      (fun b : Bool => bem J β₁ () b * Real.log (bem J β₁ () b / bem J β₂ () b))
      (fun _ => rfl)
  rw [hsum]
  exact sum_bem_bkl J β₁ β₂ ()

/-- The open probability of the unit edge is `LRP.unitOpen`. -/
theorem openProb_exJ (β : ℝ) : openProb exJ β () = unitOpen β := by
  simp [openProb, exJ, unitOpen]

end SingleEdge

/-- **The event-mass identification at the one-edge box.**  The mass of `{|K_root| ≥ 2}` is the
transcript mass of the single stopping path "edge open", for the trivial plan. -/
theorem evProb_oneEdge_eq_sum (β : ℝ) :
    evProb exJ β {ω : Unit → Bool | 2 ≤ (clusterF exLft exRgt ω false).card}
      = ∑ x ∈ ({fun _ => true} : Finset (Fin 1 → Bool)), prefMass exJ β trivPlan 1 x := by
  have hset : {ω : Unit → Bool | 2 ≤ (clusterF exLft exRgt ω false).card}
      = {ω : Unit → Bool | ω () = true} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    constructor
    · intro h2
      by_contra hne
      have hf : ω () = false := by cases hv : ω () <;> simp_all
      rw [clusterF_card_oneEdge_false hf] at h2
      exact absurd h2 (by norm_num)
    · intro h
      rw [clusterF_card_oneEdge_true h]
  rw [hset]
  have hcyl : {ω : Unit → Bool | ω () = true}
      = {ω : Unit → Bool | ∀ e ∈ (Finset.univ : Finset Unit), ω e = true} := by
    ext ω
    constructor
    · intro h e _
      simpa using h
    · intro h
      simpa using h ()
  rw [hcyl, evProb_cylinder, Finset.sum_singleton, prefMass_one_unit]
  have hbem : (∏ e ∈ (Finset.univ : Finset Unit), bem exJ β e true) = bem exJ β () true := by
    simp
  rw [hbem]

/-- **An unconditional instance of the source's two-intensity comparison (3.8)** on the two-vertex
one-edge box, at the source orientation, for every `0 < β₁ ≤ β₂`:
`P_{β₂}(|K_root| ≥ 2) ≤ (2/2 + (4/β₁)(β₂-β₁)²) E_{β₁}|K_root|`. -/
theorem oneEdge_comparison {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) :
    evProb exJ β₂ {ω : Unit → Bool | 2 ≤ (clusterF exLft exRgt ω false).card}
      ≤ (2 / ((2 : ℕ) : ℝ) + 4 * 1 / β₁ * (β₂ - β₁) ^ 2)
        * ∑ ω : Unit → Bool,
            confWeight exJ β₁ ω * ((clusterF exLft exRgt ω false).card : ℝ) := by
  have hR : (∑ e : Unit, exJ e * Rev exLft exRgt exJ β₁ 2 false 1 e) = 1 := by
    simp [exJ, ex_rev_one]
  have hKL : (∑ x : Fin (Fintype.card Unit) → Bool,
      prefMass exJ β₁ trivPlan (Fintype.card Unit) x
        * Real.log (prefMass exJ β₁ trivPlan (Fintype.card Unit) x
            / prefMass exJ β₂ trivPlan (Fintype.card Unit) x))
      ≤ (β₂ - β₁) ^ 2 / (2 * β₁)
        * ∑ e : Unit, exJ e * Rev exLft exRgt exJ β₁ 2 false 1 e := by
    rw [hR, mul_one]
    have h1 : (∑ x : Fin (Fintype.card Unit) → Bool,
        prefMass exJ β₁ trivPlan (Fintype.card Unit) x
          * Real.log (prefMass exJ β₁ trivPlan (Fintype.card Unit) x
              / prefMass exJ β₂ trivPlan (Fintype.card Unit) x))
        = bkl (openProb exJ β₁ ()) (openProb exJ β₂ ()) := by
      rw [Fintype.card_unit, sum_prefMass_kl_unit]
      simp [bem]
    rw [h1, openProb_exJ, openProb_exJ]
    exact unitOpen_kl_le hβ₁ hβ
  exact finiteBox_comparison_of_sourceKL (lft := exLft) (rgt := exRgt)
    (root := false) (n := 2) trivPlan (J := exJ) (A := 1)
    (β₁ := β₁) (β₂ := β₂) (fun e => by simp [exJ]) hβ₁ hβ ex_weightAt zero_le_one
    (by norm_num) ({fun _ => true} : Finset (Fin (Fintype.card Unit) → Bool))
    (evProb_oneEdge_eq_sum β₁) (evProb_oneEdge_eq_sum β₂) hKL

/-- The expected root-cluster volume of the one-edge box: `E_β|K_root| = 1 + (1 - e^{-β})`. -/
theorem expect_card_oneEdge (β : ℝ) :
    (∑ ω : Unit → Bool, confWeight exJ β ω * ((clusterF exLft exRgt ω false).card : ℝ))
      = 1 + unitOpen β := by
  have hterm : ∀ ω : Unit → Bool,
      confWeight exJ β ω * ((clusterF exLft exRgt ω false).card : ℝ)
        = (fun b : Bool => (if b then openProb exJ β () else 1 - openProb exJ β ())
            * (if b then (2 : ℝ) else 1)) (ω ()) := by
    intro ω
    rw [confWeight_oneEdge ω β]
    by_cases h : ω () = true
    · rw [clusterF_card_oneEdge_true h]
      simp only [h, ite_true, bem]
      norm_num
    · have hf : ω () = false := by cases hv : ω () <;> simp_all
      rw [clusterF_card_oneEdge_false hf]
      simp only [hf, Bool.false_eq_true, ite_false, bem]
      norm_num
  rw [Finset.sum_congr rfl fun ω _ => hterm ω]
  have hsum : (∑ ω : Unit → Bool,
        (fun b : Bool => (if b then openProb exJ β () else 1 - openProb exJ β ())
          * (if b then (2 : ℝ) else 1)) (ω ()))
      = ∑ b : Bool, (if b then openProb exJ β () else 1 - openProb exJ β ())
          * (if b then (2 : ℝ) else 1) :=
    Fintype.sum_equiv (Equiv.funUnique Unit Bool)
      (fun ω : Unit → Bool =>
        (fun b : Bool => (if b then openProb exJ β () else 1 - openProb exJ β ())
          * (if b then (2 : ℝ) else 1)) (ω ()))
      (fun b : Bool => (if b then openProb exJ β () else 1 - openProb exJ β ())
        * (if b then (2 : ℝ) else 1)) (fun _ => rfl)
  rw [hsum, Fintype.sum_bool, openProb_exJ]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  ring

/-- The closed form of `oneEdge_comparison`: for `0 < β₁ ≤ β₂`,
`1 - e^{-β₂} ≤ (1 + 4(β₂-β₁)²/β₁)(1 + (1 - e^{-β₁}))`. -/
theorem oneEdge_comparison_concrete {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) :
    unitOpen β₂
      ≤ (2 / ((2 : ℕ) : ℝ) + 4 * 1 / β₁ * (β₂ - β₁) ^ 2) * (1 + unitOpen β₁) := by
  have h := oneEdge_comparison hβ₁ hβ
  rw [evProb_oneEdge_eq_sum β₂, Finset.sum_singleton, prefMass_one_unit] at h
  rw [expect_card_oneEdge] at h
  simpa [bem, openProb, exJ, unitOpen] using h

end Reveal
end LRP

namespace LRP
namespace Reveal

set_option linter.hashCommand false in
#print axioms clusterF_card_oneEdge_true

set_option linter.hashCommand false in
#print axioms clusterF_card_oneEdge_false

set_option linter.hashCommand false in
#print axioms confWeight_oneEdge

set_option linter.hashCommand false in
#print axioms sum_prefMass_kl_unit

set_option linter.hashCommand false in
#print axioms evProb_oneEdge_eq_sum

set_option linter.hashCommand false in
#print axioms oneEdge_comparison

set_option linter.hashCommand false in
#print axioms expect_card_oneEdge

set_option linter.hashCommand false in
#print axioms oneEdge_comparison_concrete

end Reveal
end LRP
