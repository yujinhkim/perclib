/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

# Halted-path probabilities and the finite-box comparison

This module closes the compatibility gap between the normalized halted transcript and the actual
cluster-tail event.  It proves that lawful halted paths carry a probability law whose relative
entropy is exactly `klHalt`, that their tail at every `k ≤ N` has the same mass as the model's
root cluster tail, and that their expectation is `E|K ∧ n|`.  The finite-box comparison then
uses the normalized halted entropy bound rather than silently substituting `klPath`.

This is a finite result for `0 < J e`.  It does not identify an infinite-volume padded law or its
marginal divergences, does not prove the vertex-window/edge-box bridge `hwin`, and does not prove
`TwoIntensityTailComparison`, `SusceptibilityBound`, or the critical $n^{-1/2}$ tail.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.HaltChain
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.TailSource

/-!
# The lawful halted path index and summation laws.
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace LRP
namespace Reveal

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The finite index type of actual `{0,1,∅}` halted paths. -/
abbrev HaltPath (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) :=
  {p : Σ i : Fin (Fintype.card E + 1), Fin i.val → Bool //
    IsHalt lft rgt n root dflt p.1 p.2}

open Classical in
/-- General summation over lawful halted paths, as a double sum with an activity guard. -/
theorem sum_halt_ite {M : Type*} [AddCommMonoid M] {lft rgt : E → V} {n : ℕ}
    {root : V} {dflt : E} (f : (Σ i : Fin (Fintype.card E + 1), Fin i.val → Bool) → M) :
    (∑ p : HaltPath lft rgt n root dflt, f p.1) =
      ∑ i : Fin (Fintype.card E + 1), ∑ y : Fin i.val → Bool,
        if IsHalt lft rgt n root dflt i y then f ⟨i,y⟩ else 0 := by
  classical
  rw [← Finset.sum_subtype (s := Finset.univ.filter (fun p : Σ i : Fin (Fintype.card E + 1),
      Fin i.val → Bool => IsHalt lft rgt n root dflt p.1 p.2)) (fun x => by simp)]
  rw [Finset.sum_filter, Fintype.sum_sigma]


/-- The product-kernel mass of an answer-word prefix. -/
noncomputable def haltMass (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E)
    (J : E → ℝ) (β : ℝ) (p : Σ i : Fin (Fintype.card E + 1), Fin i.val → Bool) : ℝ :=
  prefMass J β (gp lft rgt n root dflt) p.1 p.2

/-- The discovered-set cardinality recorded at an answer-word prefix. -/
noncomputable def haltVolume (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E)
    (p : Σ i : Fin (Fintype.card E + 1), Fin i.val → Bool) : ℕ :=
  (gAux lft rgt n root dflt p.1 p.2).1.disc.card

open Classical in
/-- The halted path weights sum to one on their lawful index space. -/
theorem sum_haltMass_one (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E)
    (J : E → ℝ) (β : ℝ) :
    (∑ p : HaltPath lft rgt n root dflt, haltMass lft rgt n root dflt J β p.1) = 1 := by
  classical
  rw [sum_halt_ite]
  exact sum_haltMass J β

/-- Every halted path has strictly positive mass at positive edge weights and intensity. -/
theorem haltMass_pos {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E}
    {J : E → ℝ} {β : ℝ} (hJ : ∀ e : E, 0 < J e) (hβ : 0 < β)
    (p : HaltPath lft rgt n root dflt) : 0 < haltMass lft rgt n root dflt J β p.1 :=
  prefMass_pos hJ hβ p.1.1 p.1.2

open Classical in
/-- The halted-path relative entropy is exactly `klHalt`. -/
theorem klHalt_eq_haltMass (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E)
    (J : E → ℝ) (β₁ β₂ : ℝ) :
    (∑ p : HaltPath lft rgt n root dflt,
      haltMass lft rgt n root dflt J β₁ p.1 *
        Real.log (haltMass lft rgt n root dflt J β₁ p.1 /
          haltMass lft rgt n root dflt J β₂ p.1)) =
      klHalt lft rgt n root dflt J β₁ β₂ := by
  classical
  rw [klHalt_eq_sum_atoms, sum_halt_ite (f := fun p : Σ i : Fin (Fintype.card E + 1),
    Fin i.val → Bool => haltMass lft rgt n root dflt J β₁ p *
      Real.log (haltMass lft rgt n root dflt J β₁ p /
        haltMass lft rgt n root dflt J β₂ p))]
  rfl

/-- After the halting time, the discovered set does not change. -/
theorem gAux_disc_at_tau (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) (ω : E → Bool) :
    (gAux lft rgt n root dflt (Fintype.card E)
        (ans (gp lft rgt n root dflt) ω (Fintype.card E))).1.disc =
      (gAux lft rgt n root dflt (tau lft rgt n root dflt ω)
        (ans (gp lft rgt n root dflt) ω (tau lft rgt n root dflt ω))).1.disc := by
  induction (Fintype.card E), (tau_le lft rgt n root dflt ω) using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [fst_gAux_succ, init_ans_succ,
      stepB_of_not_active (not_active_of_tau_le lft rgt n root dflt hk)]
    exact ih

variable [Fintype V] in
open Classical in
/-- The tail at `k` of the lawful halted law with stopping budget `N` is exactly the actual
root-cluster tail, whenever `k ≤ N`. -/
theorem evProb_eq_sum_halted_tail {N k : ℕ} (hN : 1 ≤ N) (hkN : k ≤ N)
    {lft rgt : E → V} {root : V} {dflt : E} (J : E → ℝ) (β : ℝ) :
    (∑ p : HaltPath lft rgt N root dflt,
      if k ≤ haltVolume lft rgt N root dflt p.1 then haltMass lft rgt N root dflt J β p.1
      else 0) =
      evProb J β {ω : E → Bool | k ≤ (clusterF lft rgt ω root).card} := by
  classical
  have h := sum_halt_eq_sum_atoms (lft := lft) (rgt := rgt) (n := N) (root := root)
    (dflt := dflt) J β (fun i y =>
      if k ≤ (gAux lft rgt N root dflt i.val y).1.disc.card then (1 : ℝ) else 0)
  rw [sum_halt_ite (f := fun p : Σ i : Fin (Fintype.card E + 1), Fin i.val → Bool =>
    if k ≤ haltVolume lft rgt N root dflt p then haltMass lft rgt N root dflt J β p else 0)]
  have heq : (∑ i : Fin (Fintype.card E + 1), ∑ y : Fin i.val → Bool,
      if IsHalt lft rgt N root dflt i y then
        if k ≤ haltVolume lft rgt N root dflt ⟨i,y⟩ then
          haltMass lft rgt N root dflt J β ⟨i,y⟩
        else 0
      else 0) =
      ∑ i : Fin (Fintype.card E + 1), ∑ y : Fin i.val → Bool,
        if IsHalt lft rgt N root dflt i y then
          prefMass J β (gp lft rgt N root dflt) i.val y *
            (if k ≤ (gAux lft rgt N root dflt i.val y).1.disc.card then (1 : ℝ) else 0)
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hh : IsHalt lft rgt N root dflt i y
    · by_cases hc : k ≤ (gAux lft rgt N root dflt i.val y).1.disc.card <;>
      simp [hh, haltMass, haltVolume, hc]
    · simp [hh]
  rw [heq, h]
  have hconfig : ∀ ω : E → Bool,
      (∑ i : Fin (Fintype.card E + 1),
        if tau lft rgt N root dflt ω = i.val then
          confWeight J β ω *
            (if k ≤ (gAux lft rgt N root dflt i.val
                (ans (gp lft rgt N root dflt) ω i.val)).1.disc.card then (1 : ℝ) else 0)
        else 0) =
        if k ≤ (gAux lft rgt N root dflt (tau lft rgt N root dflt ω)
            (ans (gp lft rgt N root dflt) ω (tau lft rgt N root dflt ω))).1.disc.card
          then confWeight J β ω else 0 := by
    intro ω
    rw [Finset.sum_eq_single (s := Finset.univ)
      (f := fun i : Fin (Fintype.card E + 1) =>
        if tau lft rgt N root dflt ω = i.val then
          confWeight J β ω *
            (if k ≤ (gAux lft rgt N root dflt i.val
                (ans (gp lft rgt N root dflt) ω i.val)).1.disc.card then (1 : ℝ) else 0)
        else 0)
      ⟨tau lft rgt N root dflt ω, tau_lt_succ lft rgt N root dflt ω⟩]
    · by_cases hc : k ≤ (gAux lft rgt N root dflt (tau lft rgt N root dflt ω)
          (ans (gp lft rgt N root dflt) ω (tau lft rgt N root dflt ω))).1.disc.card <;>
        simp [hc]
    · intro b _ hb
      by_cases hc : tau lft rgt N root dflt ω = b.val
      · exact absurd (Fin.ext hc.symm) hb
      · rw [ite_eq_right hc]
    · intro hc
      exact absurd (Finset.mem_univ _) hc
  rw [Finset.sum_congr rfl fun ω _ => hconfig ω]
  have hle : ∀ ω : E → Bool,
      (if k ≤ (gAux lft rgt N root dflt (tau lft rgt N root dflt ω)
          (ans (gp lft rgt N root dflt) ω (tau lft rgt N root dflt ω))).1.disc.card
        then confWeight J β ω else 0) =
        if k ≤ (clusterF lft rgt ω root).card then confWeight J β ω else 0 := by
    intro ω
    have hd := gAux_disc_at_tau lft rgt N root dflt ω
    have hs := disc_card_at_card (lft := lft) (rgt := rgt) N ω root hN
    have hcard : (gAux lft rgt N root dflt (tau lft rgt N root dflt ω)
        (ans (gp lft rgt N root dflt) ω (tau lft rgt N root dflt ω))).1.disc.card =
        min (clusterF lft rgt ω root).card N := by
      rw [← hd, fst_gAux_ans, hs]
    rw [hcard]
    by_cases hc : (clusterF lft rgt ω root).card ≤ N
    · rw [min_eq_left hc]
    · have hgt : N < (clusterF lft rgt ω root).card := lt_of_not_ge hc
      rw [min_eq_right (Nat.le_of_lt hgt)]
      have hr : k ≤ (clusterF lft rgt ω root).card := (lt_of_le_of_lt hkN hgt).le
      rw [ite_eq_left hkN, ite_eq_left hr]
  rw [Finset.sum_congr rfl fun ω _ => hle ω]
  rw [evProb, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ω _
  simp


variable [Finite V] in
open Classical in
/-- The two-intensity comparison on the normalized halt-path law. -/
theorem twoIntensity_tail_le_susceptibility_halted (lft rgt : E → V) (n : ℕ)
    (root : V) (dflt : E) {J : E → ℝ} {A β₁ β₂ : ℝ}
    (hJ : ∀ e : E, 0 < J e) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hA : ∀ v : V, weightAt lft rgt J v = A) (hA0 : 0 ≤ A) (hn : 1 ≤ n) :
    (∑ p ∈ (Finset.univ : Finset (HaltPath lft rgt n root dflt)).filter
      (fun p => n ≤ haltVolume lft rgt n root dflt p.1), haltMass lft rgt n root dflt J β₂ p.1)
      ≤ (2 / (n : ℝ) + 4 * A / β₁ * (β₂ - β₁) ^ 2) *
        ∑ p : HaltPath lft rgt n root dflt,
          haltMass lft rgt n root dflt J β₁ p.1 * (haltVolume lft rgt n root dflt p.1 : ℝ) := by
  let _ := Fintype.ofFinite V
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  have hbudget := klHalt_le_budget (lft := lft) (rgt := rgt) (n := n) (root := root)
    (dflt := dflt) (J := J) (β₁ := β₁) (β₂ := β₂) (A := A) hJ hβ₁ hβ hA hn
  rw [← klHalt_eq_haltMass (lft := lft) (rgt := rgt) (n := n) (root := root)
    (dflt := dflt) (J := J) (β₁ := β₁) (β₂ := β₂)] at hbudget
  have hsum : (∑ j ∈ Finset.Icc 1 n,
      evProb J β₁ {ω : E → Bool | j ≤ (clusterF lft rgt ω root).card}) =
      ∑ j ∈ Finset.Icc 1 n,
        ∑ p : HaltPath lft rgt n root dflt with j ≤ haltVolume lft rgt n root dflt p.1,
          haltMass lft rgt n root dflt J β₁ p.1 := by
    apply Finset.sum_congr rfl
    intro k hk
    simpa only [Finset.sum_filter] using
      (evProb_eq_sum_halted_tail (lft := lft) (rgt := rgt) (N := n) (k := k) (root := root)
        (dflt := dflt) hn (Finset.mem_Icc.mp hk).2 J β₁).symm
  rw [hsum] at hbudget
  exact twoIntensity_tail_le_susceptibility_source
    (f₁ := fun p : HaltPath lft rgt n root dflt => haltMass lft rgt n root dflt J β₁ p.1)
    (f₂ := fun p : HaltPath lft rgt n root dflt => haltMass lft rgt n root dflt J β₂ p.1)
    (vol := fun p : HaltPath lft rgt n root dflt => haltVolume lft rgt n root dflt p.1)
    (fun p => (haltMass_pos hJ hβ₁ p).le) (fun p => haltMass_pos hJ hβ₂ p)
    (sum_haltMass_one lft rgt n root dflt J β₁) (sum_haltMass_one lft rgt n root dflt J β₂)
    hβ₁ hβ hA0 hn hbudget

variable [Fintype V] in
open Classical in
/-- The expected halted volume is the finite-cluster expectation `E |K ∧ n|`, and is therefore
bounded by the full-cluster expectation. -/
theorem expect_haltVolume {n : ℕ} (hn : 1 ≤ n) (lft rgt : E → V)
    (root : V) (dflt : E) (J : E → ℝ) (β : ℝ) :
    (∑ p : HaltPath lft rgt n root dflt,
      haltMass lft rgt n root dflt J β p.1 * (haltVolume lft rgt n root dflt p.1 : ℝ)) =
      ∑ ω : E → Bool, confWeight J β ω *
        ((min (clusterF lft rgt ω root).card n : ℕ) : ℝ) := by
  classical
  have h := sum_halt_eq_sum_atoms (lft := lft) (rgt := rgt) (n := n) (root := root)
    (dflt := dflt) J β (fun i y => ((gAux lft rgt n root dflt i.val y).1.disc.card : ℝ))
  have hconfig : ∀ ω : E → Bool,
      (∑ i : Fin (Fintype.card E + 1),
        if tau lft rgt n root dflt ω = i.val then
          confWeight J β ω *
            (((gAux lft rgt n root dflt i.val
            (ans (gp lft rgt n root dflt) ω i.val)).1.disc.card : ℝ))
        else 0) =
        confWeight J β ω *
          ((gAux lft rgt n root dflt (tau lft rgt n root dflt ω)
            (ans (gp lft rgt n root dflt) ω (tau lft rgt n root dflt ω))).1.disc.card : ℝ) := by
    intro ω
    rw [Finset.sum_eq_single (s := Finset.univ)
      (f := fun i : Fin (Fintype.card E + 1) =>
        if tau lft rgt n root dflt ω = i.val then
          confWeight J β ω *
            (((gAux lft rgt n root dflt i.val
            (ans (gp lft rgt n root dflt) ω i.val)).1.disc.card : ℝ))
        else 0)
      ⟨tau lft rgt n root dflt ω, tau_lt_succ lft rgt n root dflt ω⟩]
    · simp
    · intro b _ hb
      by_cases hc : tau lft rgt n root dflt ω = b.val
      · exact absurd (Fin.ext hc.symm) hb
      · rw [ite_eq_right hc]
    · intro hc
      exact absurd (Finset.mem_univ _) hc
  rw [sum_halt_ite (f := fun p : Σ i : Fin (Fintype.card E + 1), Fin i.val → Bool =>
    haltMass lft rgt n root dflt J β p * (haltVolume lft rgt n root dflt p : ℝ))]
  · suffices hstate : ∀ ω : E → Bool,
        (gAux lft rgt n root dflt (tau lft rgt n root dflt ω)
          (ans (gp lft rgt n root dflt) ω (tau lft rgt n root dflt ω))).1.disc.card =
          min (clusterF lft rgt ω root).card n by
      calc _ = ∑ ω : E → Bool, ∑ i : Fin (Fintype.card E + 1),
          if tau lft rgt n root dflt ω = i.val then
            confWeight J β ω *
              ((gAux lft rgt n root dflt i.val
            (ans (gp lft rgt n root dflt) ω i.val)).1.disc.card : ℝ)
            else 0 := by
            simpa only [haltMass, haltVolume] using h
        _ = ∑ ω : E → Bool, confWeight J β ω *
          ((gAux lft rgt n root dflt (tau lft rgt n root dflt ω)
            (ans (gp lft rgt n root dflt) ω (tau lft rgt n root dflt ω))).1.disc.card : ℝ) := by
            apply Finset.sum_congr rfl
            intro ω _
            rw [hconfig ω]
        _ = _ := by
            apply Finset.sum_congr rfl
            intro ω _
            rw [hstate ω]
    intro ω
    have hd := gAux_disc_at_tau lft rgt n root dflt ω
    have hs := disc_card_at_card (lft := lft) (rgt := rgt) n ω root hn
    rw [← hd, fst_gAux_ans, hs]

variable [Fintype V] in
open Classical in
/-- The finite-box comparison with the normalized halted-transcript entropy input proved. -/
theorem finiteBox_comparison_halted (lft rgt : E → V) {n : ℕ} (hn : 1 ≤ n) {root : V}
    (dflt : E) {J : E → ℝ} {A β₁ β₂ : ℝ}
    (hJ : ∀ e : E, 0 < J e) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hA : ∀ v : V, weightAt lft rgt J v = A) (hA0 : 0 ≤ A) :
    evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      ≤ (2 / (n : ℝ) + 4 * A / β₁ * (β₂ - β₁) ^ 2) *
        ∑ ω : E → Bool, confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ) := by
  have hmain := twoIntensity_tail_le_susceptibility_halted lft rgt n root dflt
    (J := J) (A := A) (β₁ := β₁) (β₂ := β₂) hJ hβ₁ hβ hA hA0 hn
  simp only [Finset.sum_filter] at hmain
  rw [evProb_eq_sum_halted_tail (lft := lft) (rgt := rgt) (N := n) (k := n)
    hn le_rfl J β₂] at hmain
  rw [expect_haltVolume (lft := lft) (rgt := rgt) hn] at hmain
  refine le_trans hmain (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply Finset.sum_le_sum
  intro ω _
  have hm : min (clusterF lft rgt ω root).card n ≤ (clusterF lft rgt ω root).card :=
    min_le_left _ _
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (confWeight_pos hJ hβ₁ ω).le

set_option linter.hashCommand false in
#print axioms LRP.Reveal.twoIntensity_tail_le_susceptibility_halted

set_option linter.hashCommand false in
#print axioms LRP.Reveal.expect_haltVolume

set_option linter.hashCommand false in
#print axioms LRP.Reveal.finiteBox_comparison_halted

end Reveal
end LRP
