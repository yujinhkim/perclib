/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0lefju/m3`, revision 2.



# The finite-box two-intensity comparison with the sharp constant `A / β₁`

Source: T. Hutchcroft, *On the derivation of mean-field percolation critical exponents from the
triangle condition* (arXiv:2106.06400v2), Theorem 3.1 and the proof of Theorem 1.3.

`PercLib.…CriticalVolumeTail.TwoIntensityWindow` proves, at the actual finite box
`(V, E, lft, rgt, J)`, that the event-level generalised Pinsker inequality (3.2) together with
the transcript entropy budget (3.7) give

`P_{β₂}(|K_root| ≥ n) ≤ (2/n + (4A/β₁)(β₂-β₁)²) · E_{β₁}|K_root|`   (`finiteBox_comparison`).

The factor `4` there comes from the source's case split, which in the second case concludes
`P_{β₂}(A)² ≤ 4|P_{β₂}(A) - P_{β₁}(A)|² ≤ 8 D P_{β₂}(A)`, i.e. `P_{β₂}(A) ≤ 8D`
(production's `two_le_add_eight_mul`).  Handling both cases at once gives the sharp statement
`P_{β₂}(A) ≤ 2P_{β₁}(A) + 2D`, so `8` becomes `2` and the constant `4A/β₁` becomes `A/β₁`.

This file restates `finiteBox_comparison` with that sharp constant.  The hypotheses `hDM` and
`hKL` are unchanged, in particular they are still the *same* explicit inputs; only the
arithmetic of the two-case step is sharpened.  The sharp real-variable lemma is
`LRP.Sharp.le_two_mul_add_two_mul` of `SharpTwoCase.lean`, where it is also shown that the
constant `2` is attained (`LRP.Sharp.attained`) and hence cannot be lowered
(`LRP.Sharp.two_le_of_forall`), and that the source's per-case constant `8` is attained *for its
own case* (`LRP.Sharp.eight_sharp`), so the gain is not available inside the case split.

Naming: production now also contains the source-oriented statements
`LRP.event_mass_le_of_kl_source`, `LRP.twoIntensity_tail_le_sum_source` and
`LRP.twoIntensity_tail_le_susceptibility_source` (integrated from `smx0lefju/m1`, direction D),
which carry the source's constants `8κ` and `4A/β₁`.  Those names are left untouched; every
statement of this file whose conclusion is strictly stronger carries the suffix `_sharp`
(`event_mass_le_of_kl_source_sharp`, `twoIntensity_tail_le_sum_source_sharp`,
`twoIntensity_tail_le_susceptibility_source_sharp`), so the two families can be imported
together without any declaration being renamed, deleted or weakened.

Build (from the production root, one file at a time):

`lake env lean -DwarningAsError=true -DautoImplicit=false \
   /path/to/.ultramath/smx0lefju/m3/SharpFiniteBox.lean`
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.TwoIntensityWindow

/-!
# The sharp finite-box comparison
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology
open Finset

namespace LRP
namespace Reveal

section SharpStep

/-- The sharp two-case step: `(a - b)² ≤ 2κ max{a,b}` with `b, κ ≥ 0` gives `a ≤ 2b + 2κ`.

Identical in shape to `LRP.two_le_add_eight_mul` (which concludes `a ≤ 2b + 8κ`), so it is a
drop-in replacement.  This is a local copy of `LRP.Sharp.le_two_mul_add_two_mul` so that this
file depends only on the production package. -/
theorem two_le_add_two_mul_sharp (a b κ : ℝ) (hb : 0 ≤ b) (hκ : 0 ≤ κ)
    (h : (a - b) ^ 2 ≤ 2 * κ * max a b) : a ≤ 2 * b + 2 * κ := by
  have hκ0 : 0 ≤ κ ^ 2 + 2 * κ * b := by nlinarith
  have hsq : κ ^ 2 + 2 * κ * b ≤ (κ + b) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (κ ^ 2 + 2 * κ * b) ≤ κ + b := by
    calc Real.sqrt (κ ^ 2 + 2 * κ * b) ≤ Real.sqrt ((κ + b) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = κ + b := Real.sqrt_sq (by linarith)
  rcases le_or_gt a b with hle | hgt
  · linarith
  · have hmax : max a b = a := max_eq_left hgt.le
    rw [hmax] at h
    have h1 : (a - b) ^ 2 ≤ 2 * κ * (b + (a - b)) := by nlinarith
    have h2 : (a - b - κ) ^ 2 ≤ κ ^ 2 + 2 * κ * b := by nlinarith
    have h3 : a - b - κ ≤ Real.sqrt (κ ^ 2 + 2 * κ * b) := by
      rcases le_or_gt (a - b - κ) 0 with hneg | hpos
      · have := Real.sqrt_nonneg (κ ^ 2 + 2 * κ * b)
        linarith
      · calc a - b - κ = Real.sqrt ((a - b - κ) ^ 2) := (Real.sqrt_sq hpos.le).symm
          _ ≤ Real.sqrt (κ ^ 2 + 2 * κ * b) := Real.sqrt_le_sqrt h2
    linarith

end SharpStep

section FiniteBox

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E}

/-- **The finite-box two-intensity comparison with the sharp constant.**  Same hypotheses as
`finiteBox_comparison` — the box `(V,E,lft,rgt,J)`, `0 < β₁ ≤ β₂`, homogeneity `weightAt = A`,
the event-level generalised Pinsker inequality (3.2) and the entropy budget (3.7) at the event
`{|K_root| ≥ n}` — but with conclusion

`P_{β₂}(|K_root| ≥ n) ≤ (2/n + (A/β₁)(β₂-β₁)²) · E_{β₁}|K_root|`,

i.e. `4A/β₁` replaced by `A/β₁`. -/
theorem finiteBox_comparison_sharp (dflt : E) {J : E → ℝ} {A β₁ β₂ D : ℝ}
    (hJ : ∀ e : E, 0 < J e) (hβ₁ : 0 < β₁) (_hβ : β₁ ≤ β₂)
    (hA : ∀ v : V, weightAt lft rgt J v = A) (_hA0 : 0 ≤ A) (hn : 1 ≤ n)
    (hDM : (evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
              - evProb J β₁ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}) ^ 2
        ≤ 2 * D * max (evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card})
            (evProb J β₁ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}))
    (hKL : D ≤ (β₂ - β₁) ^ 2 / (2 * β₁)
        * ∑ e : E, J e * Rev lft rgt J β₁ n root (Fintype.card E) e) :
    evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      ≤ (2 / (n : ℝ) + A / β₁ * (β₂ - β₁) ^ 2)
        * ∑ ω : E → Bool, confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ) := by
  classical
  set a₂ : ℝ := evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card} with ha₂
  set a₁ : ℝ := evProb J β₁ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card} with ha₁
  set S : ℝ := ∑ j ∈ Finset.Icc 1 n,
    evProb J β₁ {ω : E → Bool | j ≤ (clusterF lft rgt ω root).card} with hS
  set R : ℝ := ∑ e : E, J e * Rev lft rgt J β₁ n root (Fintype.card E) e with hR
  have ha₁0 : 0 ≤ a₁ := evProb_nonneg hJ hβ₁ _
  -- the revealment bound, from the exploration
  have hrev : R ≤ A * S := by
    rw [hR, hS]
    rw [sum_rev_halted (lft := lft) (rgt := rgt) (n := n) (root := root) (dflt := dflt)
      (J := J) (β := β₁) (Fintype.card E) le_rfl]
    exact sum_rev_halted_le (lft := lft) (rgt := rgt) (n := n) (root := root)
      (dflt := dflt) hJ hβ₁ hA hn
  -- the entropy budget
  set κ : ℝ := (β₂ - β₁) ^ 2 / (2 * β₁) * R with hκ
  have hc0 : 0 ≤ (β₂ - β₁) ^ 2 / (2 * β₁) := by positivity
  have hR0 : 0 ≤ R := by
    rw [hR]
    exact Finset.sum_nonneg fun e _ => mul_nonneg (hJ e).le (Rev_nonneg hJ hβ₁ _ e)
  have hκ0 : 0 ≤ κ := mul_nonneg hc0 hR0
  have hmax0 : 0 ≤ max a₂ a₁ := le_trans ha₁0 (le_max_right _ _)
  have hDMκ : (a₂ - a₁) ^ 2 ≤ 2 * κ * max a₂ a₁ := by
    have h2D : 2 * D ≤ 2 * κ := by rw [hκ]; linarith
    calc (a₂ - a₁) ^ 2 ≤ 2 * D * max a₂ a₁ := hDM
      _ ≤ 2 * κ * max a₂ a₁ := mul_le_mul_of_nonneg_right h2D hmax0
  -- the sharp two-case step: `2κ` in place of `8κ`
  have hstep : a₂ ≤ 2 * a₁ + 2 * κ := two_le_add_two_mul_sharp a₂ a₁ κ ha₁0 hκ0 hDMκ
  have h2κ : 2 * κ ≤ A / β₁ * (β₂ - β₁) ^ 2 * S := by
    have heq : 2 * κ = 1 / β₁ * (β₂ - β₁) ^ 2 * R := by
      rw [hκ]
      field_simp
    rw [heq]
    have h1 : 0 ≤ 1 / β₁ * (β₂ - β₁) ^ 2 := by positivity
    calc 1 / β₁ * (β₂ - β₁) ^ 2 * R ≤ 1 / β₁ * (β₂ - β₁) ^ 2 * (A * S) :=
          mul_le_mul_of_nonneg_left hrev h1
      _ = A / β₁ * (β₂ - β₁) ^ 2 * S := by ring
  -- the finite layer cake and Markov
  have hlayer : S ≤ ∑ ω : E → Bool,
      confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ) := by
    rw [hS]
    simp only [evProb, Set.mem_ofPred_eq]
    exact sum_tailMass_le_expect (confWeight J β₁)
      (fun ω => (confWeight_pos hJ hβ₁ ω).le) (fun ω => (clusterF lft rgt ω root).card) n
  have hmarkov : (n : ℝ) * a₁ ≤ ∑ ω : E → Bool,
      confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ) := by
    rw [ha₁]
    simp only [evProb, Set.mem_ofPred_eq]
    exact mul_tailMass_le_expect (confWeight J β₁)
      (fun ω => (confWeight_pos hJ hβ₁ ω).le) (fun ω => (clusterF lft rgt ω root).card) n
  -- final algebra
  set E₁ : ℝ := ∑ ω : E → Bool, confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ) with hE₁
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb : a₁ ≤ E₁ / (n : ℝ) := by
    rw [le_div_iff₀ hnpos]
    linarith [hmarkov]
  have hC : 0 ≤ A / β₁ * (β₂ - β₁) ^ 2 := by positivity
  have hb2 : 2 * a₁ ≤ 2 * (E₁ / (n : ℝ)) := by linarith
  have hstep2 : 2 * (E₁ / (n : ℝ)) + A / β₁ * (β₂ - β₁) ^ 2 * S
      ≤ 2 * (E₁ / (n : ℝ)) + A / β₁ * (β₂ - β₁) ^ 2 * E₁ := by
    have := mul_le_mul_of_nonneg_left hlayer hC
    linarith
  calc a₂ ≤ 2 * a₁ + 2 * κ := hstep
    _ ≤ 2 * (E₁ / (n : ℝ)) + A / β₁ * (β₂ - β₁) ^ 2 * S := by linarith
    _ ≤ 2 * (E₁ / (n : ℝ)) + A / β₁ * (β₂ - β₁) ^ 2 * E₁ := hstep2
    _ = (2 / (n : ℝ) + A / β₁ * (β₂ - β₁) ^ 2) * E₁ := by ring

end FiniteBox

end Reveal
end LRP

/-! ### Axiom audit -/

#print axioms LRP.Reveal.two_le_add_two_mul_sharp
#print axioms LRP.Reveal.finiteBox_comparison_sharp

namespace LRP

section EventBoundReverse

variable {α : Type*} [Fintype α]

/-- **The source's orientation of the event-Pinsker step, sharpened.**  Production's
`LRP.event_mass_le_of_kl_source` states the same thing with `8 κ`; the name here carries `_sharp`
because the conclusion is strictly stronger (`2 κ`, and `2` is optimal by `LRP.Sharp.attained`).
If `κ` bounds the relative entropy
`D(f‖g) = ∑ x, f x log (f x / g x)`, then the *`g`-mass* of any event is at most twice its
`f`-mass plus `2 κ`.

Production's `event_mass_le_of_kl` bounds the `f`-mass instead; the source's proof of (3.8) needs
this direction, because its relative entropy budget (3.7) is `D(X‖Y)` with `X` the `β₁`-law and
its conclusion bounds the `β₂`-mass.  The event inequality `event_mass_diff_sq_le` has a squared
difference on the left, hence the same hypothesis on `D(f‖g)` bounds *either* event mass; this
theorem is the missing direction, and `event_mass_le_of_kl_sharp` below is the other one. -/
theorem event_mass_le_of_kl_source_sharp (f g : α → ℝ) (s : Finset α) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 < g x) (hf1 : ∑ x, f x = 1) (hg1 : ∑ x, g x = 1) {κ : ℝ}
    (hκ : ∑ x, f x * Real.log (f x / g x) ≤ κ) (hκ0 : 0 ≤ κ) :
    ∑ x ∈ s, g x ≤ 2 * (∑ x ∈ s, f x) + 2 * κ := by
  set u : ℝ := ∑ x ∈ s, f x with hu
  set v : ℝ := ∑ x ∈ s, g x with hv
  have hu0 : 0 ≤ u := by rw [hu]; exact Finset.sum_nonneg fun x _ => hf x
  have hmax : 0 ≤ max u v := le_trans hu0 (le_max_left _ _)
  have hkey : (v - u) ^ 2 ≤ 2 * κ * max u v := by
    have h := event_mass_diff_sq_le f g s hf hg hf1 hg1
    have h1 : (∑ x ∈ s, f x - ∑ x ∈ s, g x) ^ 2 = (v - u) ^ 2 := by rw [hu, hv]; ring
    rw [h1, hu, hv] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hmax)
  have hkey' : (v - u) ^ 2 ≤ 2 * κ * max v u := by
    rw [max_comm v u]
    exact hkey
  have hstep := Reveal.two_le_add_two_mul_sharp v u κ hu0 hκ0 hkey'
  rw [hu, hv] at hstep
  exact hstep

/-- **The `f`-orientation of the sharpened event bound**: production's `event_mass_le_of_kl`
with `2 κ` in place of `8 κ`.  Recorded so that both orientations of the event-Pinsker step are
available at the sharp constant. -/
theorem event_mass_le_of_kl_sharp (f g : α → ℝ) (s : Finset α) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 < g x) (hf1 : ∑ x, f x = 1) (hg1 : ∑ x, g x = 1) {κ : ℝ}
    (hκ : ∑ x, f x * Real.log (f x / g x) ≤ κ) (hκ0 : 0 ≤ κ) :
    ∑ x ∈ s, f x ≤ 2 * (∑ x ∈ s, g x) + 2 * κ := by
  set u : ℝ := ∑ x ∈ s, g x with hu
  set v : ℝ := ∑ x ∈ s, f x with hv
  have hu0 : 0 ≤ u := by rw [hu]; exact Finset.sum_nonneg fun x _ => (hg x).le
  have hmax : 0 ≤ max v u := le_trans hu0 (le_max_right _ _)
  have hkey : (v - u) ^ 2 ≤ 2 * κ * max v u := by
    have h := event_mass_diff_sq_le f g s hf hg hf1 hg1
    rw [← hu, ← hv] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hmax)
  have hstep := Reveal.two_le_add_two_mul_sharp v u κ hu0 hκ0 hkey
  rw [hu, hv] at hstep
  exact hstep

end EventBoundReverse

section AssemblySharp

variable {α : Type*} [Fintype α]

/-- **The source's (3.8) in its own orientation, with the sharp constant `A/β₁`.**  Here the
relative entropy budget is `D(f₁‖f₂)` with `f₁` the `β₁`-law — the source's (3.7) direction — and
the conclusion bounds the `β₂`-mass:
`P₂(v ≥ n) ≤ 2 P₁(v ≥ n) + (A/β₁)(β₂-β₁)² ∑_{k=1}^n P₁(v ≥ k)`.
The source's displayed (3.8) has `4A/β₁`; production's `twoIntensity_tail_le_sum` states the
reversed entropy orientation with `4A/β₁`. -/
theorem twoIntensity_tail_le_sum_source_sharp (f₁ f₂ : α → ℝ) (vol : α → ℕ)
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 < f₂ x)
    (h₁ : ∑ x, f₁ x = 1) (h₂ : ∑ x, f₂ x = 1)
    {β₁ β₂ A : ℝ} (hβ₁ : 0 < β₁) (_hβ : β₁ ≤ β₂) (hA : 0 ≤ A) {n : ℕ}
    (hKL : ∑ x, f₁ x * Real.log (f₁ x / f₂ x)
      ≤ (β₂ - β₁) ^ 2 / (2 * β₁) * (A * ∑ k ∈ Finset.Icc 1 n,
          ∑ x ∈ Finset.univ.filter (fun x => k ≤ vol x), f₁ x)) :
    ∑ x ∈ Finset.univ.filter (fun x => n ≤ vol x), f₂ x
      ≤ 2 * (∑ x ∈ Finset.univ.filter (fun x => n ≤ vol x), f₁ x)
        + A / β₁ * (β₂ - β₁) ^ 2
          * ∑ k ∈ Finset.Icc 1 n,
              ∑ x ∈ Finset.univ.filter (fun x => k ≤ vol x), f₁ x := by
  classical
  have hS0 : 0 ≤ ∑ k ∈ Finset.Icc 1 n,
      ∑ x ∈ Finset.univ.filter (fun x => k ≤ vol x), f₁ x :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun x _ => hf₁ x
  have hκ0 : 0 ≤ (β₂ - β₁) ^ 2 / (2 * β₁)
      * (A * ∑ k ∈ Finset.Icc 1 n,
          ∑ x ∈ Finset.univ.filter (fun x => k ≤ vol x), f₁ x) := by
    have h1 : (0 : ℝ) ≤ (β₂ - β₁) ^ 2 / (2 * β₁) := by positivity
    exact mul_nonneg h1 (mul_nonneg hA hS0)
  have hmain := event_mass_le_of_kl_source_sharp f₁ f₂
    (Finset.univ.filter (fun x => n ≤ vol x)) hf₁ hf₂ h₁ h₂ hKL hκ0
  have hcoef : 2 * ((β₂ - β₁) ^ 2 / (2 * β₁)
      * (A * ∑ k ∈ Finset.Icc 1 n, ∑ x ∈ Finset.univ.filter (fun x => k ≤ vol x), f₁ x))
      = A / β₁ * (β₂ - β₁) ^ 2
        * ∑ k ∈ Finset.Icc 1 n,
            ∑ x ∈ Finset.univ.filter (fun x => k ≤ vol x), f₁ x := by
    field_simp
  linarith [hmain]

/-- **The susceptibility form of the source-oriented (3.8), with the sharp constant.**
With the two elementary tail bounds `∑_{k≤n} P₁(v ≥ k) ≤ E₁ v` and `n P₁(v ≥ n) ≤ E₁ v`, the
sharpened comparison gives
`P₂(v ≥ n) ≤ (2/n + (A/β₁)(β₂-β₁)²) E₁ v`,
the finite form of the source's `P_{β₂}(|K| ≥ n) ≤ (2/n + (4/β₁)|β₂-β₁|²) χ_{β₁}` (times `A`),
with `4` replaced by `1`. -/
theorem twoIntensity_tail_le_susceptibility_source_sharp (f₁ f₂ : α → ℝ) (vol : α → ℕ)
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 < f₂ x)
    (h₁ : ∑ x, f₁ x = 1) (h₂ : ∑ x, f₂ x = 1)
    {β₁ β₂ A : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) (hA : 0 ≤ A)
    {n : ℕ} (hn : 1 ≤ n)
    (hKL : ∑ x, f₁ x * Real.log (f₁ x / f₂ x)
      ≤ (β₂ - β₁) ^ 2 / (2 * β₁) * (A * ∑ k ∈ Finset.Icc 1 n,
          ∑ x ∈ Finset.univ.filter (fun x => k ≤ vol x), f₁ x)) :
    ∑ x ∈ Finset.univ.filter (fun x => n ≤ vol x), f₂ x
      ≤ (2 / (n : ℝ) + A / β₁ * (β₂ - β₁) ^ 2)
        * ∑ x, f₁ x * (vol x : ℝ) := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmain := twoIntensity_tail_le_sum_source_sharp f₁ f₂ vol hf₁ hf₂ h₁ h₂ hβ₁ hβ hA hKL
  have hmarkov := mul_tailMass_le_expect f₁ hf₁ vol n
  have htail := sum_tailMass_le_expect f₁ hf₁ vol n
  have hb : ∑ x ∈ Finset.univ.filter (fun x => n ≤ vol x), f₁ x
      ≤ (∑ x, f₁ x * (vol x : ℝ)) / (n : ℝ) := by
    rw [le_div_iff₀ hnpos]
    nlinarith [hmarkov]
  have hC : 0 ≤ A / β₁ * (β₂ - β₁) ^ 2 := by positivity
  calc ∑ x ∈ Finset.univ.filter (fun x => n ≤ vol x), f₂ x
      ≤ 2 * (∑ x ∈ Finset.univ.filter (fun x => n ≤ vol x), f₁ x)
        + A / β₁ * (β₂ - β₁) ^ 2
          * ∑ k ∈ Finset.Icc 1 n,
              ∑ x ∈ Finset.univ.filter (fun x => k ≤ vol x), f₁ x := hmain
    _ ≤ 2 * ((∑ x, f₁ x * (vol x : ℝ)) / (n : ℝ))
        + A / β₁ * (β₂ - β₁) ^ 2 * ∑ x, f₁ x * (vol x : ℝ) := by
        have h1 : 2 * (∑ x ∈ Finset.univ.filter (fun x => n ≤ vol x), f₁ x)
            ≤ 2 * ((∑ x, f₁ x * (vol x : ℝ)) / (n : ℝ)) := by linarith
        have h2 : A / β₁ * (β₂ - β₁) ^ 2
            * ∑ k ∈ Finset.Icc 1 n, ∑ x ∈ Finset.univ.filter (fun x => k ≤ vol x), f₁ x
            ≤ A / β₁ * (β₂ - β₁) ^ 2 * ∑ x, f₁ x * (vol x : ℝ) :=
          mul_le_mul_of_nonneg_left htail hC
        linarith
    _ = (2 / (n : ℝ) + A / β₁ * (β₂ - β₁) ^ 2) * ∑ x, f₁ x * (vol x : ℝ) := by
        ring

end AssemblySharp

end LRP

#print axioms LRP.event_mass_le_of_kl_sharp
#print axioms LRP.event_mass_le_of_kl_source_sharp
#print axioms LRP.twoIntensity_tail_le_sum_source_sharp
#print axioms LRP.twoIntensity_tail_le_susceptibility_source_sharp

/-! ### An exact instance forcing the source orientation

The event inequality `event_mass_diff_sq_le_source` has a square on the left, so *given* a bound
on `D(f₁‖f₂)` it bounds either event mass: the two conclusions are interchangeable.  What is not
interchangeable is the entropy budget itself, because `D(f₁‖f₂)` and `D(f₂‖f₁)` are different
numbers and the source's (3.7) supplies the former with revealment weight `Rev_{β₁}`.

The instance below is exact: on a two-point space with `f₁ = (4/5, 1/5)` and `f₂ = (1/2, 1/2)`,

`D(f₁‖f₂) = (4/5)log(8/5) + (1/5)log(2/5) < (1/2)log(25/16) = D(f₂‖f₁)`,

an inequality equivalent to `2^23 < 5^10` (both are `8388608 < 9765625`).  At the single budget
`κ = (D(f₁‖f₂) + D(f₂‖f₁))/2` the source-oriented hypothesis holds and the reversed one fails, so
`twoIntensity_tail_le_sum_source_sharp` applies at `κ` while production's
`twoIntensity_tail_le_sum` (hypothesis `D(f₂‖f₁) ≤ κ`) does not: the source orientation is forced.
-/

namespace LRP

section OrientationInstance

/-- The `β₁` law on two points: `(4/5, 1/5)`. -/
noncomputable def orientF1 : Bool → ℝ := fun b => if b then 1 / 5 else 4 / 5

/-- The `β₂` law on two points: `(1/2, 1/2)`. -/
noncomputable def orientF2 : Bool → ℝ := fun _ => 1 / 2

lemma orientF1_nonneg : ∀ x, 0 ≤ orientF1 x := by
  intro x
  cases x <;> norm_num [orientF1]

lemma orientF2_pos : ∀ x, 0 < orientF2 x := by
  intro x
  cases x <;> norm_num [orientF2]

lemma orientF1_sum : (∑ x : Bool, orientF1 x) = 1 := by
  rw [Fintype.sum_bool]
  simp [orientF1]
  norm_num

lemma orientF2_sum : (∑ x : Bool, orientF2 x) = 1 := by
  rw [Fintype.sum_bool]
  simp [orientF2]
  norm_num

lemma orient_KL12 :
    (∑ x : Bool, orientF1 x * Real.log (orientF1 x / orientF2 x))
      = 4 / 5 * Real.log (8 / 5) + 1 / 5 * Real.log (2 / 5) := by
  rw [Fintype.sum_bool]
  simp [orientF1, orientF2]
  linarith

lemma orient_KL21 :
    (∑ x : Bool, orientF2 x * Real.log (orientF2 x / orientF1 x))
      = 1 / 2 * Real.log (25 / 16) := by
  rw [Fintype.sum_bool]
  simp [orientF1, orientF2]
  have hmul : Real.log (5 / 2) + Real.log (5 / 8) = Real.log (25 / 16) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith [hmul]

/-- `23 log 2 < 10 log 5`, i.e. `2^23 < 5^10`. -/
lemma orient_log_bound : (23 : ℝ) * Real.log 2 < 10 * Real.log 5 := by
  have hpow : (2 : ℝ) ^ 23 < 5 ^ 10 := by norm_num
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2 ^ 23) hpow
  rwa [Real.log_pow, Real.log_pow] at h

/-- **The exact orientation comparison**: the `β₁`-relative entropy is strictly smaller than the
reversed one. -/
theorem orient_KL12_lt_KL21 :
    (∑ x : Bool, orientF1 x * Real.log (orientF1 x / orientF2 x))
      < ∑ x : Bool, orientF2 x * Real.log (orientF2 x / orientF1 x) := by
  rw [orient_KL12, orient_KL21]
  have hlog := orient_log_bound
  have e1 : Real.log (8 / 5 : ℝ) = 3 * Real.log 2 - Real.log 5 := by
    rw [show (8 / 5 : ℝ) = 2 ^ 3 / 5 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    ring
  have e2 : Real.log (2 / 5 : ℝ) = Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
  have e3 : Real.log (25 / 16 : ℝ) = 2 * Real.log 5 - 4 * Real.log 2 := by
    rw [show (25 / 16 : ℝ) = 5 ^ 2 / 2 ^ 4 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [e1, e2, e3]
  linarith

/-- The budget halfway between the two relative entropies. -/
noncomputable def orientKappa : ℝ :=
  ((∑ x : Bool, orientF1 x * Real.log (orientF1 x / orientF2 x))
    + ∑ x : Bool, orientF2 x * Real.log (orientF2 x / orientF1 x)) / 2

/-- At `κ` the source-oriented budget `D(f₁‖f₂) ≤ κ` holds. -/
theorem orientKappa_source :
    (∑ x : Bool, orientF1 x * Real.log (orientF1 x / orientF2 x)) ≤ orientKappa := by
  have h := orient_KL12_lt_KL21
  rw [orientKappa]
  linarith

/-- At the same `κ` the reversed budget `D(f₂‖f₁) ≤ κ` **fails**. -/
theorem orientKappa_reverse_fails :
    ¬ ((∑ x : Bool, orientF2 x * Real.log (orientF2 x / orientF1 x)) ≤ orientKappa) := by
  have h := orient_KL12_lt_KL21
  rw [orientKappa]
  linarith

/-- The logs of the comparison instance, local copies for reuse. -/
lemma orient_log85 : Real.log (8 / 5 : ℝ) = 3 * Real.log 2 - Real.log 5 := by
  rw [show (8 / 5 : ℝ) = 2 ^ 3 / 5 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast
  ring

lemma orient_log16 : Real.log (25 / 16 : ℝ) = 2 * Real.log 5 - 4 * Real.log 2 := by
  rw [show (25 / 16 : ℝ) = 5 ^ 2 / 2 ^ 4 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- `D(f₁‖f₂) ≥ 0`, from `2^13 > 5^5`. -/
lemma orientD1_nonneg :
    0 ≤ ∑ x : Bool, orientF1 x * Real.log (orientF1 x / orientF2 x) := by
  have hlog : Real.log (2 / 5 : ℝ) = Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
  rw [orient_KL12, orient_log85, hlog]
  have hpow : (5 : ℝ) ^ 5 < 2 ^ 13 := by norm_num
  have hlt : 5 * Real.log 5 < 13 * Real.log 2 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 5 ^ 5) hpow
    rwa [Real.log_pow, Real.log_pow] at h
  linarith

/-- `D(f₂‖f₁) > 0`, since `25/16 > 1`. -/
lemma orientD2_nonneg :
    0 ≤ ∑ x : Bool, orientF2 x * Real.log (orientF2 x / orientF1 x) := by
  rw [orient_KL21]
  have hpos : 0 < Real.log (25 / 16 : ℝ) := Real.log_pos (by norm_num)
  linarith

/-- The budget `κ` is nonnegative. -/
lemma orientKappa_nonneg : 0 ≤ orientKappa := by
  have h1 := orientD1_nonneg
  have h2 := orientD2_nonneg
  rw [orientKappa]
  linarith

/-- The tail sum `∑_{k=1}^{1} P_{f₁}(vol ≥ k)` for the constant volume `vol ≡ 1` is `1`. -/
lemma orient_tailsum : (∑ k ∈ Finset.Icc 1 1,
    ∑ x ∈ (Finset.univ.filter (fun _x : Bool => k ≤ (1 : ℕ))), orientF1 x) = 1 := by
  rw [show Finset.Icc 1 1 = ({1} : Finset ℕ) by simp, Finset.sum_singleton]
  have hfilt : (Finset.univ.filter (fun _x : Bool => (1 : ℕ) ≤ 1)) = Finset.univ := by simp
  rw [hfilt, orientF1_sum]

/-- **The sharpened source-oriented comparison applies at `κ`.**  With `β₁ = 1`, `β₂ = 2`,
`A = 2κ`, constant volume `vol ≡ 1` and `n = 1`, the budget `D(f₁‖f₂) ≤ κ` of the previous lemma
is exactly the hypothesis of `twoIntensity_tail_le_sum_source_sharp`, whose conclusion reads
`1 ≤ 2 + 2κ`. -/
theorem orient_cutoff_at_kappa :
    (∑ x ∈ (Finset.univ.filter (fun _x : Bool => (1 : ℕ) ≤ 1)), orientF2 x)
      ≤ 2 * (∑ x ∈ (Finset.univ.filter (fun _x : Bool => (1 : ℕ) ≤ 1)), orientF1 x)
        + (2 * orientKappa) / 1 * ((2 : ℝ) - 1) ^ 2 * (∑ k ∈ Finset.Icc 1 1,
            ∑ x ∈ (Finset.univ.filter (fun _x : Bool => k ≤ (1 : ℕ))), orientF1 x) := by
  refine twoIntensity_tail_le_sum_source_sharp (vol := fun _ => 1) orientF1 orientF2
    orientF1_nonneg orientF2_pos orientF1_sum orientF2_sum (β₁ := 1) (β₂ := 2)
    (A := 2 * orientKappa) (by norm_num) (by norm_num)
    (by linarith [orientKappa_nonneg]) (n := 1) ?_
  rw [orient_tailsum]
  have hk := orientKappa_source
  nlinarith [hk]

/-- **The reversed hypothesis fails at the same data.**  This is the hypothesis of production's
`LRP.twoIntensity_tail_le_sum` (reversed entropy orientation) instantiated at `β₁ = 1`, `β₂ = 2`,
`A = 2κ`, `vol ≡ 1`, `n = 1`; it is false at `κ`, so that theorem yields nothing here while
`twoIntensity_tail_le_sum_source_sharp` does. -/
theorem orient_reversed_hypothesis_fails :
    ¬ ((∑ x : Bool, orientF2 x * Real.log (orientF2 x / orientF1 x))
        ≤ ((2 : ℝ) - 1) ^ 2 / (2 * 1) * ((2 * orientKappa) * (∑ k ∈ Finset.Icc 1 1,
            ∑ x ∈ (Finset.univ.filter (fun _x : Bool => k ≤ (1 : ℕ))), orientF1 x))) := by
  rw [orient_tailsum]
  have h := orientKappa_reverse_fails
  intro hcon
  apply h
  nlinarith [hcon]

end OrientationInstance

end LRP

#print axioms LRP.orient_KL12_lt_KL21
#print axioms LRP.orientKappa_nonneg
#print axioms LRP.orientKappa_source
#print axioms LRP.orientKappa_reverse_fails
#print axioms LRP.orient_cutoff_at_kappa
#print axioms LRP.orient_reversed_hypothesis_fails

namespace PercLib.CriticalLRP
namespace Orchestration
namespace SourceModelData

variable (M : SourceModelData)

/-- **The source's `thm:DM_Chi` with the constant `A` halved twice: `A/4`.**  Production's
`TwoIntensityTailComparisonENN A` is the statement with coefficient `4A/β₁`; feeding
`lawTailAt_le_of_window` the argument `A/4` turns that coefficient into `A/β₁`, which is exactly
the sharpened window hypothesis produced by `finiteBox_comparison_sharp`.  Hence the sharpened
input yields `M.TwoIntensityTailComparisonENN (A / 4)`.

No new measure theory is needed: this is production's parametric window passage
(`lawTailAt_le_of_window`) instantiated at `A / 4`. -/
theorem twoIntensityTailComparisonENN_of_window_sharp {A : ℝ} (hA : 0 ≤ A)
    (F : ℕ → Finset M.V) (hmono : Monotone F) (hF : ∀ s : Finset M.V, ∃ m, s ⊆ F m)
    (hwin : ∀ (β₁ β₂ : ℝ≥0) (m n : ℕ), 0 < β₁ → β₁ ≤ β₂ → 1 ≤ n →
      (M.law β₂) {ω : Config M.V | (n : ℝ≥0∞) ≤
          clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V)}
        ≤ ENNReal.ofReal (2 / (n : ℝ) + A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
            * ∫⁻ ω, clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V) ∂(M.law β₁)) :
    M.TwoIntensityTailComparisonENN (A / 4) := by
  have hA4 : 0 ≤ A / 4 := by linarith
  refine M.twoIntensityTailComparisonENN_of_window hA4 F hmono hF ?_
  intro β₁ β₂ m n hβ₁ hβ hn
  have hkey : (2 / (n : ℝ) + 4 * (A / 4) / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
      = 2 / (n : ℝ) + A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 := by
    have hβ₁' : (β₁ : ℝ) ≠ 0 := by exact_mod_cast hβ₁.ne'
    field_simp
  rw [hkey]
  exact hwin β₁ β₂ m n hβ₁ hβ hn

/-- The real-valued (`.toReal`) form of the sharpened comparison: the sharpened window input
yields `M.TwoIntensityTailComparisonFinite (A / 4)`, i.e. the source's comparison with
coefficient `A/β₁` in place of `4A/β₁`. -/
theorem twoIntensityTailComparisonFinite_of_window_sharp {A : ℝ} (hA : 0 ≤ A)
    (F : ℕ → Finset M.V) (hmono : Monotone F) (hF : ∀ s : Finset M.V, ∃ m, s ⊆ F m)
    (hwin : ∀ (β₁ β₂ : ℝ≥0) (m n : ℕ), 0 < β₁ → β₁ ≤ β₂ → 1 ≤ n →
      (M.law β₂) {ω : Config M.V | (n : ℝ≥0∞) ≤
          clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V)}
        ≤ ENNReal.ofReal (2 / (n : ℝ) + A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
            * ∫⁻ ω, clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V) ∂(M.law β₁)) :
    M.TwoIntensityTailComparisonFinite (A / 4) := by
  have hA4 : 0 ≤ A / 4 := by linarith
  refine M.twoIntensityTailComparisonFinite_of_window hA4 F hmono hF ?_
  intro β₁ β₂ m n hβ₁ hβ hn
  have hkey : (2 / (n : ℝ) + 4 * (A / 4) / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
      = 2 / (n : ℝ) + A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 := by
    have hβ₁' : (β₁ : ℝ) ≠ 0 := by exact_mod_cast hβ₁.ne'
    field_simp
  rw [hkey]
  exact hwin β₁ β₂ m n hβ₁ hβ hn

/-! ### Axiom audit of the window-level sharpening -/

#print axioms twoIntensityTailComparisonENN_of_window_sharp
#print axioms twoIntensityTailComparisonFinite_of_window_sharp

end SourceModelData
end Orchestration
end PercLib.CriticalLRP
