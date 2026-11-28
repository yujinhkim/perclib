/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0lefju/m1`, direction D.

# The accepted finite-box comparison with its `hDM` hypothesis derived

The accepted finite-box package `.ultramath/smx01s0xw/m2/Added.lean` proves
`LRP.Reveal.finiteBox_comparison`: for the finite weighted box `(V, E, lft, rgt, J)`,
`0 < β₁ ≤ β₂`, homogeneous weights `weightAt = A` and `n ≥ 1`,
`P_{β₂}(|K_root| ≥ n) ≤ (2/n + (4A/β₁)(β₂-β₁)²) E_{β₁}|K_root|` from three inputs:

* `hDM`, the event-level generalised Pinsker inequality
  `(a₂ - a₁)² ≤ 2 D max {a₂, a₁}` at the event `{|K_root| ≥ n}` for an unspecified `D`;
* `hKL`, the relative entropy budget `D ≤ ((β₂-β₁)²/(2β₁)) ∑_e J_e Rev_{β₁}(e)`;
* the revealment estimate, which is *proved* there and in production's `Entropy/Revealment.lean`
  (`revealment_budget_stopped`).

This file removes the separate `hDM` input: if `D` is the actual transcript divergence in the
source's orientation,
`D = ∑_x prefMass_{β₁}(x) log (prefMass_{β₁}(x) / prefMass_{β₂}(x))`
over the depth-`|E|` answer paths of the exploration plan, then `hDM` follows from `hKL` alone by
`LRP.event_mass_diff_sq_le_of_kl_source` (the source-oriented generalised Pinsker inequality)
applied to the transcript masses, together with the identification `hEv` of the two event masses
with transcript masses.  The revealment budget is production's theorem, not a hypothesis.

The remaining non-derived inputs are exactly

* `hEv₁`, `hEv₂`: the event `{|K_root| ≥ n}` is computed by the plan, i.e. its `β`-mass is the
  transcript mass of a set `s` of answer paths (the source's "`T` Borel-computes the event");
* `hKL`: the transcript chain rule giving the source's (3.7) at the source orientation, i.e. the
  relative entropy from the `β₁` transcript to the `β₂` one.  This is the content of the finite
  stopped-transcript chain rule; it is not proved here.

Both are stated explicitly, and nothing about the conclusion is assumed.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.TailSource
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.TwoIntensityWindow

/-!
# The finite-box comparison from the source-oriented transcript divergence
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace LRP
namespace Reveal

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {n : ℕ} {root : V}

/-- **The accepted finite-box comparison with the generalised Pinsker input derived from the
transcript divergence.**  For the finite weighted box, `0 < β₁ ≤ β₂`, homogeneous weights
`weightAt = A`, `n ≥ 1`, a set `s` of depth-`|E|` answer paths whose transcript mass is the event
mass under both laws (`hEv₁`, `hEv₂`), and the source's relative entropy budget (3.7) at the
source orientation (`hKL`), the two-intensity comparison holds:
`P_{β₂}(|K_root| ≥ n) ≤ (2/n + (4A/β₁)(β₂-β₁)²) E_{β₁}|K_root|`.

The revealment estimate is `LRP.Reveal.revealment_budget_stopped`, proved from the exploration. -/
theorem finiteBox_comparison_of_sourceKL (σ : QueryPlan E) {J : E → ℝ} {A β₁ β₂ : ℝ}
    (hJ : ∀ e : E, 0 < J e) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hA : ∀ v : V, weightAt lft rgt J v = A) (hA0 : 0 ≤ A) (hn : 1 ≤ n)
    (s : Finset (Fin (Fintype.card E) → Bool))
    (hEv₁ : evProb J β₁ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      = ∑ x ∈ s, prefMass J β₁ σ (Fintype.card E) x)
    (hEv₂ : evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      = ∑ x ∈ s, prefMass J β₂ σ (Fintype.card E) x)
    (hKL : (∑ x : Fin (Fintype.card E) → Bool,
        prefMass J β₁ σ (Fintype.card E) x
          * Real.log (prefMass J β₁ σ (Fintype.card E) x
              / prefMass J β₂ σ (Fintype.card E) x))
      ≤ (β₂ - β₁) ^ 2 / (2 * β₁)
        * ∑ e : E, J e * Rev lft rgt J β₁ n root (Fintype.card E) e) :
    evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      ≤ (2 / (n : ℝ) + 4 * A / β₁ * (β₂ - β₁) ^ 2)
        * ∑ ω : E → Bool, confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ) := by
  classical
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  set a₂ : ℝ := evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card} with ha₂
  set a₁ : ℝ := evProb J β₁ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card} with ha₁
  set S : ℝ := ∑ j ∈ Finset.Icc 1 n,
    evProb J β₁ {ω : E → Bool | j ≤ (clusterF lft rgt ω root).card} with hS
  set R : ℝ := ∑ e : E, J e * Rev lft rgt J β₁ n root (Fintype.card E) e with hR
  have ha₁0 : 0 ≤ a₁ := evProb_nonneg hJ hβ₁ _
  -- the generalised Pinsker inequality at the event, in the source orientation
  have hDM' : (∑ x ∈ s, prefMass J β₂ σ (Fintype.card E) x
        - ∑ x ∈ s, prefMass J β₁ σ (Fintype.card E) x) ^ 2
      ≤ 2 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R)
        * max (∑ x ∈ s, prefMass J β₂ σ (Fintype.card E) x)
            (∑ x ∈ s, prefMass J β₁ σ (Fintype.card E) x) :=
    event_mass_diff_sq_le_of_kl_source (prefMass J β₁ σ (Fintype.card E))
      (prefMass J β₂ σ (Fintype.card E)) s
      (fun x => (prefMass_pos hJ hβ₁ _ x).le) (fun x => prefMass_pos hJ hβ₂ _ x)
      (prefMass_sum J β₁ σ _) (prefMass_sum J β₂ σ _) hKL
  rw [← hEv₂, ← hEv₁] at hDM'
  -- the revealment budget of the exploration, proved in production
  have hrev : R ≤ A * S := by
    rw [hR, hS]
    exact revealment_budget_stopped hJ hβ₁ hA hn root
  have hR0 : 0 ≤ R := by
    rw [hR]
    exact Finset.sum_nonneg fun e _ => mul_nonneg (hJ e).le (Rev_nonneg hJ hβ₁ _ e)
  have hκ0 : 0 ≤ (β₂ - β₁) ^ 2 / (2 * β₁) * R := by
    have h1 : (0 : ℝ) ≤ (β₂ - β₁) ^ 2 / (2 * β₁) := by positivity
    exact mul_nonneg h1 hR0
  have hstep : a₂ ≤ 2 * a₁ + 8 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R) :=
    two_le_add_eight_mul a₂ a₁ _ ha₁0 hκ0 hDM'
  have h8 : 8 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R) ≤ 4 * A / β₁ * (β₂ - β₁) ^ 2 * S := by
    have heq : 8 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R) = 4 / β₁ * (β₂ - β₁) ^ 2 * R := by
      field_simp
      ring
    rw [heq]
    have h4 : (0 : ℝ) ≤ 4 / β₁ * (β₂ - β₁) ^ 2 := by positivity
    calc 4 / β₁ * (β₂ - β₁) ^ 2 * R ≤ 4 / β₁ * (β₂ - β₁) ^ 2 * (A * S) :=
          mul_le_mul_of_nonneg_left hrev h4
      _ = 4 * A / β₁ * (β₂ - β₁) ^ 2 * S := by ring
  -- the finite layer cake and Markov's inequality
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
  set E₁ : ℝ := ∑ ω : E → Bool, confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ) with hE₁
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb : a₁ ≤ E₁ / (n : ℝ) := by
    rw [le_div_iff₀ hnpos]
    linarith [hmarkov]
  have hC : 0 ≤ 4 * A / β₁ * (β₂ - β₁) ^ 2 := by positivity
  have hstep2 : 2 * (E₁ / (n : ℝ)) + 4 * A / β₁ * (β₂ - β₁) ^ 2 * S
      ≤ 2 * (E₁ / (n : ℝ)) + 4 * A / β₁ * (β₂ - β₁) ^ 2 * E₁ := by
    have hle := mul_le_mul_of_nonneg_left hlayer hC
    linarith
  calc a₂ ≤ 2 * a₁ + 8 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R) := hstep
    _ ≤ 2 * (E₁ / (n : ℝ)) + 4 * A / β₁ * (β₂ - β₁) ^ 2 * S := by linarith
    _ ≤ 2 * (E₁ / (n : ℝ)) + 4 * A / β₁ * (β₂ - β₁) ^ 2 * E₁ := hstep2
    _ = (2 / (n : ℝ) + 4 * A / β₁ * (β₂ - β₁) ^ 2) * E₁ := by ring

end Reveal
end LRP

namespace LRP
namespace Reveal

set_option linter.hashCommand false in
#print axioms finiteBox_comparison_of_sourceKL

end Reveal
end LRP
