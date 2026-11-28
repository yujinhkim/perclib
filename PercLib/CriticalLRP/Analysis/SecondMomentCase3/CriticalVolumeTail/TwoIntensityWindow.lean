/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the independently reviewed Ultramath candidate `smx01s0xw/m2`, revised `d4`.

# Finite-box and finite-window two-intensity comparisons

Source: Hutchcroft, *On the derivation of mean-field percolation critical exponents from the
triangle condition* (arXiv:2106.06400), Theorems 1.3 and 3.1.

This module combines the actual finite cluster-exploration/revealment bound, finite layer cake,
and generalised Pinsker/two-case assembly.  Its event-level inputs `hDM` and `hKL` remain explicit
hypotheses; the canonical window comparison `hwin` is not an assumption about the conclusion itself.
A two-vertex one-edge example discharges both entropy premises for every `0 < β₁ ≤ β₂`.
The general stopped-transcript chain rule and the vertex-window/finite-edge-box identification
remain open and are not asserted here.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.GreedyPlan
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.TailAssembly
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.CanonicalTail

/-!
# Finite-box and finite-window tail comparisons
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology
open Finset


namespace LRP
namespace Reveal

/-! ## The finite-box two-intensity comparison

The finite box is the finite weighted graph `(V, E, lft, rgt, J)` of `LRP.Revealment`, with
configuration `ω : E → Bool`, product law `confWeight J β`, and cluster volume
`|K_root| = (clusterF lft rgt ω root).card`.  The event `{|K_root| ≥ n}` is the event of the
source's proof; by `event_iff_gAux_disc` and `evProb_event_eq_sum` it is decided by the
stopping answer path of the greedy cluster exploration, whose revealment probability is
`Rev lft rgt J β n root (Fintype.card E) e`.

The two probabilistic inputs are the source's Theorem 3.1 ingredients, stated at the event:
the generalised Pinsker inequality `(3.2)` with a relative entropy `D`, and the relative
entropy budget `(3.7)` `D ≤ (β₂-β₁)²/(2β₁) ∑_e J_e Rev_{β₁}(e)`.  The revealment input is
*proved* here from the exploration (`sum_rev_halted_le`), and the finite layer cake is the
accepted `Entropy/TailAssembly.lean` combinatorics instantiated at the cluster volume. -/

section FiniteBox

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E}

omit [Fintype V] in
/-- The revealment probability is nonnegative. -/
theorem Rev_nonneg {J : E → ℝ} (hJ : ∀ e, 0 < J e) {β : ℝ} (hβ : 0 < β)
    (k : ℕ) (e : E) : 0 ≤ Rev lft rgt J β n root k e :=
  evProb_nonneg hJ hβ _

/-- **The finite-box two-intensity comparison.**  For the finite weighted box `(V,E,lft,rgt,J)`,
`0 < β₁ ≤ β₂`, homogeneity `weightAt = A`, and an event-level relative entropy `D` between the
two laws of the event-computing transcript satisfying

* the generalised Pinsker inequality (3.2) at the event `{|K_root| ≥ n}`, and
* the source's transcript entropy budget (3.7) `D ≤ (β₂-β₁)²/(2β₁) ∑_e J_e Rev_{β₁}(e)`,

one obtains
`P_{β₂}(|K_root| ≥ n) ≤ (2/n + (4A/β₁)(β₂-β₁)²) · E_{β₁}|K_root|`.
The revealment estimate is *proved* (`sum_rev_halted_le`), and the two tail-sum bounds are the
finite layer cake of `TailAssembly`. -/
theorem finiteBox_comparison (dflt : E) {J : E → ℝ} {A β₁ β₂ D : ℝ}
    (hJ : ∀ e : E, 0 < J e) (hβ₁ : 0 < β₁) (_hβ : β₁ ≤ β₂)
    (hA : ∀ v : V, weightAt lft rgt J v = A) (hA0 : 0 ≤ A) (hn : 1 ≤ n)
    (hDM : (evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
              - evProb J β₁ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}) ^ 2
        ≤ 2 * D * max (evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card})
            (evProb J β₁ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}))
    (hKL : D ≤ (β₂ - β₁) ^ 2 / (2 * β₁)
        * ∑ e : E, J e * Rev lft rgt J β₁ n root (Fintype.card E) e) :
    evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      ≤ (2 / (n : ℝ) + 4 * A / β₁ * (β₂ - β₁) ^ 2)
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
  have hstep : a₂ ≤ 2 * a₁ + 8 * κ := two_le_add_eight_mul a₂ a₁ κ ha₁0 hκ0 hDMκ
  have h8 : 8 * κ ≤ 4 * A / β₁ * (β₂ - β₁) ^ 2 * S := by
    have heq : 8 * κ = 4 / β₁ * (β₂ - β₁) ^ 2 * R := by
      rw [hκ]
      field_simp
      ring
    rw [heq]
    have h4 : 0 ≤ 4 / β₁ * (β₂ - β₁) ^ 2 := by positivity
    calc 4 / β₁ * (β₂ - β₁) ^ 2 * R ≤ 4 / β₁ * (β₂ - β₁) ^ 2 * (A * S) :=
          mul_le_mul_of_nonneg_left hrev h4
      _ = 4 * A / β₁ * (β₂ - β₁) ^ 2 * S := by ring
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
  have hC : 0 ≤ 4 * A / β₁ * (β₂ - β₁) ^ 2 := by positivity
  have hb2 : 2 * a₁ ≤ 2 * (E₁ / (n : ℝ)) := by linarith
  have hstep2 : 2 * (E₁ / (n : ℝ)) + 4 * A / β₁ * (β₂ - β₁) ^ 2 * S
      ≤ 2 * (E₁ / (n : ℝ)) + 4 * A / β₁ * (β₂ - β₁) ^ 2 * E₁ := by
    have := mul_le_mul_of_nonneg_left hlayer hC
    linarith
  calc a₂ ≤ 2 * a₁ + 8 * κ := hstep
    _ ≤ 2 * (E₁ / (n : ℝ)) + 4 * A / β₁ * (β₂ - β₁) ^ 2 * S := by linarith
    _ ≤ 2 * (E₁ / (n : ℝ)) + 4 * A / β₁ * (β₂ - β₁) ^ 2 * E₁ := hstep2
    _ = (2 / (n : ℝ) + 4 * A / β₁ * (β₂ - β₁) ^ 2) * E₁ := by ring

end FiniteBox

end Reveal
end LRP

namespace LRP
namespace Reveal

/-! ## Non-vacuity witness: the two-vertex, one-edge box with `n = 2`

The finite box is `LRP.Reveal`'s example: vertices `Bool`, one edge `()` from `false` to `true`,
weight `exJ = 1`, root `false`, and `A = 1`.  For `n = 2` the event `{|K_root| ≥ 2}` is exactly
"the edge is open", and the greedy exploration reveals it at its first step (`Rev = 1`).  Both
probabilistic hypotheses of `finiteBox_comparison` are proved here from the accepted Lemma 3.3
(`bkl_openProb_le`) and the binary Pinsker inequality, so the finite-box comparison at
`β₁ < β₂` is an unconditional theorem for this box. -/

section Witness

theorem adj_ex_false (ω : Unit → Bool) (h : ω () = false) {x y : Bool} :
    ¬ Adj exLft exRgt ω x y := by
  rintro ⟨e, hop, -⟩
  have he : e = () := Subsingleton.elim e ()
  subst he
  rw [h] at hop
  exact Bool.false_ne_true hop

theorem reach_ex_false (ω : Unit → Bool) (h : ω () = false) {v : Bool} :
    Reach exLft exRgt ω false v → v = false := by
  intro hv
  induction hv with
  | refl => rfl
  | tail _ hadj _ => exact absurd hadj (adj_ex_false ω h)

/-- The cluster of the root in the two-vertex, one-edge example. -/
theorem ex_clusterF (ω : Unit → Bool) :
    clusterF exLft exRgt ω false
      = if ω () = true then (Finset.univ : Finset Bool) else {false} := by
  classical
  ext v
  rw [mem_clusterF]
  by_cases h : ω () = true
  · have hif : (if ω () = true then (Finset.univ : Finset Bool) else {false})
        = Finset.univ := by simp only [h, ite_true]
    rw [hif]
    simp only [Finset.mem_univ, iff_true]
    match v with
    | false => exact reach_refl exLft exRgt ω false
    | true => exact reach_of_adj ⟨(), h, Or.inl ⟨rfl, rfl⟩⟩
  · have hf : ω () = false := by cases hv : ω () <;> simp_all
    have hif : (if ω () = true then (Finset.univ : Finset Bool) else {false})
        = {false} := by simp only [hf, Bool.false_eq_true, ite_false]
    rw [hif]
    simp only [Finset.mem_singleton]
    exact ⟨fun hr => reach_ex_false ω hf hr, fun hv => hv ▸ reach_refl exLft exRgt ω false⟩

/-- The cardinality of the root cluster in the two-vertex example. -/
theorem ex_clusterF_card (ω : Unit → Bool) :
    (clusterF exLft exRgt ω false).card = if ω () = true then 2 else 1 := by
  rw [ex_clusterF]
  by_cases h : ω () = true <;> simp [h]

/-- The event `{|K_root| ≥ 2}` is exactly "the edge is open". -/
theorem ex_evProb_two (β : ℝ) :
    evProb exJ β {ω : Unit → Bool | 2 ≤ (clusterF exLft exRgt ω false).card}
      = openProb exJ β () := by
  have hset : {ω : Unit → Bool | 2 ≤ (clusterF exLft exRgt ω false).card}
      = {ω : Unit → Bool | ω () = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ex_clusterF_card]
    by_cases h : ω () = true <;> simp [h]
  rw [hset]
  have hcyl : {ω : Unit → Bool | ω () = true}
      = {ω : Unit → Bool | ∀ e ∈ (Finset.univ : Finset Unit), ω e = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.mem_univ]
    constructor
    · intro h e
      simpa using h
    · intro h
      simpa using h ()
  rw [hcyl, evProb_cylinder]
  simp [bem]

theorem ex_openProb_pos {β : ℝ} (hβ : 0 < β) : 0 < openProb exJ β () := by
  rw [openProb, exJ]
  have hexp : Real.exp (-(β * 1)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hpos : 0 < Real.exp (-(β * 1)) := Real.exp_pos _
  linarith

theorem ex_openProb_lt_one {β : ℝ} (_hβ : 0 < β) : openProb exJ β () < 1 := by
  rw [openProb, exJ]
  have hpos : 0 < Real.exp (-(β * 1)) := Real.exp_pos _
  linarith

/-- The generalised Pinsker inequality at the witness event. -/
theorem example_hDM {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    (evProb exJ β₂ {ω : Unit → Bool | 2 ≤ (clusterF exLft exRgt ω false).card}
        - evProb exJ β₁ {ω : Unit → Bool | 2 ≤ (clusterF exLft exRgt ω false).card}) ^ 2
      ≤ 2 * bkl (openProb exJ β₂ ()) (openProb exJ β₁ ())
        * max (evProb exJ β₂ {ω : Unit → Bool | 2 ≤ (clusterF exLft exRgt ω false).card})
            (evProb exJ β₁ {ω : Unit → Bool | 2 ≤ (clusterF exLft exRgt ω false).card}) := by
  rw [ex_evProb_two β₂, ex_evProb_two β₁]
  have h := binary_kl_sq_le' (a := openProb exJ β₂ ()) (b := openProb exJ β₁ ())
    (ex_openProb_pos hβ₂).le (ex_openProb_lt_one hβ₂).le (ex_openProb_pos hβ₁)
    (ex_openProb_lt_one hβ₁)
  calc (openProb exJ β₂ () - openProb exJ β₁ ()) ^ 2
      ≤ 2 * max (openProb exJ β₂ ()) (openProb exJ β₁ ())
          * bkl (openProb exJ β₂ ()) (openProb exJ β₁ ()) := h
    _ = 2 * bkl (openProb exJ β₂ ()) (openProb exJ β₁ ())
          * max (openProb exJ β₂ ()) (openProb exJ β₁ ()) := by ring

/-- The source's entropy budget (3.7) at the witness event, from Lemma 3.3. -/
theorem example_hKL {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) :
    bkl (openProb exJ β₂ ()) (openProb exJ β₁ ())
      ≤ (β₂ - β₁) ^ 2 / (2 * β₁)
        * ∑ e : Unit, exJ e * Rev exLft exRgt exJ β₁ 2 false 1 e := by
  have h := bkl_openProb_le (J := exJ) (β₁ := β₁) (β₂ := β₂) (e := ()) (by simp [exJ]) hβ₁ hβ
  have hsum : (∑ e : Unit, exJ e * Rev exLft exRgt exJ β₁ 2 false 1 e) = 1 := by
    simp [exJ, ex_rev_one β₁]
  rw [hsum, mul_one]
  simpa [exJ] using h

/-- **Non-vacuity: the finite-box comparison at `n = 2` holds unconditionally on the two-vertex,
one-edge box** for every `0 < β₁ ≤ β₂`, with both probabilistic hypotheses discharged. -/
theorem example_finiteBox {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) :
    evProb exJ β₂ {ω : Unit → Bool | 2 ≤ (clusterF exLft exRgt ω false).card}
      ≤ (2 / (2 : ℝ) + 4 * 1 / β₁ * (β₂ - β₁) ^ 2)
        * ∑ ω : Unit → Bool,
            confWeight exJ β₁ ω * ((clusterF exLft exRgt ω false).card : ℝ) := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  exact finiteBox_comparison (dflt := ()) (lft := exLft) (rgt := exRgt) (n := 2) (root := false)
    (J := exJ) (A := 1) (β₁ := β₁) (β₂ := β₂)
    (D := bkl (openProb exJ β₂ ()) (openProb exJ β₁ ()))
    (by intro e; simp [exJ]) hβ₁ hβ (fun v => ex_weightAt v) zero_le_one (by norm_num)
    (example_hDM hβ₁ hβ₂) (example_hKL hβ₁ hβ)

end Witness

end Reveal
end LRP

namespace PercLib.CriticalLRP
namespace Orchestration
namespace SourceModelData

variable (M : SourceModelData)

/-- **The source's two-intensity comparison in `ℝ≥0∞`**: the faithful form of the final
statement, in which an infinite susceptibility gives an infinite right-hand side (the
production real-valued `TwoIntensityTailComparison` instead sends it to `0`; see m4's
`not_twoIntensityTailComparison_of_lawSusceptibility_eq_top`). -/
def TwoIntensityTailComparisonENN (A : ℝ) : Prop :=
  ∀ (β₁ β₂ : ℝ≥0) (n : ℕ), 0 < β₁ → β₁ ≤ β₂ → 1 ≤ n →
    M.law β₂ {ω : Config M.V | (n : ℝ≥0∞) ≤ clusterVol ω (0 : M.V)} ≤
      ENNReal.ofReal (2 / (n : ℝ) + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
        * M.lawSusceptibility β₁

/-- **Canonical interface from finite-window comparisons.**  Suppose that at every finite
vertex window `F m` of a monotone exhaustion the two-intensity comparison holds with the
*window* susceptibility `∫ clusterVolIn` (this is the shape of the finite-box comparison
`LRP.Reveal.finiteBox_comparison`).  Then the canonical `ℝ≥0∞` comparison holds: the tail is
the supremum of the window tails (`lawTailAt_eq_iSup_lawWindowTail`, continuity from below) and
the susceptibility is the supremum of the window susceptibilities
(`lawSusceptibility_eq_iSup_lintegral_clusterVolIn`, monotone convergence).  Nothing about the
conclusion is assumed: the hypothesis carries the finite-window integrals, not `χ`. -/
theorem lawTailAt_le_of_window {A : ℝ} (_hA : 0 ≤ A) {β₁ β₂ : ℝ≥0}
    (_hβ₁ : 0 < β₁) (_hβ : β₁ ≤ β₂) {n : ℕ} (_hn : 1 ≤ n)
    (F : ℕ → Finset M.V) (hmono : Monotone F) (hF : ∀ s : Finset M.V, ∃ m, s ⊆ F m)
    (hwin : ∀ m : ℕ,
      (M.law β₂) {ω : Config M.V | (n : ℝ≥0∞) ≤
          clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V)}
        ≤ ENNReal.ofReal (2 / (n : ℝ) + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
            * ∫⁻ ω, clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V) ∂(M.law β₁)) :
    (M.law β₂) {ω : Config M.V | (n : ℝ≥0∞) ≤ clusterVol ω (0 : M.V)}
      ≤ ENNReal.ofReal (2 / (n : ℝ) + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
        * M.lawSusceptibility β₁ := by
  rw [← M.lawTailAt_def β₂ n, M.lawTailAt_eq_iSup_lawWindowTail β₂ n F hmono hF]
  calc (⨆ m, (M.law β₂) {ω : Config M.V |
        (n : ℝ≥0∞) ≤ clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V)})
      ≤ ⨆ m, ENNReal.ofReal (2 / (n : ℝ) + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
          * ∫⁻ ω, clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V) ∂(M.law β₁) :=
        iSup_le fun m => (hwin m).trans (le_iSup
          (fun m => ENNReal.ofReal (2 / (n : ℝ) + 4 * A / (β₁ : ℝ) *
            ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
            * ∫⁻ ω, clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V) ∂(M.law β₁)) m)
    _ = ENNReal.ofReal (2 / (n : ℝ) + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
          * ⨆ m, ∫⁻ ω, clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V) ∂(M.law β₁) :=
        (ENNReal.mul_iSup _ _).symm
    _ = ENNReal.ofReal (2 / (n : ℝ) + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
          * M.lawSusceptibility β₁ := by
        rw [M.lawSusceptibility_eq_iSup_lintegral_clusterVolIn β₁ F hmono hF]

/-- The predicate form of the interface. -/
theorem twoIntensityTailComparisonENN_of_window {A : ℝ} (hA : 0 ≤ A)
    (F : ℕ → Finset M.V) (hmono : Monotone F) (hF : ∀ s : Finset M.V, ∃ m, s ⊆ F m)
    (hwin : ∀ (β₁ β₂ : ℝ≥0) (m n : ℕ), 0 < β₁ → β₁ ≤ β₂ → 1 ≤ n →
      (M.law β₂) {ω : Config M.V | (n : ℝ≥0∞) ≤
          clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V)}
        ≤ ENNReal.ofReal (2 / (n : ℝ) + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
            * ∫⁻ ω, clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V) ∂(M.law β₁)) :
    M.TwoIntensityTailComparisonENN A :=
  fun β₁ β₂ n hβ₁ hβ hn =>
    M.lawTailAt_le_of_window hA hβ₁ hβ hn F hmono hF fun m => hwin β₁ β₂ m n hβ₁ hβ hn

end SourceModelData
end Orchestration
end PercLib.CriticalLRP

namespace PercLib.CriticalLRP
namespace Orchestration
namespace SourceModelData

variable (M : SourceModelData)

/-- **The real-valued (`.toReal`) form of the canonical comparison with the finiteness
hypothesis made explicit.**  This is the source's `thm:DM_Chi` read in `ℝ` at finite
susceptibility; the production predicate `TwoIntensityTailComparison` instead sends an infinite
susceptibility to `0` and is false there (m4's
`not_twoIntensityTailComparison_of_lawSusceptibility_eq_top`). -/
def TwoIntensityTailComparisonFinite (A : ℝ) : Prop :=
  ∀ (β₁ β₂ : ℝ≥0) (n : ℕ), 0 < β₁ → β₁ ≤ β₂ → 1 ≤ n →
    M.lawSusceptibility β₁ ≠ ⊤ →
      M.lawTail β₂ n ≤
        (2 / (n : ℝ) + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2) *
          (M.lawSusceptibility β₁).toReal

/-- **The real-valued interface from finite-window comparisons.**  Combining
`twoIntensityTailComparisonENN_of_window` with the `toReal` conversion at finite
susceptibility gives the real-valued comparison `TwoIntensityTailComparisonFinite A`, which is
the form in which the source's Case-3 argument consumes it. -/
theorem twoIntensityTailComparisonFinite_of_window {A : ℝ} (hA : 0 ≤ A)
    (F : ℕ → Finset M.V) (hmono : Monotone F) (hF : ∀ s : Finset M.V, ∃ m, s ⊆ F m)
    (hwin : ∀ (β₁ β₂ : ℝ≥0) (m n : ℕ), 0 < β₁ → β₁ ≤ β₂ → 1 ≤ n →
      (M.law β₂) {ω : Config M.V | (n : ℝ≥0∞) ≤
          clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V)}
        ≤ ENNReal.ofReal (2 / (n : ℝ) + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
            * ∫⁻ ω, clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V) ∂(M.law β₁)) :
    M.TwoIntensityTailComparisonFinite A := by
  intro β₁ β₂ n hβ₁ hβ hβn hχ
  have hENN := M.twoIntensityTailComparisonENN_of_window hA F hmono hF hwin
    β₁ β₂ n hβ₁ hβ hβn
  have hc : (0 : ℝ) ≤ 2 / (n : ℝ) + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 := by
    have h1 : (0 : ℝ) ≤ 4 * A / (β₁ : ℝ) :=
      div_nonneg (by positivity) (by exact_mod_cast hβ₁.le)
    have h2 : (0 : ℝ) ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 := sq_nonneg _
    have h3 : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
    nlinarith [mul_nonneg h1 h2]
  have hrhs : ENNReal.ofReal (2 / (n : ℝ) + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
      * M.lawSusceptibility β₁ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hχ
  have h2 : M.lawTail β₂ n
      ≤ (ENNReal.ofReal (2 / (n : ℝ) + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
          * M.lawSusceptibility β₁).toReal := by
    rw [lawTail]
    exact ENNReal.toReal_mono hrhs hENN
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h2
  exact h2

end SourceModelData
end Orchestration
end PercLib.CriticalLRP


namespace LRP.Reveal

set_option linter.hashCommand false in
#print axioms Rev_nonneg

set_option linter.hashCommand false in
#print axioms finiteBox_comparison

set_option linter.hashCommand false in
#print axioms ex_clusterF

set_option linter.hashCommand false in
#print axioms ex_evProb_two

set_option linter.hashCommand false in
#print axioms example_hDM

set_option linter.hashCommand false in
#print axioms example_hKL

set_option linter.hashCommand false in
#print axioms example_finiteBox

end LRP.Reveal

namespace PercLib.CriticalLRP.Orchestration

set_option linter.hashCommand false in
#print axioms SourceModelData.lawTailAt_le_of_window

set_option linter.hashCommand false in
#print axioms SourceModelData.twoIntensityTailComparisonENN_of_window

set_option linter.hashCommand false in
#print axioms SourceModelData.twoIntensityTailComparisonFinite_of_window

end PercLib.CriticalLRP.Orchestration
