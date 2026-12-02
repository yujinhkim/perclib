/-
New work in Ultramath `smx5gfhw9`, member `m6`, direction `d3`.
Read-only production base `47cd9133991790fc2abc16eb7d473111006d9bca`.
Source: arXiv:2508.18808v1, Theorem II.3.1, displays (II.3.4)--(II.3.5).
Original formalization; no third-party source code is copied.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.Snapshot.Basic
public import
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.Continuation.Basic
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Missing-terminal sums and square assembly for higher Gladkov

This file formalizes the deterministic route-mass comparison and the final
Cauchy--Schwarz, terminal-sum, and maximum steps in the proof of Theorem II.3.1.
The exact missing-route decomposition and the per-route continuation/split
bound remain explicit hypotheses. The majorant retains every nonempty terminal
split, including the splits that do not occur in the two alternatives displayed
in Lemma I.5.10 of arXiv:2508.18807v1.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set
open PercLib.GladkovAmalgam.FiniteTree.GladkovCS
open scoped ENNReal BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The exact second factor in source display (II.3.5), summed over all
nonempty subsets of the two copies of the explored retained terminal set. -/
def higherSplitSum (q : Sym2 V → unitInterval) (A : Finset V) (root missing : V) :
    ℝ≥0∞ :=
  let B := (A.erase root).erase missing
  ∑ S ∈ B.powerset.erase ∅,
    law q (jointConn (↑(insert missing S) : Set V)) *
      law q (jointConn (↑(A \ S) : Set V))

/-- The maximum over all terminal-indexed split products used by the source
proof. The third part in the corresponding three-part partition is explicitly
required to be the singleton `missing`. -/
def higherGladkovMajorant (q : Sym2 V → unitInterval) (A : Finset V) (root : V) :
    ℝ≥0∞ :=
  (A.erase root).sup fun missing =>
    (((A.erase root).erase missing).powerset.erase ∅).sup fun S =>
      law q (jointConn (↑(A.erase missing) : Set V)) *
        (law q (jointConn (↑(insert missing S) : Set V)) *
          law q (jointConn (↑(A \ S) : Set V)))

/-- A higher-DFS route forces joint connection of all its retained terminals. -/
theorem higherRouteAt_subset_jointConn_erase (G : SimpleGraph V) (root missing : V)
    (A : Finset V) :
    higherRouteAt G root A missing ⊆ jointConn (↑(A.erase missing) : Set V) := by
  intro ω hω x hx y hy
  have hS := snapshotValid_higherDfs G root A missing ω
  have hxreach := hS.routeValid.valid.reachable x (hω.2.1 hx)
  have hyreach := hS.routeValid.valid.reachable y (hω.2.1 hy)
  exact hxreach.symm.trans hyreach

/-- The route-mass comparison in the last paragraph of the source proof. -/
theorem measure_higherRouteAt_le_jointConn_erase (G : SimpleGraph V)
    (root missing : V) (A : Finset V) (q : Sym2 V → unitInterval) :
    law q (higherRouteAt G root A missing) ≤
      law q (jointConn (↑(A.erase missing) : Set V)) :=
  measure_mono (higherRouteAt_subset_jointConn_erase G root missing A)

/-- Finite Cauchy--Schwarz for finite-valued extended nonnegative reals. -/
theorem sum_sq_le_card_mul_sum_sq_ennreal {ι : Type*} (s : Finset ι)
    (f : ι → ℝ≥0∞) (hf : ∀ i ∈ s, f i ≠ ∞) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, f i ^ 2 := by
  have hNN := _root_.sq_sum_le_card_mul_sum_sq
    (s := s) (f := fun i => (f i).toNNReal)
  have hsum : (∑ i ∈ s, (f i).toNNReal) = (∑ i ∈ s, f i).toNNReal :=
    (ENNReal.toNNReal_sum hf).symm
  have hsumSq : (∑ i ∈ s, (f i).toNNReal ^ 2) =
      (∑ i ∈ s, f i ^ 2).toNNReal := by
    calc
      (∑ i ∈ s, (f i).toNNReal ^ 2) = ∑ i ∈ s, (f i ^ 2).toNNReal := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (ENNReal.toNNReal_pow _ 2).symm
      _ = _ := (ENNReal.toNNReal_sum
        (fun i hi => ENNReal.pow_ne_top (hf i hi))).symm
  rw [hsum, hsumSq] at hNN
  have hleft : (∑ i ∈ s, f i) ≠ ∞ := ENNReal.sum_ne_top.2 hf
  have hright : (s.card : ℝ≥0∞) * ∑ i ∈ s, f i ^ 2 ≠ ∞ := by
    apply ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    exact ENNReal.sum_ne_top.2 fun i hi => ENNReal.pow_ne_top (hf i hi)
  have hcoe := ENNReal.coe_le_coe.2 hNN
  simpa only [ENNReal.coe_pow, ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum,
    ENNReal.coe_natCast, ENNReal.coe_toNNReal hleft,
    ENNReal.coe_toNNReal (ENNReal.sum_ne_top.2
      (fun i hi => ENNReal.pow_ne_top (hf i hi)))] using hcoe

/-- **Source terminal sums after Cauchy--Schwarz.** Only the exact route
partition and the per-route continuation/split estimate are inputs. The route
probabilities are bounded using `measure_higherRouteAt_le_jointConn_erase`. -/
theorem higherGladkov_sq_le_two_mul_card_mul_sum
    (G : SimpleGraph V) (q : Sym2 V → unitInterval) (A : Finset V) (root : V)
    (hsplit : law q (jointConn (↑A : Set V)) =
      ∑ missing ∈ A.erase root,
        law q (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)))
    (hroute : ∀ missing ∈ A.erase root,
      law q (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)) ^ 2 ≤
        2 * law q (higherRouteAt G root A missing) *
          higherSplitSum q A root missing) :
    law q (jointConn (↑A : Set V)) ^ 2 ≤
      2 * (A.erase root).card *
        ∑ missing ∈ A.erase root,
          law q (jointConn (↑(A.erase missing) : Set V)) *
            higherSplitSum q A root missing := by
  let R := A.erase root
  let b : V → ℝ≥0∞ := fun missing =>
    law q (higherRouteAt G root A missing ∩ jointConn (↑A : Set V))
  have hb : ∀ missing ∈ R, b missing ≠ ∞ := fun _ _ => measure_ne_top _ _
  have hcs : (∑ missing ∈ R, b missing) ^ 2 ≤
      (R.card : ℝ≥0∞) * ∑ missing ∈ R, b missing ^ 2 :=
    sum_sq_le_card_mul_sum_sq_ennreal R b hb
  have hsum : ∑ missing ∈ R, b missing ^ 2 ≤
      ∑ missing ∈ R,
        2 * law q (jointConn (↑(A.erase missing) : Set V)) *
          higherSplitSum q A root missing := by
    apply Finset.sum_le_sum
    intro missing hmissing
    calc
      b missing ^ 2 ≤ 2 * law q (higherRouteAt G root A missing) *
          higherSplitSum q A root missing := hroute missing hmissing
      _ ≤ 2 * law q (jointConn (↑(A.erase missing) : Set V)) *
          higherSplitSum q A root missing := by
        gcongr
        exact higherRouteAt_subset_jointConn_erase G root missing A
  rw [hsplit]
  change (∑ missing ∈ R, b missing) ^ 2 ≤ _
  calc
    (∑ missing ∈ R, b missing) ^ 2 ≤
        (R.card : ℝ≥0∞) * ∑ missing ∈ R, b missing ^ 2 := hcs
    _ ≤ (R.card : ℝ≥0∞) * ∑ missing ∈ R,
        2 * law q (jointConn (↑(A.erase missing) : Set V)) *
          higherSplitSum q A root missing := by gcongr
    _ = 2 * R.card * ∑ missing ∈ R,
        law q (jointConn (↑(A.erase missing) : Set V)) *
          higherSplitSum q A root missing := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro missing hmissing
      ring

/-- Removing the empty subset from a powerset removes exactly one element. -/
theorem card_powerset_erase_empty {ι : Type*} [DecidableEq ι] (B : Finset ι) :
    (B.powerset.erase ∅).card = 2 ^ B.card - 1 := by
  rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]

omit [Fintype V] in
/-- Every individual retained-terminal/split product occurs in the defined
maximum, with no shape omitted. -/
theorem weighted_split_le_higherGladkovMajorant
    (q : Sym2 V → unitInterval) (A : Finset V) (root missing : V)
    (hmissing : missing ∈ A.erase root) (S : Finset V)
    (hS : S ∈ ((A.erase root).erase missing).powerset.erase ∅) :
    law q (jointConn (↑(A.erase missing) : Set V)) *
        (law q (jointConn (↑(insert missing S) : Set V)) *
          law q (jointConn (↑(A \ S) : Set V))) ≤
      higherGladkovMajorant q A root := by
  unfold higherGladkovMajorant
  apply Finset.le_sup_of_le hmissing
  exact Finset.le_sup
    (f := fun T : Finset V =>
      law q (jointConn (↑(A.erase missing) : Set V)) *
        (law q (jointConn (↑(insert missing T) : Set V)) *
          law q (jointConn (↑(A \ T) : Set V)))) hS

omit [Fintype V] in
/-- The sum over all splits of one missing terminal is bounded by its exact
number of summands times the common majorant. -/
theorem weighted_higherSplitSum_le
    (q : Sym2 V → unitInterval) (A : Finset V) (root missing : V)
    (hroot : root ∈ A) (hmissing : missing ∈ A.erase root) :
    law q (jointConn (↑(A.erase missing) : Set V)) * higherSplitSum q A root missing ≤
      ((2 ^ (A.card - 2) - 1 : ℕ) : ℝ≥0∞) * higherGladkovMajorant q A root := by
  have hcard : ((A.erase root).erase missing).card = A.card - 2 := by
    rw [Finset.card_erase_of_mem hmissing, Finset.card_erase_of_mem hroot]
    omega
  rw [higherSplitSum, Finset.mul_sum]
  calc
    _ ≤ ∑ S ∈ ((A.erase root).erase missing).powerset.erase ∅,
        higherGladkovMajorant q A root := by
      apply Finset.sum_le_sum
      intro S hS
      exact weighted_split_le_higherGladkovMajorant q A root missing hmissing S hS
    _ = ((((A.erase root).erase missing).powerset.erase ∅).card : ℝ≥0∞) *
        higherGladkovMajorant q A root := by simp
    _ = _ := by rw [card_powerset_erase_empty, hcard]

/-- **Finite-host higher-Gladkov square/max assembly.** This is the sharper
constant `2` appearing in the last display of the source proof. The theorem's
headline statement in the paper uses the looser constant `4`. -/
theorem higherGladkov_sq_le_two_mul_card_sq_mul_pow_mul_majorant
    (G : SimpleGraph V) (q : Sym2 V → unitInterval) (A : Finset V) (root : V)
    (hroot : root ∈ A)
    (hsplit : law q (jointConn (↑A : Set V)) =
      ∑ missing ∈ A.erase root,
        law q (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)))
    (hroute : ∀ missing ∈ A.erase root,
      law q (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)) ^ 2 ≤
        2 * law q (higherRouteAt G root A missing) *
          higherSplitSum q A root missing) :
    law q (jointConn (↑A : Set V)) ^ 2 ≤
      2 * ((A.card - 1 : ℕ) : ℝ≥0∞) ^ 2 *
        ((2 ^ (A.card - 2) - 1 : ℕ) : ℝ≥0∞) *
          higherGladkovMajorant q A root := by
  calc
    law q (jointConn (↑A : Set V)) ^ 2 ≤
        2 * (A.erase root).card *
          ∑ missing ∈ A.erase root,
            law q (jointConn (↑(A.erase missing) : Set V)) *
              higherSplitSum q A root missing :=
      higherGladkov_sq_le_two_mul_card_mul_sum G q A root hsplit hroute
    _ ≤ 2 * (A.erase root).card * ∑ _missing ∈ A.erase root,
        ((2 ^ (A.card - 2) - 1 : ℕ) : ℝ≥0∞) * higherGladkovMajorant q A root := by
      have hsum : (∑ missing ∈ A.erase root,
          law q (jointConn (↑(A.erase missing) : Set V)) *
            higherSplitSum q A root missing) ≤
          ∑ _missing ∈ A.erase root,
            ((2 ^ (A.card - 2) - 1 : ℕ) : ℝ≥0∞) *
              higherGladkovMajorant q A root := by
        apply Finset.sum_le_sum
        intro missing hmissing
        exact weighted_higherSplitSum_le q A root missing hroot hmissing
      exact mul_le_mul (le_refl _) hsum bot_le bot_le
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hroot]
      ring

/-- Four-terminal specialization of the finite-host square/max assembly. The
coefficient is `2 * 3^2 * (2^2 - 1) = 54`. -/
theorem higherGladkov_four_sq_le_54_majorant
    (G : SimpleGraph V) (q : Sym2 V → unitInterval) (A : Finset V) (root : V)
    (hroot : root ∈ A) (hcard : A.card = 4)
    (hsplit : law q (jointConn (↑A : Set V)) =
      ∑ missing ∈ A.erase root,
        law q (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)))
    (hroute : ∀ missing ∈ A.erase root,
      law q (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)) ^ 2 ≤
        2 * law q (higherRouteAt G root A missing) *
          higherSplitSum q A root missing) :
    law q (jointConn (↑A : Set V)) ^ 2 ≤ 54 * higherGladkovMajorant q A root := by
  have h := higherGladkov_sq_le_two_mul_card_sq_mul_pow_mul_majorant
    G q A root hroot hsplit hroute
  norm_num [hcard] at h ⊢
  exact h

omit [Fintype V] in
/-- For `A = {x,y,z,w}`, root `x`, and missing terminal `w`, the full split
`S = {y,z}` is retained. Its product is the third shape
`τ({x,y,z,w}.erase w) τ({w,y,z}) τ({x,w})`, in addition to the two shapes
displayed in Lemma I.5.10. -/
theorem fourPoint_full_split_le_majorant
    (q : Sym2 V → unitInterval) (x y z w : V)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyw : y ≠ w) (hzw : z ≠ w) :
    law q (jointConn (↑(({x, y, z, w} : Finset V).erase w) : Set V)) *
        (law q (jointConn (↑(insert w ({y, z} : Finset V)) : Set V)) *
          law q (jointConn (↑(({x, y, z, w} : Finset V) \ {y, z}) : Set V))) ≤
      higherGladkovMajorant q {x, y, z, w} x := by
  refine weighted_split_le_higherGladkovMajorant q {x, y, z, w} x w ?_ {y, z} ?_
  · simp [Ne.symm hxw]
  · simp only [Finset.mem_erase, Finset.mem_powerset]
    constructor
    · simp
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · simp [Ne.symm hxy, hyw]
      · simp [Ne.symm hxz, hzw]

omit [Fintype V] in
/-- Reinserting the missing terminal into the complementary retained set
recovers the source's second terminal set `A \ S`. -/
theorem insert_missing_erase_sdiff (A S : Finset V) (root missing : V)
    (hmissing : missing ∈ A.erase root)
    (hS : S ∈ ((A.erase root).erase missing).powerset.erase ∅) :
    insert missing ((A \ S).erase missing) = A \ S := by
  have hSsub : S ⊆ (A.erase root).erase missing :=
    Finset.mem_powerset.1 (Finset.mem_of_mem_erase hS)
  have hmS : missing ∉ S := by
    intro hm
    have hm' : missing ∈ (A.erase root).erase missing := hSsub hm
    simp at hm'
  apply Finset.insert_erase
  exact Finset.mem_sdiff.2 ⟨Finset.mem_of_mem_erase hmissing, hmS⟩

omit [Fintype V] in
/-- **Continuation/HK and adaptive vdBK for all splits of one missing
terminal.** The realization hypothesis selects one actual nonempty terminal
split on the joint two-copy event; it is not a per-route probability estimate.
The two orientations give the source's factor `2`, and the finite union bound
retains every summand in `higherSplitSum`. -/
theorem routeJoint_sq_le_two_mul_route_mul_higherSplitSum_of_realization
    (G : SimpleGraph V) [Finite (Sym2 V)]
    (T₁ T₂ : PercLib.GladkovAmalgam.FiniteTree (Sym2 V))
    (route : Set (Config V)) (A : Finset V) (root missing : V)
    (q : Sym2 V → unitInterval)
    (hcont : PercLib.GladkovAmalgam.FiniteTree.GladkovCS.Continues T₁ T₂)
    (hS : PercLib.GladkovAmalgam.FiniteTree.GladkovCS.AllS T₁)
    (hT₁ : PercLib.GladkovAmalgam.FiniteTree.WellFormed T₁)
    (hT₂ : PercLib.GladkovAmalgam.FiniteTree.WellFormed T₂)
    (hdec : PercLib.GladkovAmalgam.FiniteTree.GladkovCS.Decides T₁ route)
    (hreveal : ∀ ν, PercLib.GladkovAmalgam.FiniteTree.evalRevealed T₂ ν = Set.univ)
    (hmissing : missing ∈ A.erase root)
    (hreal : ∀ ν ∈ PercLib.GladkovAmalgam.FiniteTree.joint T₂
        (route ∩ jointConn (↑A : Set V)) (route ∩ jointConn (↑A : Set V)),
      ∃ S ∈ ((A.erase root).erase missing).powerset.erase ∅,
        SharedTreeSplitRealization G T₂ ν (↑S : Set V)
          (↑((A \ S).erase missing) : Set V) missing ∨
        SharedTreeSplitRealization G T₂ ν (↑((A \ S).erase missing) : Set V)
          (↑S : Set V) missing) :
    law q (route ∩ jointConn (↑A : Set V)) ^ 2 ≤
      2 * law q route * higherSplitSum q A root missing := by
  let B : Set (Config V) := route ∩ jointConn (↑A : Set V)
  let μ := prodBernoulli (PercLib.GladkovAmalgam.twoProfile q)
  let U := ((A.erase root).erase missing).powerset.erase ∅
  let C : Finset V → Set (Config V) := fun S => jointConn (↑(insert missing S) : Set V)
  let E : Finset V → Set (Config V) := fun S => jointConn (↑(A \ S) : Set V)
  have hlower : law q B ^ 2 ≤ law q route * μ
      (PercLib.GladkovAmalgam.FiniteTree.joint T₂ B B) := by
    exact PercLib.GladkovAmalgam.FiniteTree.GladkovCS.continuation_hk_sq_of_isUpperSet
      q T₁ T₂ hcont hS hT₁ hT₂ hdec
      (gladkovCS_decides_of_evalRevealed_eq_univ hreveal B)
      rfl (isUpperSet_jointConn _)
  have hsub : PercLib.GladkovAmalgam.FiniteTree.joint T₂ B B ⊆
      ⋃ S ∈ U, (PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ (C S) (E S) ∪
        PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ (E S) (C S)) := by
    intro ν hν
    have hν' : ν ∈ PercLib.GladkovAmalgam.FiniteTree.joint T₂
        (route ∩ jointConn (↑A : Set V)) (route ∩ jointConn (↑A : Set V)) := hν
    obtain ⟨S, hSU, hr⟩ := hreal ν hν'
    have hcomp : insert missing (↑((A \ S).erase missing) : Set V) =
        (↑(A \ S) : Set V) := by
      exact_mod_cast insert_missing_erase_sdiff A S root missing hmissing
        (by simpa [U] using hSU)
    have hmem (hr : SharedTreeSplitRealization G T₂ ν (↑S : Set V)
        (↑((A \ S).erase missing) : Set V) missing) :
        ν ∈ PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ (C S) (E S) := by
      have hv := mem_vdbk_of_sharedTreeSplitRealization hr
      simpa only [C, E, Finset.coe_insert, hcomp] using hv
    have hmemSwap (hr : SharedTreeSplitRealization G T₂ ν
        (↑((A \ S).erase missing) : Set V) (↑S : Set V) missing) :
        ν ∈ PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ (E S) (C S) := by
      have hv := mem_vdbk_of_sharedTreeSplitRealization hr
      simpa only [C, E, Finset.coe_insert, hcomp] using hv
    simp only [Set.mem_iUnion]
    exact ⟨S, hSU, hr.elim (fun h => Or.inl (hmem h)) (fun h => Or.inr (hmemSwap h))⟩
  have hupper : μ (PercLib.GladkovAmalgam.FiniteTree.joint T₂ B B) ≤
      2 * ∑ S ∈ U, law q (C S) * law q (E S) := by
    calc
      μ (PercLib.GladkovAmalgam.FiniteTree.joint T₂ B B) ≤
          μ (⋃ S ∈ U, (PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ (C S) (E S) ∪
            PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ (E S) (C S))) :=
        measure_mono hsub
      _ ≤ ∑ S ∈ U, μ (PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ (C S) (E S) ∪
          PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ (E S) (C S)) :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ S ∈ U, 2 * (law q (C S) * law q (E S)) := by
        apply Finset.sum_le_sum
        intro S hSU
        have hcomp : insert missing (↑((A \ S).erase missing) : Set V) =
            (↑(A \ S) : Set V) := by
          exact_mod_cast insert_missing_erase_sdiff A S root missing hmissing
            (by simpa [U] using hSU)
        have hCE : μ (PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ (C S) (E S)) ≤
            law q (C S) * law q (E S) := by
          have h := jointConn_vdbk_le T₂ hT₂ q (↑S : Set V)
            (↑((A \ S).erase missing) : Set V) missing
          simpa only [C, E, μ, law, Finset.coe_insert, hcomp] using h
        have hEC : μ (PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ (E S) (C S)) ≤
            law q (C S) * law q (E S) := by
          have h := jointConn_vdbk_le T₂ hT₂ q (↑((A \ S).erase missing) : Set V)
            (↑S : Set V) missing
          have h' : μ (PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ (E S) (C S)) ≤
              law q (E S) * law q (C S) := by
            simpa only [C, E, μ, law, Finset.coe_insert, hcomp] using h
          exact h'.trans_eq (mul_comm _ _)
        calc
          μ (PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ (C S) (E S) ∪
              PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ (E S) (C S)) ≤
              μ (PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ (C S) (E S)) +
                μ (PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ (E S) (C S)) :=
            measure_union_le _ _
          _ ≤ law q (C S) * law q (E S) + law q (C S) * law q (E S) :=
            add_le_add hCE hEC
          _ = 2 * (law q (C S) * law q (E S)) := by ring
      _ = 2 * ∑ S ∈ U, law q (C S) * law q (E S) := by rw [Finset.mul_sum]
  change law q B ^ 2 ≤ 2 * law q route * higherSplitSum q A root missing
  calc
    law q B ^ 2 ≤ law q route * μ
        (PercLib.GladkovAmalgam.FiniteTree.joint T₂ B B) := hlower
    _ ≤ law q route * (2 * ∑ S ∈ U, law q (C S) * law q (E S)) := by gcongr
    _ = 2 * law q route * higherSplitSum q A root missing := by
      rw [higherSplitSum]
      simp only [U, C, E]
      ring

omit [Fintype V] in
/-- **Measure-level orientation interface.** The hypothesis `hupper` is exactly
the missing copy-symmetry/adaptive-vdBK numerator estimate with source factor
`2`. Unlike `hreal` above, it does not strengthen the source's symmetry to a
pointwise two-orientation cover. Continuation/HK supplies the lower bound. -/
theorem routeJoint_sq_le_two_mul_route_mul_higherSplitSum_of_joint_le
    [Finite (Sym2 V)]
    (T₁ T₂ : PercLib.GladkovAmalgam.FiniteTree (Sym2 V))
    (route : Set (Config V)) (A : Finset V) (root missing : V)
    (q : Sym2 V → unitInterval)
    (hcont : PercLib.GladkovAmalgam.FiniteTree.GladkovCS.Continues T₁ T₂)
    (hAllS : PercLib.GladkovAmalgam.FiniteTree.GladkovCS.AllS T₁)
    (hT₁ : PercLib.GladkovAmalgam.FiniteTree.WellFormed T₁)
    (hT₂ : PercLib.GladkovAmalgam.FiniteTree.WellFormed T₂)
    (hdec : PercLib.GladkovAmalgam.FiniteTree.GladkovCS.Decides T₁ route)
    (hreveal : ∀ ν, PercLib.GladkovAmalgam.FiniteTree.evalRevealed T₂ ν = Set.univ)
    (hupper : prodBernoulli (PercLib.GladkovAmalgam.twoProfile q)
        (PercLib.GladkovAmalgam.FiniteTree.joint T₂
          (route ∩ jointConn (↑A : Set V)) (route ∩ jointConn (↑A : Set V))) ≤
      2 * higherSplitSum q A root missing) :
    law q (route ∩ jointConn (↑A : Set V)) ^ 2 ≤
      2 * law q route * higherSplitSum q A root missing := by
  let B : Set (Config V) := route ∩ jointConn (↑A : Set V)
  let μ := prodBernoulli (PercLib.GladkovAmalgam.twoProfile q)
  have hlower : law q B ^ 2 ≤ law q route * μ
      (PercLib.GladkovAmalgam.FiniteTree.joint T₂ B B) := by
    exact PercLib.GladkovAmalgam.FiniteTree.GladkovCS.continuation_hk_sq_of_isUpperSet
      q T₁ T₂ hcont hAllS hT₁ hT₂ hdec
      (gladkovCS_decides_of_evalRevealed_eq_univ hreveal B)
      rfl (isUpperSet_jointConn _)
  change law q B ^ 2 ≤ 2 * law q route * higherSplitSum q A root missing
  calc
    law q B ^ 2 ≤ law q route * μ
        (PercLib.GladkovAmalgam.FiniteTree.joint T₂ B B) := hlower
    _ ≤ law q route * (2 * higherSplitSum q A root missing) := by
      apply mul_le_mul (le_refl _) _ bot_le bot_le
      simpa only [B, μ] using hupper
    _ = _ := by ring

/-- **Full finite-host higher-route assembly from realization data.** The
remaining deterministic route partition `hsplit` and the strong sufficient
realization interface `hreal` are explicit. The weaker measure-level interface
is provided separately by
`routeJoint_sq_le_two_mul_route_mul_higherSplitSum_of_joint_le`. -/
theorem higherGladkov_sq_le_two_mul_card_sq_mul_pow_mul_majorant_of_realization
    (G : SimpleGraph V)
    (T₁ T₂ : V → PercLib.GladkovAmalgam.FiniteTree (Sym2 V))
    (q : Sym2 V → unitInterval) (A : Finset V) (root : V)
    (hroot : root ∈ A)
    (hsplit : law q (jointConn (↑A : Set V)) =
      ∑ missing ∈ A.erase root,
        law q (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)))
    (hcont : ∀ missing ∈ A.erase root,
      PercLib.GladkovAmalgam.FiniteTree.GladkovCS.Continues
        (T₁ missing) (T₂ missing))
    (hAllS : ∀ missing ∈ A.erase root,
      PercLib.GladkovAmalgam.FiniteTree.GladkovCS.AllS (T₁ missing))
    (hT₁ : ∀ missing ∈ A.erase root,
      PercLib.GladkovAmalgam.FiniteTree.WellFormed (T₁ missing))
    (hT₂ : ∀ missing ∈ A.erase root,
      PercLib.GladkovAmalgam.FiniteTree.WellFormed (T₂ missing))
    (hdec : ∀ missing ∈ A.erase root,
      PercLib.GladkovAmalgam.FiniteTree.GladkovCS.Decides (T₁ missing)
        (higherRouteAt G root A missing))
    (hreveal : ∀ missing ∈ A.erase root, ∀ ν,
      PercLib.GladkovAmalgam.FiniteTree.evalRevealed (T₂ missing) ν = Set.univ)
    (hreal : ∀ missing (_hmissing : missing ∈ A.erase root)
        (ν : Set (Sym2 V × Bool)),
      ν ∈ PercLib.GladkovAmalgam.FiniteTree.joint (T₂ missing)
          (higherRouteAt G root A missing ∩ jointConn (↑A : Set V))
          (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)) →
        ∃ S ∈ ((A.erase root).erase missing).powerset.erase ∅,
          SharedTreeSplitRealization G (T₂ missing) ν (↑S : Set V)
            (↑((A \ S).erase missing) : Set V) missing ∨
          SharedTreeSplitRealization G (T₂ missing) ν
            (↑((A \ S).erase missing) : Set V) (↑S : Set V) missing) :
    law q (jointConn (↑A : Set V)) ^ 2 ≤
      2 * ((A.card - 1 : ℕ) : ℝ≥0∞) ^ 2 *
        ((2 ^ (A.card - 2) - 1 : ℕ) : ℝ≥0∞) *
          higherGladkovMajorant q A root := by
  apply higherGladkov_sq_le_two_mul_card_sq_mul_pow_mul_majorant
    G q A root hroot hsplit
  intro missing hmissing
  exact routeJoint_sq_le_two_mul_route_mul_higherSplitSum_of_realization
    G (T₁ missing) (T₂ missing) (higherRouteAt G root A missing) A root missing q
    (hcont missing hmissing) (hAllS missing hmissing) (hT₁ missing hmissing)
    (hT₂ missing hmissing) (hdec missing hmissing) (hreveal missing hmissing)
    hmissing (hreal missing hmissing)

/-- Four-terminal, constant-`54` assembly directly from the concrete split
realization interface. -/
theorem higherGladkov_four_sq_le_54_majorant_of_realization
    (G : SimpleGraph V)
    (T₁ T₂ : V → PercLib.GladkovAmalgam.FiniteTree (Sym2 V))
    (q : Sym2 V → unitInterval) (A : Finset V) (root : V)
    (hroot : root ∈ A) (hcard : A.card = 4)
    (hsplit : law q (jointConn (↑A : Set V)) =
      ∑ missing ∈ A.erase root,
        law q (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)))
    (hcont : ∀ missing ∈ A.erase root,
      PercLib.GladkovAmalgam.FiniteTree.GladkovCS.Continues
        (T₁ missing) (T₂ missing))
    (hAllS : ∀ missing ∈ A.erase root,
      PercLib.GladkovAmalgam.FiniteTree.GladkovCS.AllS (T₁ missing))
    (hT₁ : ∀ missing ∈ A.erase root,
      PercLib.GladkovAmalgam.FiniteTree.WellFormed (T₁ missing))
    (hT₂ : ∀ missing ∈ A.erase root,
      PercLib.GladkovAmalgam.FiniteTree.WellFormed (T₂ missing))
    (hdec : ∀ missing ∈ A.erase root,
      PercLib.GladkovAmalgam.FiniteTree.GladkovCS.Decides (T₁ missing)
        (higherRouteAt G root A missing))
    (hreveal : ∀ missing ∈ A.erase root, ∀ ν,
      PercLib.GladkovAmalgam.FiniteTree.evalRevealed (T₂ missing) ν = Set.univ)
    (hreal : ∀ missing (_hmissing : missing ∈ A.erase root)
        (ν : Set (Sym2 V × Bool)),
      ν ∈ PercLib.GladkovAmalgam.FiniteTree.joint (T₂ missing)
          (higherRouteAt G root A missing ∩ jointConn (↑A : Set V))
          (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)) →
        ∃ S ∈ ((A.erase root).erase missing).powerset.erase ∅,
          SharedTreeSplitRealization G (T₂ missing) ν (↑S : Set V)
            (↑((A \ S).erase missing) : Set V) missing ∨
          SharedTreeSplitRealization G (T₂ missing) ν
            (↑((A \ S).erase missing) : Set V) (↑S : Set V) missing) :
    law q (jointConn (↑A : Set V)) ^ 2 ≤ 54 * higherGladkovMajorant q A root := by
  have h := higherGladkov_sq_le_two_mul_card_sq_mul_pow_mul_majorant_of_realization
    G T₁ T₂ q A root hroot hsplit hcont hAllS hT₁ hT₂ hdec hreveal hreal
  norm_num [hcard] at h ⊢
  exact h

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

set_option linter.hashCommand false

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

#print axioms higherRouteAt_subset_jointConn_erase
#print axioms measure_higherRouteAt_le_jointConn_erase
#print axioms sum_sq_le_card_mul_sum_sq_ennreal
#print axioms higherGladkov_sq_le_two_mul_card_mul_sum
#print axioms card_powerset_erase_empty
#print axioms weighted_split_le_higherGladkovMajorant
#print axioms weighted_higherSplitSum_le
#print axioms higherGladkov_sq_le_two_mul_card_sq_mul_pow_mul_majorant
#print axioms higherGladkov_four_sq_le_54_majorant
#print axioms fourPoint_full_split_le_majorant
#print axioms insert_missing_erase_sdiff
#print axioms routeJoint_sq_le_two_mul_route_mul_higherSplitSum_of_realization
#print axioms routeJoint_sq_le_two_mul_route_mul_higherSplitSum_of_joint_le
#print axioms higherGladkov_sq_le_two_mul_card_sq_mul_pow_mul_majorant_of_realization
#print axioms higherGladkov_four_sq_le_54_majorant_of_realization

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
