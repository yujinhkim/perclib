/-
New work in Ultramath `smx5its8m`, member `m4`, direction `d3`.
Read-only production base `4a97f6679c333f484d245d983c36fbbb032dd829`.
Source interface: arXiv:2508.18807v1, Lemma I.5.10, with its proof interface in
arXiv:2508.18808v1, Theorem II.3.1, displays (II.3.4)--(II.3.5).
Original formalization; no third-party source code is copied.
-/
module

public import
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.Assembly.Basic
public import
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.Continuation.Symmetry.Basic

/-!
# Native higher-DFS good-event assembly

This module connects the accepted copy-exchange and terminal-sum interfaces. The good event
is estimated by a single-oriented union of adaptive vdBK events. The actual higher-copy
exchange then supplies exactly one outer factor `2`; no second orientation factor is inserted
inside the good event. The native preliminary and continuation trees discharge all decision
tree adapter hypotheses.

The exact missing-route partition, the exchanged-image cover, and the geometric good-event
realizations remain explicit hypotheses. Thus these are compositional transfer theorems, not
a proof of Lemma I.5.10 or of the unresolved geometric orientation.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set
open PercLib.GladkovAmalgam.FiniteTree.GladkovCS
open scoped ENNReal BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- A single-oriented good-event realization is bounded by the full terminal split sum. The
complementary set is reinserted with `missing` exactly as in Assembly's `higherSplitSum`. -/
theorem prodBernoulli_good_le_higherSplitSum_of_realization
    (G : SimpleGraph V) [Finite (Sym2 V)]
    (T : PercLib.GladkovAmalgam.FiniteTree (Sym2 V))
    (A : Finset V) (root missing : V) (q : Sym2 V → unitInterval)
    (Gd : Set (Set (Sym2 V × Bool)))
    (hT : PercLib.GladkovAmalgam.FiniteTree.WellFormed T)
    (hmissing : missing ∈ A.erase root)
    (hgood : ∀ ν ∈ Gd, ∃ S ∈ ((A.erase root).erase missing).powerset.erase ∅,
      SharedTreeSplitRealization G T ν (↑S : Set V)
        (↑((A \ S).erase missing) : Set V) missing) :
    prodBernoulli (PercLib.GladkovAmalgam.twoProfile q) Gd ≤
      higherSplitSum q A root missing := by
  let μ := prodBernoulli (PercLib.GladkovAmalgam.twoProfile q)
  let U := ((A.erase root).erase missing).powerset.erase ∅
  let C : Finset V → Set (Config V) := fun S => jointConn (↑(insert missing S) : Set V)
  let E : Finset V → Set (Config V) := fun S => jointConn (↑(A \ S) : Set V)
  have hsub : Gd ⊆ ⋃ S ∈ U, PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T (C S) (E S) := by
    intro ν hν
    obtain ⟨S, hSU, hr⟩ := hgood ν hν
    have hcomp : insert missing (↑((A \ S).erase missing) : Set V) =
        (↑(A \ S) : Set V) := by
      exact_mod_cast insert_missing_erase_sdiff A S root missing hmissing
        (by simpa [U] using hSU)
    have hv := mem_vdbk_of_sharedTreeSplitRealization hr
    simp only [Set.mem_iUnion]
    exact ⟨S, hSU, by simpa only [C, E, Finset.coe_insert, hcomp] using hv⟩
  calc
    μ Gd ≤ μ (⋃ S ∈ U,
        PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T (C S) (E S)) := measure_mono hsub
    _ ≤ ∑ S ∈ U, μ (PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T (C S) (E S)) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ U, law q (C S) * law q (E S) := by
      apply Finset.sum_le_sum
      intro S hSU
      have hcomp : insert missing (↑((A \ S).erase missing) : Set V) =
          (↑(A \ S) : Set V) := by
        exact_mod_cast insert_missing_erase_sdiff A S root missing hmissing
          (by simpa [U] using hSU)
      have h := jointConn_vdbk_le T hT q (↑S : Set V)
        (↑((A \ S).erase missing) : Set V) missing
      simpa only [C, E, μ, law, Finset.coe_insert, hcomp] using h
    _ = higherSplitSum q A root missing := by
      rw [higherSplitSum]

/-- The actual native higher-DFS continuation turns a good-event mass estimate and an
exchanged-image cover into the per-route square bound, with the source's intermediate `2`. -/
theorem routeJoint_sq_le_two_mul_route_mul_higherSplitSum_of_native_good
    (G : SimpleGraph V) (A : Finset V) (root missing : V)
    (q : Sym2 V → unitInterval) (Gd : Set (Set (Sym2 V × Bool)))
    (hgood : prodBernoulli (PercLib.GladkovAmalgam.twoProfile q) Gd ≤
      higherSplitSum q A root missing)
    (hcover : PercLib.GladkovAmalgam.FiniteTree.joint
        (nativeHigherDfsContinuation G root A missing)
        (higherRouteAt G root A missing ∩ jointConn (↑A : Set V))
        (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)) ⊆
      Gd ∪ higherCopyExchange G root A missing '' Gd) :
    law q (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)) ^ 2 ≤
      2 * law q (higherRouteAt G root A missing) * higherSplitSum q A root missing := by
  refine routeJoint_sq_le_two_mul_route_mul_higherSplitSum_of_joint_le
    (higherDfsTree G root A missing) (nativeHigherDfsContinuation G root A missing)
    (higherRouteAt G root A missing) A root missing q
    (higherDfsTree_continues_nativeHigherDfsContinuation G root A missing)
    (higherDfsTree_allS G root A missing) (higherDfsTree_wellFormed G root A missing)
    (nativeHigherDfsContinuation_wellFormed G root A missing)
    (higherDfsTree_gladkovCS_decides_higherRouteAt G root A missing)
    (evalRevealed_nativeHigherDfsContinuation G root A missing) ?_
  calc
    prodBernoulli (PercLib.GladkovAmalgam.twoProfile q)
        (PercLib.GladkovAmalgam.FiniteTree.joint
          (nativeHigherDfsContinuation G root A missing)
          (higherRouteAt G root A missing ∩ jointConn (↑A : Set V))
          (higherRouteAt G root A missing ∩ jointConn (↑A : Set V))) ≤
        2 * prodBernoulli (PercLib.GladkovAmalgam.twoProfile q) Gd :=
      prodBernoulli_higherJoint_le_two_mul_good G root A missing q _ Gd hcover
    _ ≤ 2 * higherSplitSum q A root missing := by gcongr

/-- Native route assembly directly from single-oriented good-event realizations. The only
factor `2` is supplied by the actual higher-copy exchange, not by a second vdBK union. -/
theorem routeJoint_sq_le_two_mul_route_mul_higherSplitSum_of_native_good_realization
    (G : SimpleGraph V) (A : Finset V) (root missing : V)
    (q : Sym2 V → unitInterval) (Gd : Set (Set (Sym2 V × Bool)))
    (hmissing : missing ∈ A.erase root)
    (hgood : ∀ ν ∈ Gd, ∃ S ∈ ((A.erase root).erase missing).powerset.erase ∅,
      SharedTreeSplitRealization G (nativeHigherDfsContinuation G root A missing) ν
        (↑S : Set V) (↑((A \ S).erase missing) : Set V) missing)
    (hcover : PercLib.GladkovAmalgam.FiniteTree.joint
        (nativeHigherDfsContinuation G root A missing)
        (higherRouteAt G root A missing ∩ jointConn (↑A : Set V))
        (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)) ⊆
      Gd ∪ higherCopyExchange G root A missing '' Gd) :
    law q (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)) ^ 2 ≤
      2 * law q (higherRouteAt G root A missing) * higherSplitSum q A root missing := by
  apply routeJoint_sq_le_two_mul_route_mul_higherSplitSum_of_native_good
    G A root missing q Gd _ hcover
  exact prodBernoulli_good_le_higherSplitSum_of_realization G
    (nativeHigherDfsContinuation G root A missing) A root missing q Gd
    (nativeHigherDfsContinuation_wellFormed G root A missing) hmissing hgood

/-- Full finite-host higher-Gladkov square/max assembly from native good events. Every nonempty
terminal split is retained, including the third four-point shape. The route partition and the
geometric exchanged-image cover and realizations are the remaining inputs. -/
theorem higherGladkov_sq_le_two_mul_card_sq_mul_pow_mul_majorant_of_native_good_realization
    (G : SimpleGraph V) (q : Sym2 V → unitInterval) (A : Finset V) (root : V)
    (hroot : root ∈ A)
    (hsplit : law q (jointConn (↑A : Set V)) =
      ∑ missing ∈ A.erase root,
        law q (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)))
    (Gd : V → Set (Set (Sym2 V × Bool)))
    (hgood : ∀ missing (_hmissing : missing ∈ A.erase root)
        (ν : Set (Sym2 V × Bool)), ν ∈ Gd missing →
      ∃ S ∈ ((A.erase root).erase missing).powerset.erase ∅,
        SharedTreeSplitRealization G (nativeHigherDfsContinuation G root A missing) ν
          (↑S : Set V) (↑((A \ S).erase missing) : Set V) missing)
    (hcover : ∀ missing ∈ A.erase root,
      PercLib.GladkovAmalgam.FiniteTree.joint
          (nativeHigherDfsContinuation G root A missing)
          (higherRouteAt G root A missing ∩ jointConn (↑A : Set V))
          (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)) ⊆
        Gd missing ∪ higherCopyExchange G root A missing '' Gd missing) :
    law q (jointConn (↑A : Set V)) ^ 2 ≤
      2 * ((A.card - 1 : ℕ) : ℝ≥0∞) ^ 2 *
        ((2 ^ (A.card - 2) - 1 : ℕ) : ℝ≥0∞) * higherGladkovMajorant q A root := by
  apply higherGladkov_sq_le_two_mul_card_sq_mul_pow_mul_majorant
    G q A root hroot hsplit
  intro missing hmissing
  exact routeJoint_sq_le_two_mul_route_mul_higherSplitSum_of_native_good_realization
    G A root missing q (Gd missing) hmissing (hgood missing hmissing) (hcover missing hmissing)

/-- Four-terminal specialization of native good-event assembly, with coefficient `54`. -/
theorem higherGladkov_four_sq_le_54_majorant_of_native_good_realization
    (G : SimpleGraph V) (q : Sym2 V → unitInterval) (A : Finset V) (root : V)
    (hroot : root ∈ A) (hcard : A.card = 4)
    (hsplit : law q (jointConn (↑A : Set V)) =
      ∑ missing ∈ A.erase root,
        law q (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)))
    (Gd : V → Set (Set (Sym2 V × Bool)))
    (hgood : ∀ missing (_hmissing : missing ∈ A.erase root)
        (ν : Set (Sym2 V × Bool)), ν ∈ Gd missing →
      ∃ S ∈ ((A.erase root).erase missing).powerset.erase ∅,
        SharedTreeSplitRealization G (nativeHigherDfsContinuation G root A missing) ν
          (↑S : Set V) (↑((A \ S).erase missing) : Set V) missing)
    (hcover : ∀ missing ∈ A.erase root,
      PercLib.GladkovAmalgam.FiniteTree.joint
          (nativeHigherDfsContinuation G root A missing)
          (higherRouteAt G root A missing ∩ jointConn (↑A : Set V))
          (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)) ⊆
        Gd missing ∪ higherCopyExchange G root A missing '' Gd missing) :
    law q (jointConn (↑A : Set V)) ^ 2 ≤ 54 * higherGladkovMajorant q A root := by
  have h := higherGladkov_sq_le_two_mul_card_sq_mul_pow_mul_majorant_of_native_good_realization
    G q A root hroot hsplit Gd hgood hcover
  norm_num [hcard] at h ⊢
  exact h

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

set_option linter.hashCommand false

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

#print axioms prodBernoulli_good_le_higherSplitSum_of_realization
#print axioms routeJoint_sq_le_two_mul_route_mul_higherSplitSum_of_native_good
#print axioms routeJoint_sq_le_two_mul_route_mul_higherSplitSum_of_native_good_realization
#print axioms higherGladkov_sq_le_two_mul_card_sq_mul_pow_mul_majorant_of_native_good_realization
#print axioms higherGladkov_four_sq_le_54_majorant_of_native_good_realization

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
