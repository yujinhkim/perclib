/-
Accepted and independently rebuilt from Ultramath `smx54j170`, member `m1`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
reviewed scratch source `.ultramath/smx54j170/m1/PercLib/CriticalLRP/
Correlation/Gladkov/InfiniteAssembly.lean`.
-/

module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.Continuation.FullAssembly
public import PercLib.CriticalLRP.Correlation.Gladkov.WindowLimit
public import PercLib.Percolation.Bond.Diagonal.Probability
public import PercLib.Percolation.Bond.Intensity.Defs
public import Mathlib.Data.Set.FiniteExhaustion

/-!
# Native infinite-volume assembly of the Gladkov three-point inequality

The finite `FiniteDFS` theorem is first extended from a host-supported law on a
simple graph to an arbitrary native bond profile on a finite vertex type.
Diagonal coordinates are erased: their parameters are irrelevant to every
connection event, and the erased profile is supported on the complete simple
graph.  Equal targets are elementary, so the finite theorem's `b ≠ c` hypothesis
causes no restriction in the assembled result.

For a countable vertex type, the canonical `Set.FiniteExhaustion` then supplies
actual finite vertex windows.  Their restricted profiles are the measurable
pullbacks used by `WindowLimit`; there is no replacement infinite-volume law or
abstract-window premise.  The final corollary specializes to the source's
`1 - exp (-β J)` intensity profile, with arbitrary nonnegative `J` and `β`.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov

open MeasureTheory Set Filter PercLib.Probability
open PercLib.Percolation.Bond
open scoped ENNReal NNReal

noncomputable section

/-- A joint two-arm connection event has the same probability for profiles that
agree off the diagonal.  The measures themselves need not agree on loop
coordinates. -/
theorem law_threePoint_eq_of_offDiagonal {V : Type*} [Countable V]
    (p q : Sym2 V → unitInterval)
    (hpq : ∀ e, ¬ e.IsDiag → p e = q e) (x y z : V) :
    law p (conn x y ∩ conn x z) = law q (conn x y ∩ conn x z) := by
  apply law_event_eq_of_offDiagonal p q hpq
    ((measurableSet_conn x y).inter (measurableSet_conn x z))
  intro ω ω' h
  have hg : openGraph ω = openGraph ω' := by
    rw [← openGraph_sdiff_diagSet ω, h, openGraph_sdiff_diagSet]
  simp only [Set.mem_inter_iff, mem_conn_iff, hg]

/-- If the two targets coincide, the three-point square inequality is just the
comparison between one and eight copies of the squared two-point probability. -/
theorem three_point_sq_le_of_eq_targets {V : Type*} [Countable V]
    (p : Sym2 V → unitInterval) (x y : V) :
    law p (conn x y ∩ conn x y) ^ 2 ≤
      8 * law p (conn x y) * law p (conn y y) * law p (conn y x) := by
  rw [Set.inter_self, conn_self, measure_univ, conn_symm y x]
  calc
    law p (conn x y) ^ 2 = 1 * law p (conn x y) ^ 2 := by simp
    _ ≤ 8 * law p (conn x y) ^ 2 := by gcongr; norm_num
    _ = 8 * law p (conn x y) * 1 * law p (conn x y) := by ring

/-- Every native bond law on a finite vertex type has the constant-eight
three-point bound.  No support, finiteness of connection probabilities, or
distinctness assumption remains. -/
theorem gladkovInput_finite_native {V : Type*} [Finite V]
    (p : Sym2 V → unitInterval) (x : V) : GladkovInput p x := by
  classical
  let _ := Fintype.ofFinite V
  constructor
  intro y z
  by_cases hyz : y = z
  · subst z
    exact three_point_sq_le_of_eq_targets p x y
  · let p₀ : Sym2 V → unitInterval := fun e => if e.IsDiag then 0 else p e
    have hoff : ∀ e, ¬ e.IsDiag → p e = p₀ e := by
      intro e he
      simp [p₀, he]
    have hsupported : ∀ e, e ∉ (⊤ : SimpleGraph V).edgeSet → p₀ e = 0 := by
      intro e he
      rw [SimpleGraph.edgeSet_top] at he
      have hd : e.IsDiag := by
        simpa only [Set.mem_compl_iff, Sym2.mem_diagSet, not_not] using he
      simp [p₀, hd]
    have h := FiniteDFS.three_point_sq_le_finite_dfs
      (⊤ : SimpleGraph V) x y z p₀ hsupported hyz
    have hxy : law p (conn x y) = law p₀ (conn x y) :=
      tau_eq_of_offDiagonal p p₀ hoff x y
    have hyzconn : law p (conn y z) = law p₀ (conn y z) :=
      tau_eq_of_offDiagonal p p₀ hoff y z
    have hzx : law p (conn z x) = law p₀ (conn z x) :=
      tau_eq_of_offDiagonal p p₀ hoff z x
    rw [law_threePoint_eq_of_offDiagonal p p₀ hoff x y z, hxy, hyzconn, hzx]
    exact h

/-- The full native `GladkovInput`, proved by finite DFS on every window of the
canonical finite exhaustion of a countable vertex type. -/
theorem gladkovInput_native {V : Type*} [Countable V]
    (p : Sym2 V → unitInterval) (x : V) : GladkovInput p x := by
  let K : Set.FiniteExhaustion (Set.univ : Set V) := Set.countable_univ.finiteExhaustion
  apply gladkovInput_of_finite_exhaustion p x (S := K)
    (fun _ _ h => K.mono h) (fun n => K.finite n)
  · intro v
    have hv : v ∈ ⋃ n, K n := by
      rw [K.iUnion_eq]
      exact Set.mem_univ v
    exact Set.mem_iUnion.mp hv
  · intro n hx
    exact gladkovInput_finite_native
      (p ∘ Sym2.map (Subtype.val : K n → V)) ⟨x, hx⟩

/-- Native measurable form of Hutchcroft I.2.7 with the exact constant eight,
for every countable vertex type, arbitrary supported or unsupported bond
profile, and all three vertices. -/
theorem three_point_sq_le_native {V : Type*} [Countable V]
    (p : Sym2 V → unitInterval) (x y z : V) :
    law p (conn x y ∩ conn x z) ^ 2 ≤
      8 * law p (conn x y) * law p (conn y z) * law p (conn z x) :=
  (gladkovInput_native p x).three_point_sq_le y z

/-- Source-intensity form: for an arbitrary nonnegative weighted-kernel profile
`J` and every `β : ℝ≥0`, the bonds open independently with probability
`1 - exp (-β J)` and satisfy I.2.7.  Support restrictions on `J` are irrelevant
because the theorem is proved for every native profile. -/
theorem three_point_sq_le_intensityProfile {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0) (β : ℝ≥0) (x y z : V) :
    law (intensityProfile J β) (conn x y ∩ conn x z) ^ 2 ≤
      8 * law (intensityProfile J β) (conn x y) *
        law (intensityProfile J β) (conn y z) *
        law (intensityProfile J β) (conn z x) :=
  three_point_sq_le_native (intensityProfile J β) x y z

end
end PercLib.CriticalLRP.Correlation.Gladkov

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.Correlation.Gladkov.law_threePoint_eq_of_offDiagonal
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.three_point_sq_le_of_eq_targets
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.gladkovInput_finite_native
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.gladkovInput_native
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.three_point_sq_le_native
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.three_point_sq_le_intensityProfile
