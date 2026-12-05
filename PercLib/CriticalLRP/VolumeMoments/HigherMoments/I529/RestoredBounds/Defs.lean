/-
Reviewed completed partial package from smx9ymoo4; named inputs remain explicit.
No FULL-row promotion is claimed by this migration comment.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.Real

/-! # Finite old/restored-cluster envelopes for the I.5.29 predecessor -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Filter Finset
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.I527

attribute [local instance] Classical.propDecidable

/-- The nonnegative envelope of one genuine restored splitting summand.
The old and restored coordinates remain separate products, with their original
signed summands replaced by sums of absolute values.  The attachment and
bridge evaluations at the oriented edge are unchanged inside absolute values. -/
noncomputable def restoredSplitEnvelope {d n : ℕ} {V : Type*} [Sub V]
    (ell : (Fin d → ℝ) → V → ℝ) (A B : Finset V)
    (P : Fin n → SourceMonomial d) (I : Finset (Fin n))
    (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) (x y : V) : ℝ :=
  (familyMultiplicity P I S : ℝ) *
    ((∏ i : I, |multisetEval ell (S i 0) x| *
        |multisetEval ell (S i 2) (y - x)|) *
      (∏ i : I, ∑ z ∈ B, |multisetEval ell (S i 1) (z - y)|)) *
    (∏ i ∈ Iᶜ, ∑ z ∈ A, |orderedEval ell (P i) z|)

/-- Sum of the absolute envelopes over every nonempty coordinate subset and
every source splitting, retaining the exact source multiplicities. -/
noncomputable def restoredIncrementEnvelope {d n : ℕ} {V : Type*} [Sub V]
    (ell : (Fin d → ℝ) → V → ℝ) (A B : Finset V)
    (P : Fin n → SourceMonomial d) (x y : V) : ℝ :=
  ∑ I ∈ Finset.univ.filter fun I : Finset (Fin n) => I.Nonempty,
    ∑ S ∈ familySplittingSet P I, restoredSplitEnvelope ell A B P I S x y

/-- The explicit possible majorant for spatial-window convergence of one
oriented restored increment.  On the finite old/restored-cluster event it is
the full splitting envelope of those two clusters.  It is zero on the same
exclusion events as `restoredIncrementReal`. -/
noncomputable def restoredWindowMajorant {V : Type*} [Countable V]
    [AddCommGroup V] {d n : ℕ} (ell : (Fin d → ℝ) → V → ℝ)
    (P : Fin n → SourceMonomial d) (o : V) (x y : V)
    (ω : Config V) : ℝ :=
  if x ∈ cluster ω o then
    if y ∈ cluster ω o then 0 else
      if hx : (cluster ω o).Finite then
        if hy : (cluster ω y).Finite then
          restoredIncrementEnvelope ell hx.toFinset hy.toFinset P x y
        else 0
      else 0
  else 0

/-- The explicit majorant for both orientations on one unordered closed edge.
The edge-open zero branch and the symmetry under swapping endpoints are part of
the definition, so no orientation is discarded. -/
noncomputable def closedRestoredWindowMajorant {V : Type*} [Countable V]
    [AddCommGroup V] {d n : ℕ} (ell : (Fin d → ℝ) → V → ℝ)
    (P : Fin n → SourceMonomial d) (o : V) (e : Sym2 V)
    (ω : Config V) : ℝ :=
  Sym2.lift ⟨fun x y => if s(x, y) ∈ ω then 0 else
    restoredWindowMajorant ell P o x y ω +
      restoredWindowMajorant ell P o y x ω, by
    intro x y
    simp only [Sym2.eq_swap, add_comm]⟩ e

end PercLib.CriticalLRP.I529
