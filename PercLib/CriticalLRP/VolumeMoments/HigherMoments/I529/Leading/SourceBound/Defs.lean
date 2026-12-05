/-
I.5.29 signed-leading source data. Production base
02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Source: paper-tex.txt, Lemma I.5.29 (third-factor source-ball integral).
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Leading.Assembly

/-! # Finite direction envelopes for the actual third-factor monomials -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

@[expose] public section

open scoped BigOperators

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.I528

/-- A finite upper bound for the Euclidean `dirWeight` of every direction in
`m`. Adding one to every summand makes the bound useful also for the empty
multiset, while `toFinset` avoids any direction-comparison axioms. -/
noncomputable def directionEnvelope {d : ℕ} (m : Multiset (Fin d → ℝ)) : ℝ :=
  ∑ u ∈ m.toFinset, (dirWeight u + 1)

/-- The explicit source-side constant attached to one splitting and one lower
norm-equivalence constant. Its exponent is the actual third-factor degree. -/
noncomputable def splittingSourceBound {d n : ℕ} {I : Finset (Fin n)}
    (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) (c : ℝ) : ℝ :=
  (directionEnvelope (bridgeMultiset S) * (1 + 1 / c)) ^ thirdDegree S

theorem directionEnvelope_nonneg {d : ℕ} (m : Multiset (Fin d → ℝ)) :
    0 ≤ directionEnvelope m := by
  unfold directionEnvelope
  exact Finset.sum_nonneg fun u _ => add_nonneg (dirWeight_nonneg u) zero_le_one

theorem dirWeight_le_directionEnvelope {d : ℕ} {m : Multiset (Fin d → ℝ)}
    {u : Fin d → ℝ} (hu : u ∈ m) : dirWeight u ≤ directionEnvelope m := by
  have hle : dirWeight u + 1 ≤ directionEnvelope m := by
    unfold directionEnvelope
    exact Finset.single_le_sum
      (f := fun v : Fin d → ℝ => dirWeight v + 1)
      (fun v _ => add_nonneg (dirWeight_nonneg v) zero_le_one)
      (Multiset.mem_toFinset.mpr hu)
  linarith

/-- The empty/constant source monomial, used to test normalization at total
degree zero. Its direction family is genuinely empty. -/
def constantSourceMonomial (d : ℕ) : SourceMonomial d where
  degree := 0
  direction := Fin.elim0

/-- The one-element family consisting of the constant source monomial. -/
def constantMonomialFamily (d : ℕ) : Fin 1 → SourceMonomial d :=
  fun _ => constantSourceMonomial d

/-- The unique full-index, empty-three-factor splitting of the constant family. -/
def constantSplittingIndex (d : ℕ) : SplittingIndex d 1 :=
  ⟨(Finset.univ : Finset (Fin 1)), fun _ _ => 0⟩

end PercLib.CriticalLRP.I529
