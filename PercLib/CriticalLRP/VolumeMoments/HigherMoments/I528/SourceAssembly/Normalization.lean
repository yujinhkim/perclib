/-
Integrated from `.ultramath/smx9u3mr3/m4/src/I528M4/Normalization.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.Exchange

/-! # Homogeneity and the corrected I.5.29 bridge scale -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open scoped BigOperators Topology
open Filter

namespace PercLib.CriticalLRP.I528

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I527

/-- Every multiset factor is homogeneous of degree its cardinality for any
family of linear-form evaluations homogeneous in the vertex variable. -/
theorem multisetEval_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {d : ℕ} (ell : (Fin d → ℝ) → V → ℝ)
    (hsmul : ∀ u a z, ell u (a • z) = a * ell u z)
    (m : Multiset (Fin d → ℝ)) (a : ℝ) (z : V) :
    multisetEval ell m (a • z) = a ^ m.card * multisetEval ell m z := by
  induction m using Multiset.induction with
  | empty => simp [multisetEval]
  | @cons u m ih =>
      change (m.map fun u => ell u (a • z)).prod =
        a ^ m.card * (m.map fun u => ell u z).prod at ih
      simp only [multisetEval, Multiset.map_cons, Multiset.prod_cons,
        Multiset.card_cons]
      rw [hsmul, ih, pow_succ]
      ring

/-- The complete bridge product has exactly `thirdDegree` homogeneity.  This is
the exponent omitted in the paper's final printed I.5.29 display. -/
theorem bridgeProduct_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {d n : ℕ} (ell : (Fin d → ℝ) → V → ℝ)
    (hsmul : ∀ u a z, ell u (a • z) = a * ell u z)
    {I : Finset (Fin n)}
    (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) (a : ℝ) (z : V) :
    (∏ i : I, multisetEval ell (S i 2) (a • z)) =
      a ^ thirdDegree S * ∏ i : I, multisetEval ell (S i 2) z := by
  simp_rw [multisetEval_smul ell hsmul]
  rw [Finset.prod_mul_distrib]
  congr 1
  simpa [thirdDegree] using
    (Finset.prod_pow_eq_pow_sum Finset.univ (fun i : I => (S i 2).card) a)

/-- Exact rate-times-ball identity.  The Riemann replacement supplies
`r^(d+c)`; after multiplication by the kernel slope the remaining scale is
`r^c`, not `1`. -/
theorem rate_mul_scaledBall_eq_rate_mul_bridgeCorrection {β α r A : ℝ}
    (d c : ℕ) (hr : 0 < r) :
    β * r ^ (-(d : ℝ) - α - 1) * (r ^ (((d + c : ℕ) : ℝ)) * A) =
      β * r ^ (-α - 1) * (r ^ (c : ℝ) * A) := by
  calc
    β * r ^ (-(d : ℝ) - α - 1) * (r ^ (((d + c : ℕ) : ℝ)) * A) =
        β * A * (r ^ (-(d : ℝ) - α - 1) * r ^ (((d + c : ℕ) : ℝ))) := by ring
    _ = β * A * r ^ (-(d : ℝ) - α - 1 + (((d + c : ℕ) : ℝ))) := by
        rw [Real.rpow_add hr]
    _ = β * A * r ^ (-α - 1 + (c : ℝ)) := by
        congr 2
        push_cast
        ring
    _ = β * A * (r ^ (-α - 1) * r ^ (c : ℝ)) := by
        rw [Real.rpow_add hr]
    _ = β * r ^ (-α - 1) * (r ^ (c : ℝ) * A) := by ring

/-- Zeroth bridge degree recovers the printed unscaled coefficient; this also
shows why no correction is visible for `P₃ = 1`. -/
theorem thirdDegree_zero_of_forall_card_eq_zero {d n : ℕ}
    {I : Finset (Fin n)}
    {S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)}
    (hS : ∀ i : I, (S i 2).card = 0) : thirdDegree S = 0 := by
  unfold thirdDegree
  exact Finset.sum_eq_zero fun i _ => hS i

end PercLib.CriticalLRP.I528

#print axioms PercLib.CriticalLRP.I528.multisetEval_smul
#print axioms PercLib.CriticalLRP.I528.bridgeProduct_smul
#print axioms PercLib.CriticalLRP.I528.rate_mul_scaledBall_eq_rate_mul_bridgeCorrection
#print axioms PercLib.CriticalLRP.I528.thirdDegree_zero_of_forall_card_eq_zero
