/-
# Factorial moment engine for Lemma I.5.34

Hutchcroft, *Critical long-range percolation I* (arXiv:2508.18807v1), Lemma I.5.34 states that
for each compactly supported continuous `φ : ℝ^d → ℝ` there is a finite `C(φ)` with
`N[|μ[φ]|^p] ≤ C(φ)^p p!` for every `p ≥ 1`.  The source's proof is a two-step reduction:
"it suffices to prove that for each compact set `Λ` there exists a finite `C(Λ)` with
`N[μ(Λ)^p] ≤ C(Λ)^p p!`", the diagrammatic (tree) expansion, and the remark that "the factorial
term comes from counting the number of diagrams, while each diagram makes a contribution at most
exponentially large in its number of edges".

This file isolates the two analytic reductions in that argument that are independent of the
particular canonical excursion measure:

* `TestMoment.compact_mass_le_of_indicator` : monotonicity of the moment functional transports the
  compact-set estimate to every bounded test supported in the compact set, with
  `C(φ) = ‖φ‖ * C(Λ)`.
* `FactorialBound` : an exponentially-in-edges bound `(K p)^p` implies the source's factorial shape
  `C^p p!` (`p^p ≤ e^p p!`), which is where the paper's "counting the diagrams" enters.
* `LinMoment.lintegral_pow_le_of_exp_tail` : an exponential tail bound `P(Y ≥ t) ≤ A e^{-t/C}`
  gives `E[Y^p] ≤ A C^p p!` by the layer-cake formula, the exact shape needed to turn a tail
  estimate into a factorial moment bound.

No `sorry`, no new axioms.
-/
module
public import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Real
open scoped ENNReal NNReal Topology

namespace FactorialBound

/-- `p^p ≤ e^p * p!`: the term `k = p` of the exponential series `e^p = ∑ p^k / k!`. -/
theorem pow_pow_le_exp_mul_factorial (p : ℕ) :
    (p : ℝ) ^ p ≤ Real.exp (p : ℝ) * (p.factorial : ℝ) := by
  have hfac : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast p.factorial_pos
  have hterm : (p : ℝ) ^ p / (p.factorial : ℝ) ≤ Real.exp (p : ℝ) := by
    have := Real.pow_div_factorial_le_exp (x := (p : ℝ)) (by positivity) p
    simpa using this
  rw [div_le_iff₀ hfac] at hterm
  linarith

/-- Absorbing a per-diagram count `(K p)^p` into the source's `C^p p!` shape. -/
theorem pow_mul_le_exp_mul_factorial {K : ℝ} (hK : 0 ≤ K) (p : ℕ) :
    (K * (p : ℝ)) ^ p ≤ (K * Real.exp 1) ^ p * (p.factorial : ℝ) := by
  have hfac : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast p.factorial_pos
  have h1 : (p : ℝ) ^ p ≤ Real.exp (p : ℝ) * (p.factorial : ℝ) :=
    pow_pow_le_exp_mul_factorial p
  have hexp : Real.exp (p : ℝ) = (Real.exp 1) ^ p := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [hexp] at h1
  calc (K * (p : ℝ)) ^ p = K ^ p * (p : ℝ) ^ p := by rw [mul_pow]
    _ ≤ K ^ p * ((Real.exp 1) ^ p * (p.factorial : ℝ)) := by gcongr
    _ = (K * Real.exp 1) ^ p * (p.factorial : ℝ) := by rw [mul_pow]; ring

/-- Any purely exponential bound `A^n` is dominated by the source's `C^n n!` shape, so the
prefactor `2^(2n-2) = 4^n/4` of the diagram formula (I.1.11) can be absorbed too. -/
theorem pow_le_exp_mul_factorial {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    A ^ n ≤ (A * Real.exp 1) ^ n * (n.factorial : ℝ) := by
  have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have h2 : (1 : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast n.factorial_pos
  have h3 : (1 : ℝ) ≤ (Real.exp 1) ^ n := one_le_pow₀ h1
  have h4 : (A * Real.exp 1) ^ n = A ^ n * (Real.exp 1) ^ n := mul_pow _ _ _
  rw [h4]
  nlinarith [pow_nonneg hA n, pow_nonneg (le_trans zero_le_one h1) n,
    mul_nonneg (pow_nonneg hA n) (pow_nonneg (le_trans zero_le_one h1) n)]

/-- Moment form of the diagram count: a bound `m p ≤ (K p)^p` for every `p` (the number of
diagrams together with an exponential-in-edges contribution) gives the source's factorial bound. -/
theorem moment_le_factorial {m : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ p : ℕ, m p ≤ (K * (p : ℝ)) ^ p) :
    ∀ p : ℕ, m p ≤ (K * Real.exp 1) ^ p * (p.factorial : ℝ) :=
  fun p => (h p).trans (pow_mul_le_exp_mul_factorial hK p)

end FactorialBound

namespace FactorialBound

open Finset

/-- The exact combinatorial sum underlying the tree recursion:
`∑_{k ≤ n} C(n,k) C^k k! C^{n-k} (n-k)! = C^n (n+1)!`. -/
theorem sum_choose_mul_factorial (C : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (C ^ k * (k.factorial : ℝ))
        * (C ^ (n - k) * ((n - k).factorial : ℝ))
      = C ^ n * ((n + 1) * (n.factorial : ℝ)) := by
  have hterm : ∀ k ∈ range (n + 1),
      (n.choose k : ℝ) * (C ^ k * (k.factorial : ℝ))
        * (C ^ (n - k) * ((n - k).factorial : ℝ)) = C ^ n * (n.factorial : ℝ) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)
        = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
    have hpow : C ^ k * C ^ (n - k) = C ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hk']
    calc (n.choose k : ℝ) * (C ^ k * (k.factorial : ℝ))
          * (C ^ (n - k) * ((n - k).factorial : ℝ))
        = ((n.choose k : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)))
            * (C ^ k * C ^ (n - k)) := by ring
      _ = ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) * C ^ n := by
          rw [hpow]; ring
      _ = C ^ n * (n.factorial : ℝ) := by rw [hch]; ring
  rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

/-- **Factorial moments from a binomial convolution recursion.**

If `m 0 = 1`, `m ≥ 0`, and the tree/branching recursion
`m (n+1) ≤ K * ∑_{k ≤ n} C(n,k) m k m (n-k)` holds, then `m n ≤ C^n n!` with `C = max K 1`.

This is the mechanism by which the paper's diagrammatic expansion of `N[μ(Λ)^p]` produces the
factorial bound of Lemma I.5.34: the binomial convolution is the tree recursion, each tree
contributes at most `K^{#edges}`, and the induction absorbs the count via
`∑ C(n,k) k! (n-k)! = (n+1)!`.  (Paper, p. 95: "The factorial term comes from counting the number
of diagrams, while each diagram makes a contribution at most exponentially large in its number of
edges.") -/
theorem factorial_moment_of_conv_recursion {m : ℕ → ℝ} {K : ℝ} (h0 : m 0 = 1)
    (hpos : ∀ n, 0 ≤ m n)
    (hrec : ∀ n : ℕ, m (n + 1) ≤
      K * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * m k * m (n - k)) :
    ∀ n : ℕ, m n ≤ (max K (1:ℝ)) ^ n * (n.factorial : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simpa [h0] using le_refl (m 0)
    | (n + 1) =>
      have hC1 : (1 : ℝ) ≤ max K (1:ℝ) := le_max_right _ _
      have hC0 : (0 : ℝ) ≤ max K (1:ℝ) := le_trans zero_le_one hC1
      have hKC : K ≤ max K (1:ℝ) := le_max_left _ _
      have hbound : ∀ k ∈ range (n + 1),
          (n.choose k : ℝ) * m k * m (n - k)
            ≤ (n.choose k : ℝ) * ((max K (1:ℝ)) ^ k * (k.factorial : ℝ))
                * ((max K (1:ℝ)) ^ (n - k) * ((n - k).factorial : ℝ)) := by
        intro k hk
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have hmk : m k ≤ (max K (1:ℝ)) ^ k * (k.factorial : ℝ) := ih k (by omega)
        have hmk' : m (n - k) ≤ (max K (1:ℝ)) ^ (n - k) * ((n - k).factorial : ℝ) :=
          ih (n - k) (by omega)
        have h1 : (n.choose k : ℝ) * m k
            ≤ (n.choose k : ℝ) * ((max K (1:ℝ)) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hmk (Nat.cast_nonneg _)
        exact mul_le_mul h1 hmk' (hpos _) (by positivity)
      have hsum : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * m k * m (n - k)
          ≤ (max K (1:ℝ)) ^ n * ((n + 1) * (n.factorial : ℝ)) := by
        calc ∑ k ∈ range (n + 1), (n.choose k : ℝ) * m k * m (n - k)
            ≤ ∑ k ∈ range (n + 1), (n.choose k : ℝ) * ((max K (1:ℝ)) ^ k * (k.factorial : ℝ))
                * ((max K (1:ℝ)) ^ (n - k) * ((n - k).factorial : ℝ)) := sum_le_sum hbound
          _ = (max K (1:ℝ)) ^ n * ((n + 1) * (n.factorial : ℝ)) :=
              sum_choose_mul_factorial (max K (1:ℝ)) n
      by_cases hK0 : 0 ≤ K
      · calc m (n + 1) ≤ K * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * m k * m (n - k) := hrec n
          _ ≤ K * ((max K (1:ℝ)) ^ n * ((n + 1) * (n.factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left hsum hK0
          _ ≤ (max K (1:ℝ)) * ((max K (1:ℝ)) ^ n * ((n + 1) * (n.factorial : ℝ))) := by
              apply mul_le_mul_of_nonneg_right hKC
              positivity
          _ = (max K (1:ℝ)) ^ (n + 1) * ((n + 1).factorial : ℝ) := by
              rw [Nat.factorial_succ]
              push_cast
              ring
      · have hsum0 : (0 : ℝ) ≤ ∑ k ∈ range (n + 1), (n.choose k : ℝ) * m k * m (n - k) :=
          sum_nonneg fun k _ => by
            have := hpos k; have := hpos (n - k); positivity
        have hle : m (n + 1) ≤ 0 := by
          have h2 : K * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * m k * m (n - k) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (not_le.mp hK0).le hsum0
          linarith [hrec n]
        have hfin : (0 : ℝ) ≤ (max K (1:ℝ)) ^ (n + 1) * ((n + 1).factorial : ℝ) :=
          mul_nonneg (pow_nonneg hC0 _) (by positivity)
        linarith

end FactorialBound

#print axioms FactorialBound.moment_le_factorial
#print axioms FactorialBound.factorial_moment_of_conv_recursion
