/-
# The elementary constant of Lemma I.5.27

Lemma I.5.27 of arXiv:2508.18807v1 bounds the `n`-point monomial cluster sum by
`(1+o(1)) C^{n+p} n! p! σ(r)^p (Ê|K|)^{n-1} E|K|`; the paper says the bound
"follows since `sqrt((4n-5)!! (2p)!)` is bounded by `C̃^{n+p} n! p!`".  Here the
elementary inequality is proved with the explicit `C = 4`:

  `sqrt((4n-5)!! · (2p)!/2^p) ≤ 4^{n+p} · n! · p!`     (`n, p ≥ 1`),

where the odd double factorial is `(2m-1)!! = Π_{k<m}(2k+1)`.  No percolation
input: this is the last arithmetic step of Lemma I.5.27 once the asymptotic order
estimates (I.5.14 and I.4.20) are available.
-/
module
public import Mathlib

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

@[expose] public section

namespace PercLib.CriticalLRP.EvenMoment

/-- The product of the first `n` odd numbers, i.e. `(2n-1)!!`. -/
def oddDoubleFactorial (n : ℕ) : ℕ := ∏ k ∈ Finset.range n, (2 * k + 1)

@[simp] theorem oddDoubleFactorial_zero : oddDoubleFactorial 0 = 1 := by
  simp [oddDoubleFactorial]

theorem oddDoubleFactorial_succ (n : ℕ) :
    oddDoubleFactorial (n + 1) = oddDoubleFactorial n * (2 * n + 1) := by
  simp [oddDoubleFactorial, Finset.prod_range_succ]

/-- `(2m)! = 2^m m! (2m-1)!!`. -/
theorem factorial_two_mul (m : ℕ) :
    (2 * m).factorial = 2 ^ m * m.factorial * oddDoubleFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfac : (2 * (m + 1)).factorial
        = (2 * m + 1 + 1) * ((2 * m + 1) * (2 * m).factorial) := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 from by ring, Nat.factorial_succ,
        Nat.factorial_succ]
    rw [hfac, ih, oddDoubleFactorial_succ, pow_succ, Nat.factorial_succ]
    ring

/-- `(2m-1)!! ≤ 2^m m!`. -/
theorem oddDoubleFactorial_le (m : ℕ) : oddDoubleFactorial m ≤ 2 ^ m * m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [oddDoubleFactorial_succ]
    calc oddDoubleFactorial m * (2 * m + 1) ≤ (2 ^ m * m.factorial) * (2 * m + 1) :=
          Nat.mul_le_mul_right _ ih
      _ ≤ (2 ^ m * m.factorial) * (2 * (m + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ (m + 1) * (m + 1).factorial := by
          rw [pow_succ, Nat.factorial_succ]
          ring

/-- `(2m)! ≤ 4^m (m!)²`. -/
theorem factorial_two_mul_le (m : ℕ) :
    (2 * m).factorial ≤ 4 ^ m * m.factorial * m.factorial := by
  rw [factorial_two_mul]
  calc 2 ^ m * m.factorial * oddDoubleFactorial m
      ≤ 2 ^ m * m.factorial * (2 ^ m * m.factorial) := Nat.mul_le_mul_left _ (oddDoubleFactorial_le m)
    _ = 4 ^ m * m.factorial * m.factorial := by
        rw [show (4 : ℕ) ^ m = 2 ^ m * 2 ^ m from by rw [← mul_pow]; norm_num]
        ring

/-- **The constant of Lemma I.5.27**, explicit `C = 4`. -/
theorem i527_constant (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    Real.sqrt ((oddDoubleFactorial (2 * n - 2) : ℝ) * ((2 * p).factorial : ℝ) / 2 ^ p)
      ≤ 4 ^ (n + p) * (n.factorial : ℝ) * (p.factorial : ℝ) := by
  set m := n - 1 with hm
  have hm2 : 2 * m = 2 * n - 2 := by omega
  have hA1 : (oddDoubleFactorial (2 * n - 2) : ℝ)
      ≤ (2 : ℝ) ^ (2 * n - 2) * ((2 * n - 2).factorial : ℝ) := by
    have h := oddDoubleFactorial_le (2 * n - 2)
    have h' : ((oddDoubleFactorial (2 * n - 2) : ℕ) : ℝ)
        ≤ ((2 ^ (2 * n - 2) * (2 * n - 2).factorial : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h' ⊢
    linarith
  have hA2 : ((2 * n - 2).factorial : ℝ) ≤ 4 ^ m * (m.factorial : ℝ) * (m.factorial : ℝ) := by
    rw [← hm2]
    exact_mod_cast factorial_two_mul_le m
  have hA : (oddDoubleFactorial (2 * n - 2) : ℝ)
      ≤ (2 : ℝ) ^ (2 * n - 2) * (4 ^ m * (m.factorial : ℝ) * (m.factorial : ℝ)) :=
    hA1.trans (mul_le_mul_of_nonneg_left hA2 (by positivity))
  have hC : ((2 * p).factorial : ℝ)
      ≤ 4 ^ p * (p.factorial : ℝ) * (p.factorial : ℝ) * 2 ^ p := by
    have h := factorial_two_mul_le p
    have h' : (((2 * p).factorial : ℕ) : ℝ)
        ≤ ((4 ^ p * p.factorial * p.factorial : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    calc ((2 * p).factorial : ℝ) ≤ 4 ^ p * (p.factorial : ℝ) * (p.factorial : ℝ) := h'
      _ ≤ (4 ^ p * (p.factorial : ℝ) * (p.factorial : ℝ)) * 2 ^ p :=
          le_mul_of_one_le_right (by positivity)
            (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hAB : (oddDoubleFactorial (2 * n - 2) : ℝ) * ((2 * p).factorial : ℝ) / 2 ^ p
      ≤ ((2 : ℝ) ^ (2 * n - 2) * (4 ^ m * (m.factorial : ℝ) * (m.factorial : ℝ))) *
        (4 ^ p * (p.factorial : ℝ) * (p.factorial : ℝ) * 2 ^ p) := by
    have h2p : (0:ℝ) < 2 ^ p := by positivity
    have h1 : (oddDoubleFactorial (2 * n - 2) : ℝ) * ((2 * p).factorial : ℝ) / 2 ^ p
        ≤ (oddDoubleFactorial (2 * n - 2) : ℝ) * ((2 * p).factorial : ℝ) := by
      rw [div_le_iff₀ h2p]
      exact le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    exact h1.trans (mul_le_mul hA hC (by positivity) (by positivity))
  have hmle : (m.factorial : ℝ) ≤ (n.factorial : ℝ) := by
    have h : m.factorial ≤ n.factorial := Nat.factorial_le (by omega)
    exact_mod_cast h
  have hpow : (2 : ℝ) ^ (2 * n - 2) * 4 ^ m * 4 ^ p * 2 ^ p
      ≤ 4 ^ (n + p) * 4 ^ (n + p) := by
    have e1 : (4 : ℝ) ^ m = 2 ^ (2 * m) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_mul]
    have e2 : (4 : ℝ) ^ p = 2 ^ (2 * p) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_mul]
    have e3 : (4 : ℝ) ^ (n + p) = 2 ^ (2 * (n + p)) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_mul]
    rw [e1, e2, e3, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have hfacnn : (0:ℝ) ≤ (m.factorial : ℝ) := by positivity
  have hfin : ((2 : ℝ) ^ (2 * n - 2) * (4 ^ m * (m.factorial : ℝ) * (m.factorial : ℝ))) *
        (4 ^ p * (p.factorial : ℝ) * (p.factorial : ℝ) * 2 ^ p)
      ≤ (4 ^ (n + p) * (n.factorial : ℝ) * (p.factorial : ℝ)) ^ 2 := by
    have h1 : ((2 : ℝ) ^ (2 * n - 2) * (4 ^ m * (m.factorial : ℝ) * (m.factorial : ℝ))) *
        (4 ^ p * (p.factorial : ℝ) * (p.factorial : ℝ) * 2 ^ p)
        ≤ ((2 : ℝ) ^ (2 * n - 2) * (4 ^ m * (n.factorial : ℝ) * (n.factorial : ℝ))) *
          (4 ^ p * (p.factorial : ℝ) * (p.factorial : ℝ) * 2 ^ p) := by
      have ha : (4:ℝ) ^ m * (m.factorial : ℝ) ≤ (4:ℝ) ^ m * (n.factorial : ℝ) :=
        mul_le_mul_of_nonneg_left hmle (by positivity)
      have hb : (4:ℝ) ^ m * (m.factorial : ℝ) * (m.factorial : ℝ)
          ≤ (4:ℝ) ^ m * (n.factorial : ℝ) * (n.factorial : ℝ) :=
        mul_le_mul ha hmle (by positivity) (by positivity)
      have hc : (2:ℝ) ^ (2 * n - 2) * ((4:ℝ) ^ m * (m.factorial : ℝ) * (m.factorial : ℝ))
          ≤ (2:ℝ) ^ (2 * n - 2) * ((4:ℝ) ^ m * (n.factorial : ℝ) * (n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    have h2 : ((2 : ℝ) ^ (2 * n - 2) * (4 ^ m * (n.factorial : ℝ) * (n.factorial : ℝ))) *
        (4 ^ p * (p.factorial : ℝ) * (p.factorial : ℝ) * 2 ^ p)
        ≤ (4 ^ (n + p) * (n.factorial : ℝ) * (p.factorial : ℝ)) ^ 2 := by
      have hsplit : ((2 : ℝ) ^ (2 * n - 2) * (4 ^ m * (n.factorial : ℝ) * (n.factorial : ℝ))) *
          (4 ^ p * (p.factorial : ℝ) * (p.factorial : ℝ) * 2 ^ p)
          = ((2 : ℝ) ^ (2 * n - 2) * 4 ^ m * 4 ^ p * 2 ^ p) *
            ((n.factorial : ℝ) * (n.factorial : ℝ) * ((p.factorial : ℝ) * (p.factorial : ℝ))) := by
        ring
      rw [hsplit, show (4 ^ (n + p) * (n.factorial : ℝ) * (p.factorial : ℝ)) ^ 2
          = (4 ^ (n + p) * 4 ^ (n + p)) *
            ((n.factorial : ℝ) * (n.factorial : ℝ) * ((p.factorial : ℝ) * (p.factorial : ℝ))) by ring]
      exact mul_le_mul hpow le_rfl (by positivity) (by positivity)
    exact h1.trans h2
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hAB.trans hfin⟩

end PercLib.CriticalLRP.EvenMoment

#print axioms PercLib.CriticalLRP.EvenMoment.i527_constant
