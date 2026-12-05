/-
Integration source:
`.ultramath/smx9xhkmx/m3/src/PercLib/CriticalLRP/Analysis/GyrationMoments/I514Assembly/Basic.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Conditional.Main

/-! # Scalar normal forms for the full-to-simplified I.5.18 reduction -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators ENNReal NNReal

namespace PercLib.CriticalLRP.I514

open PercLib.CriticalLRP.Analysis
open PercLib.CriticalLRP.EvenMoment

noncomputable section

/-- The Gaussian scale at order zero is `G`; at positive order it is the
source scale `F₁^p/G^(p-1)`.  This convention makes products work at every
order, including the trinomial terms with `a = 0` or `b = 0`. -/
def gaussianBaseScale (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ) (p : ℕ) (r : ℝ) : ℝ :=
  if p = 0 then G r else evenScale (F 1) G p r

@[simp] theorem gaussianBaseScale_zero (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ) (r : ℝ) :
    gaussianBaseScale F G 0 r = G r := by
  simp [gaussianBaseScale]

theorem gaussianBaseScale_of_pos {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {p : ℕ}
    (hp : 1 ≤ p) (r : ℝ) :
    gaussianBaseScale F G p r = evenScale (F 1) G p r := by
  simp [gaussianBaseScale, Nat.ne_of_gt hp]

/-- Every Gaussian lower scale is `G * (F₁/G)^p`, uniformly at order zero. -/
theorem gaussianBaseScale_eq_mul_ratio_pow {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (p : ℕ) {r : ℝ} (hG : G r ≠ 0) :
    gaussianBaseScale F G p r = G r * (F 1 r / G r) ^ p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [gaussianBaseScale_of_pos (Nat.one_le_iff_ne_zero.mpr hp)]
    rw [evenScale_eq_source_scale (Nat.one_le_iff_ne_zero.mpr hp) hG]
    ring

/-- A positive-`c` term has the exact factor `(r^2*G/F₁)^c` relative to
the full Gaussian scale.  This identity is the normalization at the heart of
the Gaussian elimination step. -/
theorem gaussianBaseScale_mul_natPow_div_evenScale {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    {p k c : ℕ} (hp : 1 ≤ p) (hkc : k + c = p)
    {r : ℝ} (hG : G r ≠ 0) (hF : F 1 r ≠ 0) :
    gaussianBaseScale F G k r * r ^ (2 * c) / evenScale (F 1) G p r =
      (r ^ 2 * G r / F 1 r) ^ c := by
  have hp0 : p ≠ 0 := by omega
  rw [gaussianBaseScale_eq_mul_ratio_pow k hG]
  rw [evenScale_eq_source_scale hp hG]
  have hpow : (F 1 r / G r) ^ p = (F 1 r / G r) ^ k * (F 1 r / G r) ^ c := by
    rw [← pow_add, hkc]
  rw [hpow]
  have hS : F 1 r / G r ≠ 0 := div_ne_zero hF hG
  have hr : r ^ 2 * G r / F 1 r = r ^ 2 / (F 1 r / G r) := by
    field_simp
  have hq : (r ^ 2 / (F 1 r / G r)) ^ c =
      r ^ (2 * c) / (F 1 r / G r) ^ c := by
    rw [div_pow, ← pow_mul]
  rw [hr, hq]
  field_simp [hS]

/-- Product law at all orders, without excluding zero indices. -/
theorem gaussianBaseScale_mul {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (a b : ℕ)
    {r : ℝ} (hG : G r ≠ 0) :
    gaussianBaseScale F G a r * gaussianBaseScale F G b r =
      G r * gaussianBaseScale F G (a + b) r := by
  rw [gaussianBaseScale_eq_mul_ratio_pow a hG,
    gaussianBaseScale_eq_mul_ratio_pow b hG,
    gaussianBaseScale_eq_mul_ratio_pow (a + b) hG, pow_add]
  ring

end
end PercLib.CriticalLRP.I514

namespace PercLib.CriticalLRP.I514

open PercLib.CriticalLRP.Analysis
open PercLib.CriticalLRP.EvenMoment
open PercLib.CriticalLRP.I518

noncomputable section

/-- Exact `c = 0` part of the full trinomial sum. -/
def gaussianZeroTriSum (F : ℕ → ℝ → ℝ) (B : ℕ → ℝ) (p : ℕ) (r : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
    if a = p ∨ b = p ∨ p - a - b = 0 then
      (if a = p ∨ b = p then 0 else
        triCoeff p a b (p - a - b) * F a r * F b r *
          r ^ (2 * (p - a - b)) * B (p - a - b))
    else 0

/-- Exact strictly positive-`c` remainder of the full trinomial sum. -/
def gaussianPositiveTriSum (F : ℕ → ℝ → ℝ) (B : ℕ → ℝ) (p : ℕ) (r : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
    if a = p ∨ b = p ∨ p - a - b = 0 then 0 else
      triCoeff p a b (p - a - b) * F a r * F b r *
        r ^ (2 * (p - a - b)) * B (p - a - b)

/-- The full source trinomial sum is exactly its zero and positive parts. -/
theorem momentTriSum_eq_gaussian_zero_add_positive (F : ℕ → ℝ → ℝ) (B : ℕ → ℝ)
    (p : ℕ) (r : ℝ) :
    momentTriSum F B p r = gaussianZeroTriSum F B p r + gaussianPositiveTriSum F B p r := by
  unfold momentTriSum gaussianZeroTriSum gaussianPositiveTriSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hab : a = p ∨ b = p <;> by_cases hc : p - a - b = 0 <;>
    simp [hab, hc]

/-- The endpoint trinomial coefficient is exactly the binomial coefficient
used in simplified equation (I.5.22). -/
theorem triCoeff_c_zero (p a : ℕ) (ha : a ≤ p) :
    triCoeff p a (p - a) 0 = ((2 * p).choose (2 * a) : ℝ) := by
  have h2a : 2 * a ≤ 2 * p := by omega
  have hsub : 2 * p - 2 * a = 2 * (p - a) := by omega
  have hfact := Nat.choose_mul_factorial_mul_factorial h2a
  rw [hsub] at hfact
  unfold triCoeff
  simp only [Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
  have hfa : ((Nat.factorial (2 * a) : ℕ) : ℝ) ≠ 0 := by positivity
  have hfb : ((Nat.factorial (2 * (p - a)) : ℕ) : ℝ) ≠ 0 := by positivity
  apply (div_eq_iff (mul_ne_zero hfa hfb)).2
  rw [← mul_assoc]
  exact_mod_cast hfact.symm

/-- The zero part is precisely the simplified I.5.22 two-cluster sum. -/
theorem gaussianZeroTriSum_eq_czero_sum {F : ℕ → ℝ → ℝ} {B : ℕ → ℝ}
    (hB0 : B 0 = 1) {p : ℕ} (hp : 2 ≤ p) (r : ℝ) :
    gaussianZeroTriSum F B p r =
      ∑ a ∈ Finset.Icc 1 (p - 1), ((2 * p).choose (2 * a) : ℝ) *
        F a r * F (p - a) r := by
  let z : ℕ → ℝ := fun a => ∑ b ∈ Finset.range (p + 1 - a),
    if a = p ∨ b = p ∨ p - a - b = 0 then
      (if a = p ∨ b = p then 0 else
        triCoeff p a b (p - a - b) * F a r * F b r *
          r ^ (2 * (p - a - b)) * B (p - a - b))
    else 0
  change (∑ a ∈ Finset.range (p + 1), z a) = _
  calc
    (∑ a ∈ Finset.range (p + 1), z a) = ∑ a ∈ Finset.Icc 1 (p - 1), z a := by
      symm
      apply Finset.sum_subset
      · intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have hap : a ≤ p - 1 := (Finset.mem_Icc.mp ha).2
        exact Finset.mem_range.mpr (by omega)
      · intro a ha hane
        have hale : a ≤ p := by
          have := Finset.mem_range.mp ha
          omega
        have ha0orp : a = 0 ∨ a = p := by
          have hnot : a ∉ Finset.Icc 1 (p - 1) := hane
          simp only [Finset.mem_Icc] at hnot
          omega
        rcases ha0orp with rfl | rfl
        · dsimp [z]
          apply Finset.sum_eq_zero
          intro b hb
          have hbp : b ≤ p := by
            have := Finset.mem_range.mp hb
            omega
          by_cases hbp' : b = p
          · simp [hbp']
          · have hc : p - b ≠ 0 := by omega
            simp [hbp', hc, show 0 ≠ p by omega]
        · dsimp [z]
          apply Finset.sum_eq_zero
          intro b hb
          simp
    _ = ∑ a ∈ Finset.Icc 1 (p - 1), ((2 * p).choose (2 * a) : ℝ) *
          F a r * F (p - a) r := by
      apply Finset.sum_congr rfl
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hap : a ≤ p - 1 := (Finset.mem_Icc.mp ha).2
      have hbe : p - a ∈ Finset.range (p + 1 - a) := by
        simp only [Finset.mem_range]
        omega
      change (∑ b ∈ Finset.range (p + 1 - a), _) = _
      rw [Finset.sum_eq_single (p - a)]
      · have hab : ¬ (a = p ∨ p - a = p) := by omega
        simp [hab, hB0, triCoeff_c_zero p a (by omega)]
      · intro b hb hne
        have hbp : b ≤ p - a := by
          have := Finset.mem_range.mp hb
          omega
        have hab : ¬ (a = p ∨ b = p) := by omega
        have hc : p - a - b ≠ 0 := by omega
        simp [hab, hc]
      · intro h
        exact (h hbe).elim

end
end PercLib.CriticalLRP.I514

#print axioms PercLib.CriticalLRP.I514.gaussianBaseScale_mul_natPow_div_evenScale
#print axioms PercLib.CriticalLRP.I514.gaussianBaseScale_mul
#print axioms PercLib.CriticalLRP.I514.momentTriSum_eq_gaussian_zero_add_positive
#print axioms PercLib.CriticalLRP.I514.triCoeff_c_zero
#print axioms PercLib.CriticalLRP.I514.gaussianZeroTriSum_eq_czero_sum
