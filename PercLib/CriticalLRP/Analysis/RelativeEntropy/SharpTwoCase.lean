/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0lefju/m3`, revision 2.



# Sharp constants in the two-case event-Pinsker step

Source: T. Hutchcroft, *On the derivation of mean-field percolation critical exponents from the
triangle condition* (arXiv:2106.06400v2), Theorem 3.1 and the proof of Theorem 1.3.

The source's generalised Pinsker inequality (3.2) is

`|μ(A) - ν(A)|² ≤ 2 D_KL(μ‖ν) max {μ(A), ν(A)}`   for every event `A`,

and the entropy budget (3.7) is
`D_KL(X‖Y) ≤ |β₁-β₂|²/(2 min{β₁,β₂}) ∑_e J_e Rev_{β₁}(T,e)`.
The source then derives, in the proof of Theorem 1.3, the "stronger inequality" (3.8)

`P_{β₂}(|K| ≥ n) ≤ 2 P_{β₁}(|K| ≥ n) + (4/β₁) |β₂-β₁|² ∑_{k=1}^n P_{β₁}(|K| ≥ k)`

by splitting into the cases `P_{β₂}(A) ≤ 2 P_{β₁}(A)` and `P_{β₂}(A) ≥ 2 P_{β₁}(A)`; in the
second case it uses `|P_{β₂}(A) - P_{β₁}(A)| ≥ P_{β₂}(A)/2`, hence
`P_{β₂}(A)² ≤ 4 |P_{β₂}(A) - P_{β₁}(A)|² ≤ 8 D P_{β₂}(A)`, i.e. `P_{β₂}(A) ≤ 8 D` — the
constant `8` that production reproduces as `two_le_add_eight_mul` and that reaches the final
statement as the factor `4A/β₁`.

This file records that the split is lossy by exactly a factor `4`. Writing `u := μ(A)`,
`v := ν(A)`, `D := D_KL(μ‖ν)`, the constraint (3.2) alone yields the exact bound
`v ≤ u + D + √(D² + 2Du)`, hence `v ≤ 2u + 2D`: the coefficient of `D` is `2`, not `8`.
The bound is *attained*, so `2` cannot be lowered, and with (3.7) plus the revealment
estimate `∑_e J_e Rev_{β₁}(T,e) ≤ A ∑_{k≤n} P_{β₁}(|K| ≥ k)` the source's (3.8) holds with
`A/β₁` in place of `4A/β₁`, again with an attained constant.

The two separate constants are both sharp *for their own case*: `8` is attained subject to the
case hypothesis `2u ≤ v` (see `eight_sharp`), so the gain is not available inside the source's
case split; it comes only from treating the two cases at once. Nothing here changes the source's
probabilistic inputs (3.2) and (3.7), which are hypotheses throughout.
-/
module

public import Mathlib

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

/-!
# Sharp two-case bound for the generalised Pinsker inequality

All results are about real numbers `u v D` satisfying `0 ≤ u`, `0 ≤ D` and
`(v - u)² ≤ 2 D max u v`, the shape of the source's (3.2).
-/

namespace LRP
namespace Sharp

/-- **Exact form of the two-case step.**  From the generalised Pinsker inequality (3.2) one gets
`v ≤ u + D + √(D² + 2Du)`; this is the exact upper bound for `v` in terms of `u` and `D`, and
`attained` below shows that it cannot be improved. -/
theorem le_add_add_sqrt {u v D : ℝ} (hu : 0 ≤ u) (hD : 0 ≤ D)
    (h : (v - u) ^ 2 ≤ 2 * D * max u v) :
    v ≤ u + D + Real.sqrt (D ^ 2 + 2 * D * u) := by
  have hD0 : 0 ≤ D ^ 2 + 2 * D * u := by nlinarith
  rcases le_or_gt v u with hvu | huv
  · have := Real.sqrt_nonneg (D ^ 2 + 2 * D * u)
    linarith
  · -- in this case `max u v = v` and `s := v - u > 0`
    have hmax : max u v = v := max_eq_right huv.le
    rw [hmax] at h
    have hs : 0 < v - u := by linarith
    have h1 : (v - u) ^ 2 ≤ 2 * D * (u + (v - u)) := by nlinarith
    -- complete the square: `(D + s - D)² ≤ D² + 2Du` with `s := v - u`
    have h2 : (v - u - D) ^ 2 ≤ D ^ 2 + 2 * D * u := by nlinarith
    have hbound : v - u ≤ D + Real.sqrt (D ^ 2 + 2 * D * u) := by
      rcases le_or_gt (v - u) D with hsd | hsd
      · have := Real.sqrt_nonneg (D ^ 2 + 2 * D * u)
        linarith
      · have hsq : Real.sqrt ((v - u - D) ^ 2) = v - u - D :=
          Real.sqrt_sq (by linarith)
        calc v - u = (v - u - D) + D := by ring
          _ ≤ Real.sqrt (D ^ 2 + 2 * D * u) + D := by
              linarith [Real.sqrt_le_sqrt h2, hsq]
          _ = D + Real.sqrt (D ^ 2 + 2 * D * u) := by ring
    linarith

/-- **The `2u + 2D` form**, which is what replaces the source's `2u + 8D`: the coefficient of the
relative entropy is `2`, not `8`. -/
theorem le_two_mul_add_two_mul {u v D : ℝ} (hu : 0 ≤ u) (hD : 0 ≤ D)
    (h : (v - u) ^ 2 ≤ 2 * D * max u v) :
    v ≤ 2 * u + 2 * D := by
  have hmain := le_add_add_sqrt hu hD h
  have hsq : D ^ 2 + 2 * D * u ≤ (D + u) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (D ^ 2 + 2 * D * u) ≤ D + u := by
    calc Real.sqrt (D ^ 2 + 2 * D * u) ≤ Real.sqrt ((D + u) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = D + u := Real.sqrt_sq (by linarith)
  linarith

/-- **The exact bound is attained**: for every `u ≥ 0` and `D ≥ 0` the triple
`(u, u + D + √(D² + 2Du), D)` satisfies the constraint (3.2) with equality.  Hence the bound
`le_add_add_sqrt` cannot be improved, and neither can the coefficient `2` of `D` in
`le_two_mul_add_two_mul`. -/
theorem attained {u D : ℝ} (hu : 0 ≤ u) (hD : 0 ≤ D) :
    ((u + D + Real.sqrt (D ^ 2 + 2 * D * u)) - u) ^ 2
      = 2 * D * max u (u + D + Real.sqrt (D ^ 2 + 2 * D * u)) := by
  have hle : u ≤ u + D + Real.sqrt (D ^ 2 + 2 * D * u) := by
    have := Real.sqrt_nonneg (D ^ 2 + 2 * D * u)
    linarith
  rw [max_eq_right hle]
  have hsq : Real.sqrt (D ^ 2 + 2 * D * u) ^ 2 = D ^ 2 + 2 * D * u :=
    Real.sq_sqrt (by nlinarith)
  nlinarith

/-- The coefficient of `D` in any bound `v ≤ λ u + μ D` valid under (3.2) is at least `2`; the
value `2` is attained, at `u = 0`. -/
theorem two_le_of_forall {lam μ : ℝ}
    (h : ∀ u v D : ℝ, 0 ≤ u → 0 ≤ D →
      (v - u) ^ 2 ≤ 2 * D * max u v → v ≤ lam * u + μ * D) :
    2 ≤ μ := by
  have hinst := h 0 2 1 le_rfl zero_le_one (by norm_num)
  linarith

/-- With the coefficient of `D` fixed at the sharp value `2`, the coefficient of `u` is at least
`2`: the constant `2` in `2u` cannot be lowered.  (The bound is approached by triples with
`D = (v-1)²/(2v)` and `v → ∞`, i.e. by `P_{β₁}(A)` small compared with the entropy budget.) -/
theorem two_le_of_forall_two {lam : ℝ}
    (h : ∀ u v D : ℝ, 0 ≤ u → 0 ≤ D →
      (v - u) ^ 2 ≤ 2 * D * max u v → v ≤ lam * u + 2 * D) :
    2 ≤ lam := by
  by_contra hcon
  rw [not_le] at hcon
  have hpos : 0 < 2 - lam := by linarith
  set v : ℝ := 1 / (2 - lam) + 1 with hv
  have hv1 : 1 ≤ v := by
    have h1 : 0 < 1 / (2 - lam) := by positivity
    rw [hv]
    linarith
  have hv0 : 0 < v := by linarith
  have hprod : 1 < (2 - lam) * v := by
    rw [hv]
    field_simp
    linarith
  have hinv : 1 / v < 2 - lam := by
    rw [div_lt_iff₀ hv0]
    linarith
  have hD : 0 ≤ (v - 1) ^ 2 / (2 * v) := by positivity
  have hmax : max (1 : ℝ) v = v := max_eq_right hv1
  have hcon' : (v - 1) ^ 2 ≤ 2 * ((v - 1) ^ 2 / (2 * v)) * max (1 : ℝ) v := by
    rw [hmax]
    have h2 : 2 * ((v - 1) ^ 2 / (2 * v)) * v = (v - 1) ^ 2 := by
      field_simp
    linarith
  have hinst := h 1 v ((v - 1) ^ 2 / (2 * v)) zero_le_one hD hcon'
  have hDv : 2 * ((v - 1) ^ 2 / (2 * v)) = (v - 1) ^ 2 / v := by
    field_simp
  have hsq : (v - 1) ^ 2 / v = v - 2 + 1 / v := by
    field_simp
    ring
  rw [mul_one, hDv, hsq] at hinst
  linarith

/-- The source's case-2 constant `8` is *attained* for its own case: subject to the case
hypothesis `2u ≤ v` one cannot replace `8` by anything smaller.  Hence the improvement in
`le_two_mul_add_two_mul` is available only by handling both cases at once. -/
theorem eight_sharp {C : ℝ}
    (h : ∀ u v D : ℝ, 0 ≤ u → 0 ≤ D → 2 * u ≤ v →
      (v - u) ^ 2 ≤ 2 * D * v → v ≤ C * D) :
    8 ≤ C := by
  have hinst := h 4 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- The constant `A / β₁` in the sharpened (3.8) is attained, so it cannot be replaced by
anything smaller: take `u = 0`, `D = Δ²R/(2β₁)` and `R = A S`.  This is the exact counterpart of
the source's factor `4A/β₁`. -/
theorem source_38_attained {A β₁ β₂ R S : ℝ} (hβ₁ : 0 < β₁) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hR : R = A * S) :
    (2 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R) - 0) ^ 2
        = 2 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R) * max 0 (2 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R)) ∧
      2 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R) = A * (β₂ - β₁) ^ 2 / β₁ * S := by
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hc : 0 ≤ (β₂ - β₁) ^ 2 / (2 * β₁) * R := by positivity
  constructor
  · rw [max_eq_right (by linarith)]
    ring
  · rw [hR]
    field_simp

/-- **Drop-in strengthening of production's `two_le_add_eight_mul`**: same hypotheses, conclusion
`a ≤ 2 b + 2 κ` in place of `a ≤ 2 b + 8 κ`. -/
theorem two_le_add_two_mul (a b κ : ℝ) (hb : 0 ≤ b) (hκ : 0 ≤ κ)
    (h : (a - b) ^ 2 ≤ 2 * κ * max a b) : a ≤ 2 * b + 2 * κ := by
  rw [max_comm] at h
  exact le_two_mul_add_two_mul hb hκ h

/-- The source's displayed conclusion `a ≤ 2 b + 8 κ` still holds; it is a consequence of the
sharpened bound and is recorded to certify compatibility with `two_le_add_eight_mul`. -/
theorem two_le_add_eight_mul_of_sharp (a b κ : ℝ) (hb : 0 ≤ b) (hκ : 0 ≤ κ)
    (h : (a - b) ^ 2 ≤ 2 * κ * max a b) : a ≤ 2 * b + 8 * κ := by
  have hsharp := two_le_add_two_mul a b κ hb hκ h
  linarith

/-- **The sharpened two-intensity comparison (3.8).**  With `u = P_{β₁}(A)`, `v = P_{β₂}(A)`,
`D` a relative entropy satisfying the generalised Pinsker inequality (3.2), the entropy budget
(3.7) in the source's `min` form with revealment-weight `R = ∑_e J_e Rev_{β₁}(T,e)`, and the
revealment estimate `R ≤ A S` with `S = ∑_{k=1}^n P_{β₁}(|K| ≥ k)`, one has

`v ≤ 2 u + A (β₂-β₁)² S / β₁`.

The source's (3.8) has `4 A (β₂-β₁)² S / β₁` on the right; the factor `4` is unnecessary. -/
theorem source_38_sharp {A β₁ β₂ u v D R S : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hu : 0 ≤ u) (hD0 : 0 ≤ D)
    (hrev : R ≤ A * S)
    (hbudget : D ≤ (β₂ - β₁) ^ 2 / (2 * min β₁ β₂) * R)
    (hpinsker : (v - u) ^ 2 ≤ 2 * D * max u v) :
    v ≤ 2 * u + A * (β₂ - β₁) ^ 2 / β₁ * S := by
  have hAS : 0 ≤ A * S := mul_nonneg hA hS
  have hmin : min β₁ β₂ = β₁ := min_eq_left hβ
  rw [hmin] at hbudget
  have hc : 0 ≤ (β₂ - β₁) ^ 2 / β₁ := by positivity
  have hDle : 2 * D ≤ (β₂ - β₁) ^ 2 / β₁ * (A * S) := by
    have h1 : 2 * D ≤ 2 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R) := by linarith
    have h2 : 2 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R) = (β₂ - β₁) ^ 2 / β₁ * R := by
      field_simp
    have h3 : (β₂ - β₁) ^ 2 / β₁ * R ≤ (β₂ - β₁) ^ 2 / β₁ * (A * S) :=
      mul_le_mul_of_nonneg_left hrev hc
    linarith
  have hmain := le_two_mul_add_two_mul hu hD0 hpinsker
  have hfinal : (β₂ - β₁) ^ 2 / β₁ * (A * S) = A * (β₂ - β₁) ^ 2 / β₁ * S := by
    field_simp
  rw [hfinal] at hDle
  linarith

/-- The source's displayed (3.8) with its constant `4 A / β₁`; a consequence of the sharpened
form, recorded to certify that nothing is lost against the published statement. -/
theorem source_38_of_source_constant {A β₁ β₂ u v D R S : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hu : 0 ≤ u) (hD0 : 0 ≤ D)
    (hrev : R ≤ A * S)
    (hbudget : D ≤ (β₂ - β₁) ^ 2 / (2 * min β₁ β₂) * R)
    (hpinsker : (v - u) ^ 2 ≤ 2 * D * max u v) :
    v ≤ 2 * u + 4 * A * (β₂ - β₁) ^ 2 / β₁ * S := by
  have hsharp := source_38_sharp hβ₁ hβ hA hS hu hD0 hrev hbudget hpinsker
  have h4 : 0 ≤ A * (β₂ - β₁) ^ 2 / β₁ * S := by positivity
  have hkey : 4 * A * (β₂ - β₁) ^ 2 / β₁ * S = 4 * (A * (β₂ - β₁) ^ 2 / β₁ * S) := by
    ring
  rw [hkey]
  linarith

/-- **A conforming instance where the sharpened constant is attained and the source's is four
times too large.**  With `A = β₁ = S = 1`, `β₂ = 2` and `P_{β₁}(A) = 0`, the entropy budget is
`D = 1/2`, the generalised Pinsker inequality (3.2) holds with equality, the sharpened conclusion
reads `P_{β₂}(A) ≤ 1` and is an equality, while the source's right-hand side is `4`. -/
theorem source_38_gap_of_four :
    (2 * ((2 : ℝ) - 1) ^ 2 / (2 * 1) * 1 - 0) ^ 2
        = 2 * ((2 : ℝ) - 1) ^ 2 / (2 * 1) * 1
            * max 0 (2 * ((2 : ℝ) - 1) ^ 2 / (2 * 1) * 1) ∧
      (2 * ((2 : ℝ) - 1) ^ 2 / (2 * 1) * 1 : ℝ) = 1 ∧
      (4 * 1 * ((2 : ℝ) - 1) ^ 2 / 1 * 1 : ℝ) = 4 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- **The source's optimisation step with the sharp constant.**  Mirror of production's
`twoIntensity_arith` (which concludes `(2K + 8AK/β_c)/b`): with `b = √n`, `β_c ≤ 2β₁` and
`β_c - β₁ = 1/b`, the sharpened coefficient `A/β₁` gives `(2K + 2AK/β_c)/b`.  Hence the explicit
constant `C` of `exists_criticalVolumeTail_of_twoIntensityComparison` improves from
`2K + 8AK/β_c` to `2K + 2AK/β_c` once the sharpened comparison is used. -/
theorem twoIntensity_arith_sharp {n : ℕ} {bc β₁ K A b : ℝ}
    (hbc : 0 < bc) (hb1 : 0 < β₁) (hb : 0 < b) (hbsq : b * b = (n : ℝ))
    (hβ : bc ≤ 2 * β₁) (hK : 0 ≤ K) (hA : 0 ≤ A) (hdiff : bc - β₁ = 1 / b) :
    (2 / (n : ℝ) + A / β₁ * (bc - β₁) ^ 2) * (K * b)
      ≤ (2 * K + 2 * A * K / bc) / b := by
  have hn : (n : ℝ) = b * b := hbsq.symm
  rw [hn, hdiff]
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hA hK) (sub_nonneg.2 hβ)]

end Sharp
end LRP

/-! ### Axiom audit of the key exports -/

#print axioms LRP.Sharp.le_add_add_sqrt
#print axioms LRP.Sharp.le_two_mul_add_two_mul
#print axioms LRP.Sharp.attained
#print axioms LRP.Sharp.two_le_of_forall
#print axioms LRP.Sharp.two_le_of_forall_two
#print axioms LRP.Sharp.eight_sharp
#print axioms LRP.Sharp.source_38_attained
#print axioms LRP.Sharp.two_le_add_two_mul
#print axioms LRP.Sharp.two_le_add_eight_mul_of_sharp
#print axioms LRP.Sharp.source_38_sharp
#print axioms LRP.Sharp.source_38_of_source_constant
#print axioms LRP.Sharp.source_38_gap_of_four
#print axioms LRP.Sharp.twoIntensity_arith_sharp
