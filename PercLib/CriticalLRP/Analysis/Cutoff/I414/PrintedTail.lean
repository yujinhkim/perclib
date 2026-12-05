/-
The literal single-cluster tail in Corollary I.4.14 of arXiv:2508.18807v1.

The production Capstone proves the weaker prefactor `sqrt (2*m/n)`.  Here the
same tree-graph moment inequality is optimized without discarding a factor of
`sqrt m`, yielding the printed prefactor `sqrt 2*m/n` for every positive `n`.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase1.Capstone

/-!
# The literal all-natural tail bound used in Corollary I.4.14.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal
open PercLib.CriticalLRP PercLib.CriticalLRP.Percolation
open PercLib.CriticalLRP.Orchestration

namespace CriticalLRPI414Printed

open CaseOneTail

/-- Order one already gives the printed scale bound when `u ≤ 1`. -/
theorem printed_scale_one {u : ℝ} (hu1 : u ≤ 1) :
    (oddDFact 1 : ℝ) / u ^ (1 - 1) ≤
      Real.sqrt 2 * Real.exp (-(u / 4)) := by
  simp only [oddDFact_one, Nat.cast_one, Nat.sub_self, pow_zero, div_one]
  calc
    (1 : ℝ) ≤ Real.sqrt 2 * Real.exp (-(1 / 4)) :=
      one_le_sqrt_two_mul_exp_neg_quarter
    _ ≤ Real.sqrt 2 * Real.exp (-(u / 4)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (by linarith)

/-- The logarithmic comparison used for order two. -/
theorem printed_scale_two_of_log {u : ℝ} (hu0 : 0 < u)
    (hlog : u / 4 ≤ Real.log (u * Real.sqrt 2)) :
    (oddDFact 2 : ℝ) / u ^ (2 - 1) ≤
      Real.sqrt 2 * Real.exp (-(u / 4)) := by
  have hbase : 0 < u * Real.sqrt 2 := by positivity
  have hexp : Real.exp (u / 4) ≤ u * Real.sqrt 2 :=
    (Real.le_log_iff_exp_le hbase).mp hlog
  simp only [oddDFact_two, Nat.cast_one, Nat.reduceSub, pow_one]
  rw [div_le_iff₀ hu0]
  calc
    (1 : ℝ) = Real.exp (u / 4) * Real.exp (-(u / 4)) := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ ≤ (u * Real.sqrt 2) * Real.exp (-(u / 4)) :=
      mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    _ = Real.sqrt 2 * Real.exp (-(u / 4)) * u := by ring

/-- On `[1,2]`, use `log u ≥ 1 - 1/u`. -/
theorem printed_scale_two_left {u : ℝ} (h1 : 1 ≤ u) (h2 : u ≤ 2) :
    (oddDFact 2 : ℝ) / u ^ (2 - 1) ≤
      Real.sqrt 2 * Real.exp (-(u / 4)) := by
  have hu0 : 0 < u := by linarith
  apply printed_scale_two_of_log hu0
  rw [Real.log_mul hu0.ne' (by positivity), Real.log_sqrt (by norm_num)]
  have hlog : 1 - u⁻¹ ≤ Real.log u := Real.one_sub_inv_le_log_of_pos hu0
  have htwo := Real.log_two_gt_d9
  have hprod : (u - 1) * (u - 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hinv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
  nlinarith

/-- On `[2,4]`, use `log u ≥ log 2 + 1 - 2/u`. -/
theorem printed_scale_two_middle {u : ℝ} (h2 : 2 ≤ u) (h4 : u ≤ 4) :
    (oddDFact 2 : ℝ) / u ^ (2 - 1) ≤
      Real.sqrt 2 * Real.exp (-(u / 4)) := by
  have hu0 : 0 < u := by linarith
  apply printed_scale_two_of_log hu0
  rw [Real.log_mul hu0.ne' (by positivity), Real.log_sqrt (by norm_num)]
  have hlog0 := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < u / 2)
  have hinv : (u / 2)⁻¹ = 2 * u⁻¹ := by field_simp
  have hsplit : Real.log u = Real.log 2 + Real.log (u / 2) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    field_simp
  rw [hinv] at hlog0
  have htwo := Real.log_two_gt_d9
  have hprod : (u - 2) * (u - 4) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have huinv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
  nlinarith

/-- On `[4,6]`, use `log u ≥ log 4 + 1 - 4/u`. -/
theorem printed_scale_two_right {u : ℝ} (h4 : 4 ≤ u) (h6 : u ≤ 6) :
    (oddDFact 2 : ℝ) / u ^ (2 - 1) ≤
      Real.sqrt 2 * Real.exp (-(u / 4)) := by
  have hu0 : 0 < u := by linarith
  apply printed_scale_two_of_log hu0
  rw [Real.log_mul hu0.ne' (by positivity), Real.log_sqrt (by norm_num)]
  have hlog0 := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < u / 4)
  have hinv : (u / 4)⁻¹ = 4 * u⁻¹ := by field_simp
  have hsplit : Real.log u = Real.log 4 + Real.log (u / 4) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    field_simp
  rw [hinv] at hlog0
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [hlog4] at hsplit
  have htwo := Real.log_two_gt_d9
  have hprod : (u - 4) * (u - 6) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have huinv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
  nlinarith

/-- Order two gives the printed scale bound throughout `[1,6]`. -/
theorem printed_scale_two {u : ℝ} (h1 : 1 ≤ u) (h6 : u ≤ 6) :
    (oddDFact 2 : ℝ) / u ^ (2 - 1) ≤
      Real.sqrt 2 * Real.exp (-(u / 4)) := by
  by_cases h2 : u ≤ 2
  · exact printed_scale_two_left h1 h2
  · by_cases h4 : u ≤ 4
    · exact printed_scale_two_middle (by linarith) h4
    · exact printed_scale_two_right (by linarith) h6


/-- Order five gives the printed scale bound throughout `[6,16]`. -/
theorem printed_scale_five {u : ℝ} (h6 : 6 ≤ u) (h16 : u ≤ 16) :
    (oddDFact 5 : ℝ) / u ^ (5 - 1) ≤
      Real.sqrt 2 * Real.exp (-(u / 4)) := by
  have hu0 : 0 < u := by linarith
  have hbase : 0 < u ^ 4 * Real.sqrt 2 := by positivity
  have hlog : Real.log 105 + u / 4 ≤ Real.log (u ^ 4 * Real.sqrt 2) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_sqrt (by norm_num)]
    push_cast
    have h6' : (1.7 : ℝ) ≤ Real.log 6 := log_six_ge
    have hlow : Real.log 6 + (1 - 6 * u⁻¹) ≤ Real.log u := by
      have h0 : 1 - (u / 6)⁻¹ ≤ Real.log (u / 6) :=
        Real.one_sub_inv_le_log_of_pos (by positivity)
      have hinv : (u / 6)⁻¹ = 6 * u⁻¹ := by field_simp
      have hsplit : Real.log u = Real.log 6 + Real.log (u / 6) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        congr 1
        field_simp
      rw [hinv] at h0
      linarith [h0, hsplit]
    have h105 : Real.log 105 ≤ 5 := log_105_le
    have hprod : (u - 6) * (u - 16) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hquad : u / 4 + 24 * u⁻¹ ≤ 11 / 2 := by
      have hrw : u / 4 + 24 * u⁻¹ = (u ^ 2 + 96) / (4 * u) := by
        field_simp
        ring
      rw [hrw, div_le_iff₀ (by positivity)]
      nlinarith [hprod]
    have h2 := Real.log_two_gt_d9
    linarith [hlow, h105, hquad, h6', h2]
  have hexp : 105 * Real.exp (u / 4) ≤ u ^ 4 * Real.sqrt 2 := by
    rw [← Real.log_le_log_iff (by positivity) hbase] at *
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    linarith [hlog]
  simp only [oddDFact_five, Nat.cast_ofNat, Nat.reduceSub]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < u ^ 4)]
  calc
    (105 : ℝ) = (105 * Real.exp (u / 4)) * Real.exp (-(u / 4)) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ (u ^ 4 * Real.sqrt 2) * Real.exp (-(u / 4)) :=
      mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    _ = Real.sqrt 2 * Real.exp (-(u / 4)) * u ^ 4 := by ring

/-- The sharper double-factorial bound, with `q!` improved to `(q-1)!`. -/
theorem oddDFact_le_two_pow_mul_factorial_pred (q : ℕ) :
    oddDFact q ≤ 2 ^ (q - 1) * Nat.factorial (q - 1) := by
  have step : (∏ i ∈ Finset.range (q - 1), (2 * i + 2)) =
      2 ^ (q - 1) * Nat.factorial (q - 1) := by
    have hstep : (∏ i ∈ Finset.range (q - 1), (2 * i + 2)) =
        ∏ i ∈ Finset.range (q - 1), (2 * (i + 1)) :=
      Finset.prod_congr rfl fun i _ => by ring
    rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Finset.prod_range_add_one_eq_factorial]
  rw [oddDFact]
  calc
    (∏ i ∈ Finset.range (q - 1), (2 * i + 1))
        ≤ ∏ i ∈ Finset.range (q - 1), (2 * i + 2) :=
      Finset.prod_le_prod (fun i _ => by omega)
    _ = 2 ^ (q - 1) * Nat.factorial (q - 1) := step

/-- Algebraic form of the sharper factorial estimate at order `q = k+1`. -/
theorem printed_pow_identity {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : 0 < u) :
    (2 : ℝ) ^ k * (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) / u ^ k =
      Real.exp 1 * Real.sqrt k * (2 * (k : ℝ) / (Real.exp 1 * u)) ^ k := by
  have hE : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hkE : ((k : ℝ) / Real.exp 1) ^ k = (k : ℝ) ^ k / (Real.exp 1) ^ k := by
    rw [div_pow]
  have h2ku : (2 * (k : ℝ) / (Real.exp 1 * u)) ^ k =
      (2 * (k : ℝ)) ^ k / (Real.exp 1 * u) ^ k := by
    rw [div_pow]
  have h2kmul : (2 * (k : ℝ)) ^ k = 2 ^ k * (k : ℝ) ^ k := by rw [mul_pow]
  have hEumul : (Real.exp 1 * u) ^ k = (Real.exp 1) ^ k * u ^ k := by rw [mul_pow]
  rw [hkE, h2ku, h2kmul, hEumul]
  have hEk : (Real.exp 1) ^ k ≠ 0 := pow_ne_zero _ hE.ne'
  have huk : u ^ k ≠ 0 := pow_ne_zero _ hu.ne'
  field_simp


/-- Large-`u` scale estimate at order `⌊u/2⌋ + 1`. -/
theorem printed_scale_floor {u : ℝ} (hu : 16 ≤ u) :
    (oddDFact (⌊u / 2⌋₊ + 1) : ℝ) / u ^ ⌊u / 2⌋₊ ≤
      Real.sqrt 2 * Real.exp (-(u / 4)) := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hE : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  set k : ℕ := ⌊u / 2⌋₊ with hkdef
  have hk1 : 1 ≤ k := by
    rw [hkdef]
    exact Nat.floor_pos.mpr (by linarith)
  have hkle : (k : ℝ) ≤ u / 2 := by
    rw [hkdef]
    exact Nat.floor_le (by linarith)
  have hkge : u / 2 - 1 < (k : ℝ) := by
    have h : u / 2 - 1 < ((⌊u / 2⌋₊ : ℕ) : ℝ) := by
      have h' := Nat.lt_floor_add_one (u / 2)
      linarith
    simpa [hkdef] using h
  have hstep : (oddDFact (k + 1) : ℝ) / u ^ k ≤
      Real.exp 1 * Real.sqrt k * (2 * (k : ℝ) / (Real.exp 1 * u)) ^ k := by
    have hD : (oddDFact (k + 1) : ℝ) ≤
        (2 : ℝ) ^ k * (Nat.factorial k : ℝ) := by
      have h := oddDFact_le_two_pow_mul_factorial_pred (k + 1)
      simp only [Nat.add_sub_cancel] at h
      exact_mod_cast h
    have hF : (Nat.factorial k : ℝ) ≤
        Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k :=
      factorial_le_exp_mul_sqrt_mul hk1
    have hupos : (0 : ℝ) < u ^ k := pow_pos hu0 k
    rw [← printed_pow_identity hk1 hu0]
    rw [div_le_div_iff_of_pos_right hupos]
    exact le_trans hD (mul_le_mul_of_nonneg_left hF (by positivity))
  have hbase : 2 * (k : ℝ) / (Real.exp 1 * u) ≤ 1 / Real.exp 1 := by
    rw [div_le_div_iff₀ (by positivity) hE]
    nlinarith [hkle, hE]
  have hpow : (2 * (k : ℝ) / (Real.exp 1 * u)) ^ k ≤
      (1 / Real.exp 1) ^ k :=
    pow_le_pow_left₀ (by positivity) hbase k
  have hexpq : (1 / Real.exp 1) ^ k = Real.exp (-(k : ℝ)) := by
    rw [div_pow, one_pow, one_div, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
  have hsqrt : Real.sqrt k ≤ Real.sqrt (u / 2) := Real.sqrt_le_sqrt hkle
  have hdecay : Real.exp (-(k : ℝ)) ≤ Real.exp (1 - u / 2) := by
    rw [Real.exp_le_exp]
    linarith
  have hb1 : Real.exp 1 * Real.sqrt k * (2 * (k : ℝ) / (Real.exp 1 * u)) ^ k ≤
      Real.exp 1 * Real.sqrt (u / 2) * Real.exp (1 - u / 2) := by
    calc
      Real.exp 1 * Real.sqrt k * (2 * (k : ℝ) / (Real.exp 1 * u)) ^ k
          ≤ Real.exp 1 * Real.sqrt k * Real.exp (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_trans hpow hexpq.le) (by positivity)
      _ ≤ Real.exp 1 * Real.sqrt (u / 2) * Real.exp (1 - u / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by positivity)) hdecay
          (Real.exp_pos _).le (by positivity)
  have hval : Real.exp 1 * Real.sqrt (u / 2) * Real.exp (1 - u / 2) =
      Real.exp 2 * Real.sqrt (u / 2) * Real.exp (-(u / 2)) := by
    have h1 : Real.exp (1 - u / 2) = Real.exp 1 * Real.exp (-(u / 2)) := by
      rw [sub_eq_add_neg, ← Real.exp_add]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [h1, h2]
    ring
  have hleft : (Real.exp 2 * Real.sqrt (u / 2) * Real.exp (-(u / 2))) ^ 2 =
      Real.exp 4 * (u / 2) * Real.exp (-u) := by
    have h1 : (Real.exp 2) ^ 2 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h2 : (Real.sqrt (u / 2)) ^ 2 = u / 2 := Real.sq_sqrt (by positivity)
    have h3 : (Real.exp (-(u / 2))) ^ 2 = Real.exp (-u) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc
      (Real.exp 2 * Real.sqrt (u / 2) * Real.exp (-(u / 2))) ^ 2 =
          (Real.exp 2) ^ 2 * (Real.sqrt (u / 2)) ^ 2 *
            (Real.exp (-(u / 2))) ^ 2 := by rw [mul_pow, mul_pow]
      _ = Real.exp 4 * (u / 2) * Real.exp (-u) := by rw [h1, h2, h3]
  have hright : (Real.sqrt 2 * Real.exp (-(u / 4))) ^ 2 =
      2 * Real.exp (-(u / 2)) := by
    have h1 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2 : (Real.exp (-(u / 4))) ^ 2 = Real.exp (-(u / 2)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [mul_pow, h1, h2]
  have hkey : Real.exp 4 * u ≤ 4 * Real.exp (u / 2) := by
    have h0 : Real.exp 2 * u ≤ 4 * Real.exp (u / 4) := exp_sq_mul_le hu
    have he : Real.exp 2 ≤ Real.exp (u / 4) := Real.exp_le_exp.mpr (by linarith)
    have hprod : Real.exp 2 * (Real.exp 2 * u) ≤
        Real.exp (u / 4) * (4 * Real.exp (u / 4)) :=
      mul_le_mul he h0 (by positivity) (by positivity)
    have he4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
      rw [← Real.exp_add]
      norm_num
    have heu : Real.exp (u / 4) * Real.exp (u / 4) = Real.exp (u / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp 4 * u = Real.exp 2 * (Real.exp 2 * u) := by rw [he4]; ring
      _ ≤ Real.exp (u / 4) * (4 * Real.exp (u / 4)) := hprod
      _ = 4 * (Real.exp (u / 4) * Real.exp (u / 4)) := by ring
      _ = 4 * Real.exp (u / 2) := by rw [heu]
  have hfin : (Real.exp 2 * Real.sqrt (u / 2) * Real.exp (-(u / 2))) ^ 2 ≤
      (Real.sqrt 2 * Real.exp (-(u / 4))) ^ 2 := by
    rw [hleft, hright]
    have hmul := mul_le_mul_of_nonneg_right hkey (Real.exp_pos (-u)).le
    calc
      Real.exp 4 * (u / 2) * Real.exp (-u) =
          (Real.exp 4 * u * Real.exp (-u)) / 2 := by ring
      _ ≤ (4 * Real.exp (u / 2) * Real.exp (-u)) / 2 :=
        div_le_div_of_nonneg_right hmul (by norm_num)
      _ = 2 * Real.exp (-(u / 2)) := by
        have he : Real.exp (u / 2) * Real.exp (-u) = Real.exp (-(u / 2)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          (4 * Real.exp (u / 2) * Real.exp (-u)) / 2 =
              2 * (Real.exp (u / 2) * Real.exp (-u)) := by ring
          _ = 2 * Real.exp (-(u / 2)) := by rw [he]
  have hsq : (Real.exp 1 * Real.sqrt k *
        (2 * (k : ℝ) / (Real.exp 1 * u)) ^ k) ^ 2 ≤
      (Real.sqrt 2 * Real.exp (-(u / 4))) ^ 2 := by
    calc
      (Real.exp 1 * Real.sqrt k * (2 * (k : ℝ) / (Real.exp 1 * u)) ^ k) ^ 2
          ≤ (Real.exp 1 * Real.sqrt (u / 2) * Real.exp (1 - u / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hb1 2
      _ = (Real.exp 2 * Real.sqrt (u / 2) * Real.exp (-(u / 2))) ^ 2 := by rw [hval]
      _ ≤ (Real.sqrt 2 * Real.exp (-(u / 4))) ^ 2 := hfin
  have hnonneg1 : (0 : ℝ) ≤ Real.exp 1 * Real.sqrt k *
      (2 * (k : ℝ) / (Real.exp 1 * u)) ^ k := by positivity
  have hnonneg2 : (0 : ℝ) ≤ Real.sqrt 2 * Real.exp (-(u / 4)) := by positivity
  calc
    (oddDFact (k + 1) : ℝ) / u ^ k
        ≤ Real.exp 1 * Real.sqrt k * (2 * (k : ℝ) / (Real.exp 1 * u)) ^ k := hstep
    _ ≤ Real.sqrt 2 * Real.exp (-(u / 4)) :=
      (pow_le_pow_iff_left₀ hnonneg1 hnonneg2 (by norm_num : (2 : ℕ) ≠ 0)).mp hsq


/-- At every positive scale, some moment order satisfies the printed scale estimate. -/
theorem printed_exists_scale {u : ℝ} :
    ∃ q : ℕ, 1 ≤ q ∧ (oddDFact q : ℝ) / u ^ (q - 1) ≤
      Real.sqrt 2 * Real.exp (-(u / 4)) := by
  by_cases hu1 : u ≤ 1
  · exact ⟨1, le_rfl, printed_scale_one hu1⟩
  · have hu1' : 1 ≤ u := by linarith
    by_cases hu6 : u ≤ 6
    · exact ⟨2, by norm_num, printed_scale_two hu1' hu6⟩
    · have hu6' : 6 ≤ u := by linarith
      by_cases hu16 : u ≤ 16
      · exact ⟨5, by norm_num, printed_scale_five hu6' hu16⟩
      · refine ⟨⌊u / 2⌋₊ + 1, by omega, ?_⟩
        simpa only [Nat.add_sub_cancel] using printed_scale_floor (by linarith : 16 ≤ u)

/-- The order-`q` moment bound, factored with the printed prefactor `m/n`. -/
theorem printed_markov_eq {m n u : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hu : u = n / m ^ 2) {q : ℕ} (hq : 1 ≤ q) :
    (oddDFact q : ℝ) * m ^ (2 * q - 1) / n ^ q =
      (m / n) * ((oddDFact q : ℝ) / u ^ (q - 1)) := by
  have hu0 : 0 < u := by rw [hu]; positivity
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  have hnm : n = u * m ^ 2 := by
    rw [hu]
    field_simp
  rw [hnm, mul_pow, show (m ^ 2) ^ (k + 1) = m ^ (2 * (k + 1)) by rw [← pow_mul]]
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, pow_succ]
  field_simp
  simp only [Nat.succ_sub_one]
  ring

/-- The printed right-hand side has the same factored form. -/
theorem printed_tail_rhs_eq {m n u : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hu : u = n / m ^ 2) :
    (Real.sqrt 2 * m / n) * Real.exp (-(n / (4 * m ^ 2))) =
      (m / n) * (Real.sqrt 2 * Real.exp (-(u / 4))) := by
  have h2 : n / (4 * m ^ 2) = u / 4 := by
    rw [hu]
    field_simp
  rw [h2]
  ring

/-- The scale estimate bounds the order-`q` Markov quantity by the literal tail. -/
theorem printed_markov_quantity_le {m n u : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hu : u = n / m ^ 2) {q : ℕ} (hq : 1 ≤ q)
    (hscale : (oddDFact q : ℝ) / u ^ (q - 1) ≤
      Real.sqrt 2 * Real.exp (-(u / 4))) :
    (oddDFact q : ℝ) * m ^ (2 * q - 1) / n ^ q ≤
      (Real.sqrt 2 * m / n) * Real.exp (-(n / (4 * m ^ 2))) := by
  rw [printed_markov_eq hm hn hu hq, printed_tail_rhs_eq hm hn hu]
  exact mul_le_mul_of_nonneg_left hscale (by positivity)

/-- **Literal printed tail, for every `n ≥ 1`**, at the actual source cutoff law.
There is no restriction `n ≤ E|K|`. -/
theorem cutLaw_printed_tail (M : SourceModelData) (r : ℝ)
    (h1 : M.cutMoment 1 r ≠ ⊤) {n : ℕ} (hn : 1 ≤ n) :
    (M.cutLaw r) {ω : Config M.V | (n : ℝ≥0∞) ≤ clusterVol ω (0 : M.V)} ≤
      ENNReal.ofReal ((Real.sqrt 2 * (M.cutMoment 1 r).toReal / n) *
        Real.exp (-((n : ℝ) / (4 * (M.cutMoment 1 r).toReal ^ 2)))) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ (M.cutMoment 1 r).toReal :=
    SourceModelData.one_le_cutMoment_one_toReal M r h1
  have hmpos : 0 < (M.cutMoment 1 r).toReal := by linarith
  obtain ⟨q, hq, hscale⟩ := printed_exists_scale
    (u := (n : ℝ) / (M.cutMoment 1 r).toReal ^ 2)
  refine le_trans (cutLaw_tail_le_markov M r h1 hq hn) (ENNReal.ofReal_le_ofReal ?_)
  exact printed_markov_quantity_le hmpos hnpos rfl hq hscale

end CriticalLRPI414Printed

set_option linter.hashCommand false

#print axioms CriticalLRPI414Printed.printed_scale_one
#print axioms CriticalLRPI414Printed.printed_scale_two_of_log
#print axioms CriticalLRPI414Printed.printed_scale_two_left
#print axioms CriticalLRPI414Printed.printed_scale_two_middle
#print axioms CriticalLRPI414Printed.printed_scale_two_right
#print axioms CriticalLRPI414Printed.printed_scale_two
#print axioms CriticalLRPI414Printed.printed_scale_five
#print axioms CriticalLRPI414Printed.oddDFact_le_two_pow_mul_factorial_pred
#print axioms CriticalLRPI414Printed.printed_pow_identity
#print axioms CriticalLRPI414Printed.printed_scale_floor
#print axioms CriticalLRPI414Printed.printed_exists_scale
#print axioms CriticalLRPI414Printed.printed_markov_eq
#print axioms CriticalLRPI414Printed.printed_tail_rhs_eq
#print axioms CriticalLRPI414Printed.printed_markov_quantity_le
#print axioms CriticalLRPI414Printed.cutLaw_printed_tail
