/- Layer-cake step: an exponential tail bound gives the source's factorial moment bound. -/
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

namespace LinMoment

/-- `∫ t^{n-1} e^{-t/C} = C^n (n-1)!` on `(0,∞)`. -/
theorem integral_rpow_mul_exp_neg_div {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ ((n : ℝ) - 1) * Real.exp (-(t / C))
      = C ^ n * ((n - 1).factorial : ℝ) := by
  have hb : (0 : ℝ) < 1 / C := by positivity
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ)) (r := 1 / C)
    (by exact_mod_cast hn) hb
  have hrw : ∀ t : ℝ, Real.exp (-(t / C)) = Real.exp (-((1 / C) * t)) := by
    intro t; congr 1; ring
  simp_rw [hrw, h]
  have hC' : (1 / (1 / C)) = C := by field_simp
  rw [hC', Real.rpow_natCast]
  congr 1
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    have h1 : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel hn
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) h1
  rw [← hcast, Real.Gamma_nat_eq_factorial]

/-- **Exponential tail ⇒ factorial moments.**  If `Y ≥ 0` has tail
`μ {Y > t} ≤ A e^{-t/C}`, then `∫⁻ Y^n ≤ A C^n n!` for every `n ≥ 1`. -/
theorem lintegral_pow_le_of_exp_tail
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {Y : α → ℝ}
    (hY : 0 ≤ᵐ[μ] Y) (hYm : AEMeasurable Y μ) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 < C)
    (htail : ∀ t : ℝ, 0 < t → μ {a : α | t < Y a} ≤
      ENNReal.ofReal (A * Real.exp (-(t / C))))
    {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ a, ENNReal.ofReal ((Y a) ^ n) ∂μ ≤
      ENNReal.ofReal (A * C ^ n * (n.factorial : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hbase : ∫⁻ a, ENNReal.ofReal ((Y a) ^ n) ∂μ
      = ENNReal.ofReal (n : ℝ) *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          μ {a : α | t < Y a} * ENNReal.ofReal (t ^ ((n : ℝ) - 1)) := by
    have h₁ : ∫⁻ a, ENNReal.ofReal ((Y a) ^ n) ∂μ
        = ∫⁻ a, ENNReal.ofReal (Y a ^ (n : ℝ)) ∂μ := by
      simp_rw [Real.rpow_natCast]
    rw [h₁]
    exact lintegral_rpow_eq_lintegral_meas_lt_mul μ hY hYm hnpos
  rw [hbase]
  have hmono : ∫⁻ t in Set.Ioi (0 : ℝ), μ {a : α | t < Y a} * ENNReal.ofReal (t ^ ((n : ℝ) - 1))
      ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (A * Real.exp (-(t / C))) * ENNReal.ofReal (t ^ ((n : ℝ) - 1)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_le_mul_left (htail t ht) _
  refine (mul_le_mul_right hmono _).trans ?_
  -- identify the dominating `∫⁻` with a Bochner integral
  have hInt : IntegrableOn (fun t : ℝ => A * Real.exp (-(t / C)) * t ^ ((n : ℝ) - 1))
      (Set.Ioi 0) := by
    have hraw := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (n : ℝ) - 1)
      (b := 1 / C) (by linarith) one_pos (by positivity : (0:ℝ) < 1 / C)
    refine Integrable.congr (hraw.const_mul A) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.rpow_one]
    ring_nf
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun t : ℝ => A * Real.exp (-(t / C)) * t ^ ((n : ℝ) - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (mul_nonneg hA (Real.exp_nonneg _)) (Real.rpow_nonneg ht.le _)
  have hcomp : ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (A * Real.exp (-(t / C))) * ENNReal.ofReal (t ^ ((n : ℝ) - 1))
      = ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), A * Real.exp (-(t / C)) * t ^ ((n : ℝ) - 1)) := by
    have hpt : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ENNReal.ofReal (A * Real.exp (-(t / C))) * ENNReal.ofReal (t ^ ((n : ℝ) - 1))
          = ENNReal.ofReal (A * Real.exp (-(t / C)) * t ^ ((n : ℝ) - 1)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← ENNReal.ofReal_mul (mul_nonneg hA (Real.exp_nonneg _))]
    rw [lintegral_congr_ae hpt,
      ← ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Set.Ioi (0 : ℝ))) hInt hnn]
  rw [hcomp]
  have hval : ∫ t in Set.Ioi (0 : ℝ), A * Real.exp (-(t / C)) * t ^ ((n : ℝ) - 1)
      = A * (C ^ n * ((n - 1).factorial : ℝ)) := by
    rw [show (fun t : ℝ => A * Real.exp (-(t / C)) * t ^ ((n : ℝ) - 1))
      = (fun t : ℝ => A * (t ^ ((n : ℝ) - 1) * Real.exp (-(t / C)))) from by
        funext t; ring]
    rw [integral_const_mul, integral_rpow_mul_exp_neg_div hC hn]
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hval, hfac, ← ENNReal.ofReal_mul (by positivity)]
  have : (n : ℝ) * (A * (C ^ n * ((n - 1).factorial : ℝ)))
      = A * C ^ n * ((n : ℝ) * ((n - 1).factorial : ℝ)) := by ring
  rw [this]

/-- **Converse Markov interface: factorial moments control the tail.**  If the `n`-th moment is at
most `C^n n!` then `μ {Y ≥ t} ≤ C^n n! / t^n`; the consumer chooses `n` (this is the standard way an
all-order moment bound is turned into a tail bound, e.g. for tightness). -/
theorem meas_ge_le_of_lintegral_pow
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {Y : α → ℝ}
    (hY : 0 ≤ᵐ[μ] Y) (hYm : AEMeasurable Y μ) {C t : ℝ} (ht : 0 < t) {n : ℕ}
    (hn : 1 ≤ n)
    (h : ∫⁻ a, ENNReal.ofReal ((Y a) ^ n) ∂μ
      ≤ ENNReal.ofReal (C ^ n * (n.factorial : ℝ))) :
    μ {a : α | t ≤ Y a}
      ≤ ENNReal.ofReal (C ^ n * (n.factorial : ℝ) / t ^ n) := by
  have hpow : (0 : ℝ) < t ^ n := pow_pos ht n
  have hmeas : AEMeasurable (fun a : α => ENNReal.ofReal ((Y a) ^ n)) μ :=
    (hYm.pow_const n).ennreal_ofReal
  have hset : μ {a : α | t ≤ Y a}
      = μ {a : α | ENNReal.ofReal (t ^ n) ≤ ENNReal.ofReal ((Y a) ^ n)} := by
    apply measure_congr
    filter_upwards [hY] with a ha
    rw [ENNReal.ofReal_le_ofReal_iff (pow_nonneg ha n),
      pow_le_pow_iff_left₀ ht.le ha (by omega : n ≠ 0)]
  have hmarkov : ENNReal.ofReal (t ^ n) *
      μ {a : α | ENNReal.ofReal (t ^ n) ≤ ENNReal.ofReal ((Y a) ^ n)}
      ≤ ∫⁻ a, ENNReal.ofReal ((Y a) ^ n) ∂μ :=
    mul_meas_ge_le_lintegral₀ hmeas _
  rw [← hset] at hmarkov
  have hne0 : ENNReal.ofReal (t ^ n) ≠ 0 := (ENNReal.ofReal_pos.mpr hpow).ne'
  have hnetop : ENNReal.ofReal (t ^ n) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul : μ {a : α | t ≤ Y a} * ENNReal.ofReal (t ^ n)
      ≤ ENNReal.ofReal (C ^ n * (n.factorial : ℝ)) := by
    rw [mul_comm]
    exact hmarkov.trans h
  have hthis := (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop)).mpr hmul
  calc μ {a : α | t ≤ Y a}
      ≤ ENNReal.ofReal (C ^ n * (n.factorial : ℝ)) / ENNReal.ofReal (t ^ n) := hthis
    _ = ENNReal.ofReal (C ^ n * (n.factorial : ℝ) / t ^ n) :=
        (ENNReal.ofReal_div_of_pos (x := C ^ n * (n.factorial : ℝ)) hpow).symm

end LinMoment

#print axioms LinMoment.lintegral_pow_le_of_exp_tail
#print axioms LinMoment.meas_ge_le_of_lintegral_pow
