/-
Integrated from `.ultramath/smx9u3mr3/m4/src/I528M4/SharedError.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.Normalization

/-! # Shared restored/Riemann/rate errors and the corrected I.5.29 scale -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

@[expose] public section

open scoped BigOperators Topology
open Finset Filter

namespace PercLib.CriticalLRP.I528

/-- A common absolute error for every term of a finite sum gives the same
error, multiplied by the number of terms, for the sum. -/
theorem abs_sum_le_card_mul_of_forall {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) {C : ℝ} (_hC : 0 ≤ C) (hf : ∀ i ∈ s, |f i| ≤ C) :
    |∑ i ∈ s, f i| ≤ s.card * C := by
  calc
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ _i ∈ s, C := Finset.sum_le_sum hf
    _ = s.card * C := by simp

/-- **Shared I.5.29 leading-error assembly.**  Here `R i` is a complete
restored splitting summand (including its multiplicity), `A i` is the product
of the two cluster expectations and the unit-ball integral, and `c i` is its
third-factor degree.  The first hypothesis is exactly the restored-plus-
Riemann error at the source scale `r^(d+α) H`.  The second gives one common
bound for all signed leading terms.  The conclusion carries both the percolation
error and the multiplicative slope defect `δ`; no error is split or hidden
between different trinomial splittings.

The factor `r^(c i)` in the target is the necessary printed-statement
correction.  The common error scale is `r⁻¹ H`, exactly the scale in I.5.29. -/
theorem abs_rate_sum_sub_le_shared {ι : Type*} (s : Finset ι)
    {β α δ r H η B : ℝ} (d : ℕ) (hr : 0 < r) (hH : 0 < H)
    (hη : 0 ≤ η) (hB : 0 ≤ B) (c : ι → ℕ) (R A : ι → ℝ)
    (hR : ∀ i ∈ s, |R i - r ^ (((d + c i : ℕ) : ℝ)) * A i| ≤
      η * r ^ ((d : ℝ) + α) * H)
    (hA : ∀ i ∈ s, |r ^ (c i : ℝ) * A i| ≤ B * H) :
    |β * ((1 + δ) * r ^ (-(d : ℝ) - α - 1)) * (∑ i ∈ s, R i) -
        β * r ^ (-α - 1) * (∑ i ∈ s, r ^ (c i : ℝ) * A i)| ≤
      s.card * |β| * (|1 + δ| * η + r ^ (-α) * |δ| * B) * (r ^ (-1 : ℝ) * H) := by
  let j : ℝ := r ^ (-(d : ℝ) - α - 1)
  let q : ℝ := r ^ (-α - 1)
  let L : ι → ℝ := fun i => r ^ (c i : ℝ) * A i
  let E : ι → ℝ := fun i => R i - r ^ (((d + c i : ℕ) : ℝ)) * A i
  have hj : 0 ≤ j := Real.rpow_nonneg hr.le _
  have hq : 0 ≤ q := Real.rpow_nonneg hr.le _
  have hpow (i : ι) :
      r ^ (-(d : ℝ) - α - 1) * r ^ (((d + c i : ℕ) : ℝ)) =
        r ^ (-α - 1) * r ^ (c i : ℝ) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  have hlead (i : ι) : β * ((1 + δ) * j) *
        (r ^ (((d + c i : ℕ) : ℝ)) * A i) =
      (1 + δ) * (β * q * L i) := by
    dsimp [j, q, L]
    calc
      β * ((1 + δ) * r ^ (-(d : ℝ) - α - 1)) *
          (r ^ (((d + c i : ℕ) : ℝ)) * A i) =
        (1 + δ) * β * (r ^ (-(d : ℝ) - α - 1) *
          r ^ (((d + c i : ℕ) : ℝ))) * A i := by ring
      _ = (1 + δ) * (β * r ^ (-α - 1) * (r ^ (c i : ℝ) * A i)) := by
        rw [hpow i]
        ring
  have hsum : (∑ i ∈ s, R i) =
      (∑ i ∈ s, r ^ (((d + c i : ℕ) : ℝ)) * A i) + ∑ i ∈ s, E i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [E]
    ring
  have hdecomp :
      β * ((1 + δ) * j) * (∑ i ∈ s, R i) - β * q * (∑ i ∈ s, L i) =
        β * ((1 + δ) * j) * (∑ i ∈ s, E i) + δ * β * q * (∑ i ∈ s, L i) := by
    rw [hsum, mul_add]
    have hmain : β * ((1 + δ) * j) *
          (∑ i ∈ s, r ^ (((d + c i : ℕ) : ℝ)) * A i) =
        (1 + δ) * β * q * (∑ i ∈ s, L i) := by
      calc
        _ = ∑ i ∈ s, β * ((1 + δ) * j) *
            (r ^ (((d + c i : ℕ) : ℝ)) * A i) := Finset.mul_sum _ _ _
        _ = ∑ i ∈ s, (1 + δ) * β * q * L i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hlead i]
          ring
        _ = _ := (Finset.mul_sum _ _ _).symm
    rw [hmain]
    dsimp [j, q]
    ring
  have herr : |∑ i ∈ s, E i| ≤ s.card * (η * r ^ ((d : ℝ) + α) * H) := by
    apply abs_sum_le_card_mul_of_forall
    · have hpow0 : 0 ≤ r ^ ((d : ℝ) + α) := Real.rpow_nonneg hr.le _
      positivity
    · exact hR
  have hleadsum : |∑ i ∈ s, L i| ≤ s.card * (B * H) :=
    abs_sum_le_card_mul_of_forall s L (mul_nonneg hB hH.le) hA
  have hEj : j * (η * r ^ ((d : ℝ) + α) * H) = η * (r ^ (-1 : ℝ) * H) := by
    have hpowE : r ^ (-(d : ℝ) - α - 1) * r ^ ((d : ℝ) + α) =
        r ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    dsimp [j]
    calc
      r ^ (-(d : ℝ) - α - 1) * (η * r ^ ((d : ℝ) + α) * H) =
          η * (r ^ (-(d : ℝ) - α - 1) * r ^ ((d : ℝ) + α)) * H := by ring
      _ = η * (r ^ (-1 : ℝ) * H) := by rw [hpowE]; ring
  have hqE : q * H = r ^ (-α) * (r ^ (-1 : ℝ) * H) := by
    dsimp [q]
    rw [show (-α - 1 : ℝ) = -α + (-1 : ℝ) by ring, Real.rpow_add hr]
    ring
  change |β * ((1 + δ) * j) * (∑ i ∈ s, R i) - β * q * (∑ i ∈ s, L i)| ≤ _
  rw [hdecomp]
  calc
    |β * ((1 + δ) * j) * (∑ i ∈ s, E i) + δ * β * q * (∑ i ∈ s, L i)|
        ≤ |β * ((1 + δ) * j) * (∑ i ∈ s, E i)| +
          |δ * β * q * (∑ i ∈ s, L i)| := abs_add_le _ _
    _ = |β| * |1 + δ| * j * |∑ i ∈ s, E i| +
          |δ| * |β| * q * |∑ i ∈ s, L i| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg hj, abs_of_nonneg hq]
          ring
    _ ≤ |β| * |1 + δ| * j * (s.card * (η * r ^ ((d : ℝ) + α) * H)) +
          |δ| * |β| * q * (s.card * (B * H)) := by
          have hleft : 0 ≤ |β| * |1 + δ| * j := by positivity
          have hright : 0 ≤ |δ| * |β| * q := by positivity
          exact add_le_add (mul_le_mul_of_nonneg_left herr hleft)
            (mul_le_mul_of_nonneg_left hleadsum hright)
    _ = s.card * |β| * (|1 + δ| * η + r ^ (-α) * |δ| * B) *
          (r ^ (-1 : ℝ) * H) := by
          calc
            _ = |β| * |1 + δ| * (s.card : ℝ) *
                  (j * (η * r ^ ((d : ℝ) + α) * H)) +
                |δ| * |β| * (s.card : ℝ) * B * (q * H) := by ring
            _ = _ := by rw [hEj, hqE]; ring

/-- **Little-o form of the shared I.5.29 error.**  If the restored/Riemann
error and the logarithmic slope defect tend to zero, then the complete finite
splitting discrepancy, divided by the common source scale `r⁻¹ H`, tends to
zero.  This consumes predecessor errors only; it does not assert the missing
HD+ percolation estimates. -/
theorem tendsto_normalized_rate_sum_sub {ι : Type*} (s : Finset ι)
    {β α B : ℝ} (hα : 0 < α) (hB : 0 ≤ B)
    (δ η H : ℝ → ℝ) (c : ι → ℕ) (R A : ι → ℝ → ℝ) (d : ℕ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ r, 0 ≤ η r) (hH : ∀ r, 0 < r → 0 < H r)
    (hR : ∀ r, 0 < r → ∀ i ∈ s,
      |R i r - r ^ (((d + c i : ℕ) : ℝ)) * A i r| ≤
        η r * r ^ ((d : ℝ) + α) * H r)
    (hA : ∀ r, 0 < r → ∀ i ∈ s,
      |r ^ (c i : ℝ) * A i r| ≤ B * H r) :
    Tendsto (fun r =>
      (β * ((1 + δ r) * r ^ (-(d : ℝ) - α - 1)) * (∑ i ∈ s, R i r) -
          β * r ^ (-α - 1) * (∑ i ∈ s, r ^ (c i : ℝ) * A i r)) /
        (r ^ (-1 : ℝ) * H r)) atTop (𝓝 0) := by
  have hfactor : Tendsto (fun r =>
      |1 + δ r| * η r + r ^ (-α) * |δ r| * B) atTop (𝓝 0) := by
    have hone : Tendsto (fun r => 1 + δ r) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hδ
    have hfirst : Tendsto (fun r => |1 + δ r| * η r) atTop (𝓝 0) := by
      simpa using hone.abs.mul hη
    have hsecond : Tendsto (fun r => r ^ (-α) * |δ r| * B) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hα).mul hδ.abs).mul_const B
    simpa using hfirst.add hsecond
  have hmajor : Tendsto (fun r =>
      s.card * |β| * (|1 + δ r| * η r + r ^ (-α) * |δ r| * B)) atTop (𝓝 0) := by
    simpa using hfactor.const_mul (s.card * |β|)
  apply squeeze_zero_norm' _ hmajor
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hHr : 0 < H r := hH r hr
  have hE : 0 < r ^ (-1 : ℝ) * H r := mul_pos (Real.rpow_pos_of_pos hr _) hHr
  have hbound := abs_rate_sum_sub_le_shared s (β := β) (α := α) (δ := δ r)
    (r := r) (H := H r) (η := η r) (B := B) d hr hHr (hη0 r) hB c
    (fun i => R i r) (fun i => A i r) (hR r hr) (hA r hr)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hE]
  calc
    |β * ((1 + δ r) * r ^ (-(d : ℝ) - α - 1)) * (∑ i ∈ s, R i r) -
        β * r ^ (-α - 1) * (∑ i ∈ s, r ^ (c i : ℝ) * A i r)| /
          (r ^ (-1 : ℝ) * H r)
        ≤ (s.card * |β| * (|1 + δ r| * η r + r ^ (-α) * |δ r| * B) *
          (r ^ (-1 : ℝ) * H r)) / (r ^ (-1 : ℝ) * H r) :=
      div_le_div_of_nonneg_right hbound hE.le
    _ = s.card * |β| * (|1 + δ r| * η r + r ^ (-α) * |δ r| * B) := by
      field_simp

end PercLib.CriticalLRP.I528

#print axioms PercLib.CriticalLRP.I528.abs_sum_le_card_mul_of_forall
#print axioms PercLib.CriticalLRP.I528.abs_rate_sum_sub_le_shared
#print axioms PercLib.CriticalLRP.I528.tendsto_normalized_rate_sum_sub
