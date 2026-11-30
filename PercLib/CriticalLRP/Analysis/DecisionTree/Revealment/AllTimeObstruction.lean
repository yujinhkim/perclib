/-
# The summability obstruction in the all-time form of the bridge

`LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_tsum_nextWeight` sums the per-depth bridge
over all `n : ℕ` and therefore
carries the hypothesis

`Summable (fun n => ∑ y, pMass T J hJ β n y * nextWeight T g y)`

on the *real* weight series.  This file records why the hypothesis cannot be dropped: the step
`ofReal (∑' n, a n) = ∑' n, ofReal (a n)` is false for a non-summable real family `a`, because
`tsum` of a non-summable family in `ℝ` is defined to be `0`, while the `ℝ≥0∞` side may be `⊤`.

Compile in the production checkout with
`lake env lean -DwarningAsError=true -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true`.
-/
module

public import Mathlib

/-! # Real summability is necessary for the all-time `ofReal` conversion -/

set_option linter.hashCommand false

@[expose] public section

open Filter Topology
open scoped ENNReal

/-- The constant family `1` is not summable over `ℕ` in `ℝ`. -/
theorem not_summable_one_nat : ¬ Summable (fun _ : ℕ => (1 : ℝ)) := by
  intro h
  have h0 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := h.tendsto_atTop_zero
  exact one_ne_zero (tendsto_nhds_unique h0 tendsto_const_nhds).symm

/-- `tsum` of that non-summable family is `0` by definition. -/
theorem tsum_one_nat : (∑' _ : ℕ, (1 : ℝ)) = 0 :=
  tsum_eq_zero_of_not_summable not_summable_one_nat

/-- So `ENNReal.ofReal` of it is `0`. -/
theorem ofReal_tsum_one_nat : ENNReal.ofReal (∑' _ : ℕ, (1 : ℝ)) = (0 : ℝ≥0∞) := by
  rw [tsum_one_nat]
  simp

/-- But the same constant family in `ℝ≥0∞` has `tsum` equal to `⊤`. -/
theorem tsum_one_nat_enorm : (∑' _ : ℕ, ENNReal.ofReal (1 : ℝ)) = ⊤ := by
  simp

/-- Hence `ofReal` does not commute with `tsum` over `ℕ` without a summability hypothesis: the
unconditional form of the all-time bridge would assert `0 = ⊤`. -/
theorem ofReal_tsum_ne_tsum_ofReal :
    ENNReal.ofReal (∑' _ : ℕ, (1 : ℝ)) ≠ (∑' _ : ℕ, ENNReal.ofReal (1 : ℝ)) := by
  rw [ofReal_tsum_one_nat, tsum_one_nat_enorm]
  exact ENNReal.zero_ne_top

#print axioms not_summable_one_nat
#print axioms tsum_one_nat
#print axioms ofReal_tsum_one_nat
#print axioms tsum_one_nat_enorm
#print axioms ofReal_tsum_ne_tsum_ofReal

end
