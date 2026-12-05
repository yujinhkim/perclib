module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I527.Conditional.Assembly
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I527.Conditional.Defs

/-! # Algebraic normalization lemmas for Lemma I.5.27 -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

@[expose] public section

open scoped ENNReal NNReal BigOperators Topology
open MeasureTheory Filter

namespace PercLib.CriticalLRP.I527

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I59
open PercLib.CriticalLRP.Orchestration

noncomputable section

/-- I.4.20 at volume order `2*n-1`, with its size-biased power written as
an ordinary natural power.  The three alternatives include both parts of the
`d = 3α` Hydro split, including `d = 3α ≥ 6`. -/
theorem volume_moment_ratio_nat (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hphase : 3 * M.α < (M.d : ℝ) ∨
      ((M.d : ℝ) = 3 * M.α ∧ Hydro M) ∨
      (TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ ∧
        Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0) ∧
        ∃ C : ℝ, 0 ≤ C ∧ M.CriticalVolumeTail C))
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun r => (M.cutMoment (2 * n - 1) r).toReal /
      ((VolumeMoments.M (2 * n - 2) : ℝ) *
        (i527SizeBiasedMean M r ^ (2 * n - 2) * i527FirstMoment M r)))
      atTop (𝓝 1) := by
  have hq : 1 ≤ 2 * n - 1 := by omega
  have hqsub : 2 * n - 1 - 1 = 2 * n - 2 := by omega
  have hexp : (((2 * n - 1 : ℕ) : ℝ) - 1) = ((2 * n - 2 : ℕ) : ℝ) := by
    rw [← hqsub, Nat.cast_sub hq, Nat.cast_one]
  have h := (PropositionI420.propositionI420_of_three_alternatives
    M hsub htop hphase (2 * n - 1) hq).1
  simpa only [hqsub, hexp, Real.rpow_natCast,
    i527SizeBiasedMean, i527FirstMoment] using h

/-- The two square-root normalizations combine without any finiteness or
positivity convention on the cutoff moments. -/
theorem sqrt_volume_spatial_scales (m a H s g : ℝ) (n p : ℕ) (hn : 1 ≤ n)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hH : 0 ≤ H) (hs : 0 ≤ s) (hg : 0 ≤ g) :
    Real.sqrt (2 * (m * H ^ (2 * n - 2) * g)) *
        Real.sqrt (2 * (a * s ^ (2 * p) * g)) =
      2 * (Real.sqrt (m * a) * (H ^ (n - 1) * s ^ p * g)) := by
  have hpowH : (H ^ (n - 1)) ^ 2 = H ^ (2 * n - 2) := by
    rw [← pow_mul]
    congr 1
    omega
  have hpows : (s ^ p) ^ 2 = s ^ (2 * p) := by
    rw [← pow_mul, Nat.mul_comm]
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * (m * H ^ (2 * n - 2) * g))]
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  simp only [mul_pow, hpowH, hpows, Real.sq_sqrt (mul_nonneg hm ha)]
  ring

/-- The explicit I.5.27 factorial comparison, retaining a directional
constant `A` exponentially in the total degree. -/
theorem sqrt_volume_spatial_factorial_le (A : ℝ) (hA : 0 < A)
    {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    Real.sqrt ((VolumeMoments.M (2 * n - 2) : ℝ) * A ^ p *
        ((2 * p).factorial : ℝ)) ≤
      Real.sqrt (2 * A) ^ p *
        (4 ^ (n + p) * (n.factorial : ℝ) * (p.factorial : ℝ)) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hpowA : (Real.sqrt (2 * A) ^ p) ^ 2 = (2 * A) ^ p := by
    rw [← pow_mul, Nat.mul_comm p 2, pow_mul,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * A)]
  rw [mul_pow, hpowA]
  have hc := EvenMoment.i527_constant n p hn hp
  change Real.sqrt ((VolumeMoments.M (2 * n - 2) : ℝ) *
    ((2 * p).factorial : ℝ) / 2 ^ p) ≤
      4 ^ (n + p) * (n.factorial : ℝ) * (p.factorial : ℝ) at hc
  have hc2 := (Real.sqrt_le_iff.mp hc).2
  have hid : (VolumeMoments.M (2 * n - 2) : ℝ) * A ^ p *
      ((2 * p).factorial : ℝ) =
      ((VolumeMoments.M (2 * n - 2) : ℝ) * ((2 * p).factorial : ℝ) / 2 ^ p) *
        (2 * A) ^ p := by
    rw [mul_pow]
    field_simp
  rw [hid]
  simpa only [mul_comm] using
    (mul_le_mul_of_nonneg_right hc2 (show 0 ≤ (2 * A) ^ p by positivity))

end

end PercLib.CriticalLRP.I527

#print axioms PercLib.CriticalLRP.I527.volume_moment_ratio_nat
#print axioms PercLib.CriticalLRP.I527.sqrt_volume_spatial_scales
#print axioms PercLib.CriticalLRP.I527.sqrt_volume_spatial_factorial_le
