module
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57CaseOneODE.Zero
public import PercLib.CriticalLRP.Analysis.GyrationMoments.SmallRadius

/-! Open-edge positivity for the directional second moment in Case 1 of I.5.2. -/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I52CaseOne

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.Orchestration M2

/-- A nonzero real functional is nonzero on an integer coordinate direction. -/
theorem exists_coordinate_ne_zero (M : SourceModelData) {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    ∃ i : Fin M.d, u i ≠ 0 := by
  simpa only [Function.ne_iff, Pi.zero_apply] using hu

/-- Transport an integer multiple to the real lattice embedding. -/
theorem toVec_nsmul {d : ℕ} (N : ℕ) (x : Fin d → ℤ) :
    toVec (N • x) = (N : ℝ) • toVec x := by
  funext i
  simp [toVec, smul_eq_mul]

/-- Euclidean pairing with an integer multiple is scalar multiplication. -/
theorem dot_toVec_nsmul {d : ℕ} (N : ℕ) (x : Fin d → ℤ) (u : Fin d → ℝ) :
    M2.dot (toVec (N • x)) u = (N : ℝ) * M2.dot (toVec x) u := by
  rw [toVec_nsmul]
  simp [M2.dot, Finset.mul_sum, mul_assoc]

/-- A single open edge gives a positive summand in the second directional moment. -/
theorem displacementMoment_one_pos_of_openProb_pos (M : SourceModelData)
    (r : ℝ) (u : Fin M.d → ℝ) {x : M.V} (hx : x ≠ 0)
    (hw : M2.dot (toVec x) u ≠ 0) (he : 0 < M.openProb r s(0, x)) :
    0 < M2.displacementMoment M 1 r u := by
  have hτ : 0 < M2.cutTwoPointE M r x :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr he)
      (Orchestration.I511SmallRadius.ofReal_openProb_le_cutTwoPointE M r hx)
  have hw0raw : 0 < M2.dot (toVec x) u ^ 2 := by positivity
  have hw0 : 0 < M2.dot (toVec x) u ^ (2 * 1) := by simpa using hw0raw
  have hterm : 0 < ENNReal.ofReal (M2.dot (toVec x) u ^ (2 * 1)) * M2.cutTwoPointE M r x :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hw0).ne' hτ.ne'
  rw [M2.displacementMoment_eq_tsum]
  exact lt_of_lt_of_le hterm (ENNReal.le_tsum (f := fun y : M.V =>
    ENNReal.ofReal (M2.dot (toVec y) u ^ (2 * 1)) * M2.cutTwoPointE M r y) x)

/-- Every nonzero direction has an explicit open-edge lower witness on a far tail. -/
theorem exists_displacementMoment_one_pos_tail (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, R ≤ r →
      0 < (M2.displacementMoment M 1 r u).toReal := by
  classical
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  obtain ⟨i, hi⟩ := exists_coordinate_ne_zero M hu
  let e : M.V := Pi.single i (1 : ℤ)
  have he : e ≠ 0 := Orchestration.I511SmallRadius.sourceModelWitness_single_ne_zero i
  have hev : toVec e ≠ 0 := toVec_ne_zero he
  have hρ : 0 < M.S.ρ (toVec e) := M.S.ρ_pos _ hev
  obtain ⟨R₀, hR₀, hdens⟩ := M.exists_deriv_pos_of_gt
  obtain ⟨N, hN⟩ := exists_nat_gt (max (R₀ / M.S.ρ (toVec e)) 1)
  have hN1 : 1 ≤ N := by exact_mod_cast (le_trans (le_max_right _ _) hN.le)
  have hNR : R₀ < (N : ℝ) * M.S.ρ (toVec e) := by
    have hquot : R₀ / M.S.ρ (toVec e) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    exact (div_lt_iff₀ hρ).1 hquot
  let x : M.V := N • e
  have hdistx : M.S.dist x 0 = (N : ℝ) * M.S.ρ (toVec e) := by
    rw [SourceNormData.dist_zero_right, show x = N • e from rfl, toVec_nsmul,
      M.S.ρ_smul, Nat.abs_cast]
  have hx : x ≠ 0 := by
    intro hzero
    have hscalar : (N : ℝ) * M2.dot (toVec e) (Pi.single i 1) = 0 := by
      rw [← dot_toVec_nsmul, show N • e = x from rfl, hzero]
      simp [M2.dot, toVec]
    have hone : M2.dot (toVec e) (Pi.single i 1) = 1 := by
      rw [show e = Pi.single i (1 : ℤ) from rfl,
        Orchestration.I511SmallRadius.sourceModelWitness_toVec_single,
        M2.DirectionalCovariance.dot_coordinate_basis]
      simp
    rw [hone, mul_one] at hscalar
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : N ≠ 0))
    exact hNpos.ne' hscalar
  have hdot : M2.dot (toVec x) u ≠ 0 := by
    rw [show x = N • e from rfl, dot_toVec_nsmul]
    have hdu : M2.dot (toVec e) u = u i := by
      rw [M2.dot_comm, show e = Pi.single i (1 : ℤ) from rfl,
        Orchestration.I511SmallRadius.sourceModelWitness_toVec_single,
        M2.DirectionalCovariance.dot_coordinate_basis]
    rw [hdu]
    exact mul_ne_zero (by exact_mod_cast (by omega : N ≠ 0)) hi
  refine ⟨max 1 ((N : ℝ) * M.S.ρ (toVec e) + 1), by positivity, fun r hr => ?_⟩
  have hrN : (N : ℝ) * M.S.ρ (toVec e) < r := by
    have hr1 := le_trans (le_max_right _ _) hr
    linarith
  have hdist : M.S.dist x 0 < r := by rwa [hdistx]
  have hJ : 0 < M.cutKernel r s(x, (0 : M.V)) := by
    apply M.cutKernel_pos_of_lt hx hdist
    intro t ht
    have hRdist : R₀ < M.S.dist x 0 := by rwa [hdistx]
    exact hdens t (hRdist.trans ht.1)
  have heopen : 0 < M.openProb r s(0, x) := by
    rw [Sym2.eq_swap]
    exact M.openProb_pos_of_kernel_pos _ hβR hJ
  have hpos := displacementMoment_one_pos_of_openProb_pos M r u hx hdot heopen
  have hrpos : 0 < r := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) hr
  have hfin := M.displacementMoment_one_ne_top_of_subcritical_first hβ hsub hrpos u
  exact ENNReal.toReal_pos hpos.ne' hfin

end PercLib.CriticalLRP.I52CaseOne
