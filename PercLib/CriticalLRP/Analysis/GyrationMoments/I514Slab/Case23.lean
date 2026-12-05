module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Slab.Scale

/-! # HD(2)/HD(3) uncut two-point bounds on angled slabs -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I514

open PercLib.CriticalLRP Orchestration M2

attribute [local instance] Classical.propDecidable

lemma angledSlab_finite (M : SourceModelData) (s R ε : ℝ) (u : Fin M.d → ℝ) :
    (angledSlab M s R ε u).Finite := by
  apply (M.finite_ball R).subset
  intro x hx
  exact hx.2.1

/-- A finite-support bound on cutoff mass from a uniform real-valued uncut
critical majorant on the angled slab. -/
lemma angledSlabMass_le_ofReal_card_mul (M : SourceModelData)
    (r s R ε A : ℝ) (hA : 0 ≤ A) (u : Fin M.d → ℝ)
    (hbound : ∀ x : M.V, x ∈ angledSlab M s R ε u →
      M.twoPoint M.betaCrit 0 x ≤ A) :
    angledSlabMass M r s R ε u ≤
      ENNReal.ofReal (((angledSlab M s R ε u).ncard : ℝ) * A) := by
  let S := angledSlab M s R ε u
  have hS : S.Finite := angledSlab_finite M s R ε u
  unfold angledSlabMass
  calc
    (∑' x : M.V, if x ∈ S then cutTwoPointE M r x else 0) ≤
        ∑' x : M.V, if x ∈ S then ENNReal.ofReal A else 0 := by
      apply ENNReal.tsum_le_tsum
      intro x
      by_cases hx : x ∈ S
      · simp only [hx, ite_true]
        rw [cutTwoPointE_eq_production, M.cutTwoPointE_eq_ofReal,
          ENNReal.ofReal_le_ofReal_iff hA]
        exact (M.cutTwoPoint_le_twoPoint r 0 x).trans (hbound x hx)
      · simp [hx]
    _ = ∑ x ∈ hS.toFinset, ENNReal.ofReal A := by
      rw [tsum_eq_sum (s := hS.toFinset) (by
        intro x hx
        have hxS : x ∉ S := fun h => hx (hS.mem_toFinset.mpr h)
        simp [hxS])]
      apply Finset.sum_congr rfl
      intro x hx
      have hxS : x ∈ S := hS.mem_toFinset.mp hx
      simp [hxS]
    _ = ENNReal.ofReal (((S.ncard : ℕ) : ℝ) * A) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card S hS,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- The Case-2 power profile on the annulus, at the literal exponent `2-d`. -/
lemma twoPoint_le_case2_annulus_const (M : SourceModelData) (h2 : M.Case2HD)
    {C s : ℝ} (hC : 0 < C) (hs : 0 < s)
    (hb : ∀ x y : M.V, x ≠ y → M.twoPoint M.betaCrit x y ≤
      C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    {x : M.V} (hx : s ≤ M.S.ρ (toVec x)) :
    M.twoPoint M.betaCrit 0 x ≤ C * s ^ (-(M.d : ℝ) + 2) := by
  have hx0 : x ≠ 0 := by
    intro hzero
    subst x
    have hv : toVec (0 : M.V) = 0 := by
      funext i
      change (((0 : M.V) i : ℤ) : ℝ) = 0
      simp
    have hr : M.S.ρ (toVec (0 : M.V)) = 0 := by
      rw [hv, M.S.ρ_zero]
    rw [hr] at hx
    linarith
  have hd6 : 6 < M.d := h2.1
  have hdR : (2 : ℝ) < (M.d : ℝ) := by
    have hd : 2 < M.d := by omega
    exact_mod_cast hd
  have hmono := Real.rpow_le_rpow_of_nonpos hs hx (show -(M.d : ℝ) + 2 ≤ 0 by
    linarith)
  have hb' := hb 0 x (Ne.symm hx0)
  rw [toVec_sub_eq_neg, M.S.ρ_neg, sub_zero] at hb'
  exact hb'.trans (mul_le_mul_of_nonneg_left hmono hC.le)

/-- The Case-3 logarithmic power profile on the annulus away from the unit
sphere.  The lower source radius `s > 1` keeps both logarithms positive. -/
lemma twoPoint_le_case3_annulus_const (M : SourceModelData) (h3 : M.Case3HD)
    {C s : ℝ} (hC : 0 < C) (hs : 1 < s)
    (hb : ∀ x y : M.V, x ≠ y → M.twoPoint M.betaCrit x y ≤
      C * (Real.log (M.S.ρ (toVec (x - y))))⁻¹ *
        (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    {x : M.V} (hx : s ≤ M.S.ρ (toVec x)) :
    M.twoPoint M.betaCrit 0 x ≤ C * (Real.log s)⁻¹ * s ^ (-(M.d : ℝ) + 2) := by
  have hx0 : x ≠ 0 := by
    intro hzero
    subst x
    have hv : toVec (0 : M.V) = 0 := by
      funext i
      change (((0 : M.V) i : ℤ) : ℝ) = 0
      simp
    have hr : M.S.ρ (toVec (0 : M.V)) = 0 := by
      rw [hv, M.S.ρ_zero]
    rw [hr] at hx
    linarith
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hρ0 : 0 < M.S.ρ (toVec x) := hs0.trans_le hx
  have hρ1 : 1 < M.S.ρ (toVec x) := hs.trans_le hx
  have hmono := Real.rpow_le_rpow_of_nonpos hs0 hx (show -(M.d : ℝ) + 2 ≤ 0 by
    rw [h3.1]
    norm_num)
  have hlogle : Real.log s ≤ Real.log (M.S.ρ (toVec x)) :=
    Real.log_le_log hs0 hx
  have hloginv : (Real.log (M.S.ρ (toVec x)))⁻¹ ≤ (Real.log s)⁻¹ :=
    inv_anti₀ (Real.log_pos hs) hlogle
  calc
    M.twoPoint M.betaCrit 0 x ≤
        C * (Real.log (M.S.ρ (toVec (0 - x))))⁻¹ *
          (M.S.ρ (toVec (0 - x))) ^ (-(M.d : ℝ) + 2) := hb 0 x (Ne.symm hx0)
    _ = C * (Real.log (M.S.ρ (toVec x)))⁻¹ *
          (M.S.ρ (toVec x)) ^ (-(M.d : ℝ) + 2) := by
        rw [toVec_sub_eq_neg, M.S.ρ_neg, sub_zero]
    _ ≤ C * (Real.log s)⁻¹ * s ^ (-(M.d : ℝ) + 2) := by
        have hlognonneg : 0 ≤ (Real.log s)⁻¹ :=
          inv_nonneg.mpr (Real.log_nonneg hs.le)
        have hspow : 0 ≤ M.S.ρ (toVec x) ^ (-(M.d : ℝ) + 2) :=
          Real.rpow_nonneg hρ0.le _
        have hmul :
            (Real.log (M.S.ρ (toVec x)))⁻¹ * (M.S.ρ (toVec x)) ^ (-(M.d : ℝ) + 2) ≤
              (Real.log s)⁻¹ * s ^ (-(M.d : ℝ) + 2) :=
          mul_le_mul hloginv hmono hspow hlognonneg
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul hC.le

end PercLib.CriticalLRP.I514

namespace PercLib.CriticalLRP.I514

open PercLib.CriticalLRP Orchestration M2

/-- **Static HD(2) angled-slab mass bound.**  The main term is `ε R^d` times
the annular two-point scale; the second term is the exact integer-lattice
boundary contribution.  All constants are fixed before the cutoff and radii. -/
lemma angledSlabMass_case2_le (M : SourceModelData) (h2 : M.Case2HD)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    ∃ (j : Fin M.d) (D₁ D₂ : ℝ), u j ≠ 0 ∧ 0 < D₁ ∧ 0 < D₂ ∧
      ∀ (r s R ε : ℝ), 0 < s → 1 ≤ R → 0 < ε →
        angledSlabMass M r s R ε u ≤ ENNReal.ofReal
          (D₁ * ε * R ^ M.d * s ^ (-(M.d : ℝ) + 2) +
            D₂ * R ^ (M.d - 1) * s ^ (-(M.d : ℝ) + 2)) := by
  obtain ⟨C, hC, hb⟩ := h2.2
  obtain ⟨j, K₁, K₂, hj, hK₁, hK₂, hcard⟩ :=
    ncard_angledSlab_le_source_scale M hu
  refine ⟨j, K₁ * C, K₂ * C, hj, mul_pos hK₁ hC, mul_pos hK₂ hC, ?_⟩
  intro r s R ε hs hR hε
  have hcard := hcard s R ε hR hε
  let A : ℝ := C * s ^ (-(M.d : ℝ) + 2)
  have hA : 0 < A := mul_pos hC (Real.rpow_pos_of_pos hs _)
  have hbound : ∀ x : M.V, x ∈ angledSlab M s R ε u →
      M.twoPoint M.betaCrit 0 x ≤ A := by
    intro x hx
    exact twoPoint_le_case2_annulus_const M h2 hC hs hb hx.1
  have hmass := angledSlabMass_le_ofReal_card_mul M r s R ε A hA.le u hbound
  have hmul := mul_le_mul_of_nonneg_right hcard hA.le
  calc
    angledSlabMass M r s R ε u ≤
        ENNReal.ofReal (((angledSlab M s R ε u).ncard : ℝ) * A) := hmass
    _ ≤ ENNReal.ofReal ((K₁ * ε * R ^ M.d + K₂ * R ^ (M.d - 1)) * A) :=
      ENNReal.ofReal_le_ofReal hmul
    _ = ENNReal.ofReal
        (K₁ * C * ε * R ^ M.d * s ^ (-(M.d : ℝ) + 2) +
          K₂ * C * R ^ (M.d - 1) * s ^ (-(M.d : ℝ) + 2)) := by
      congr 1
      dsimp [A]
      ring

/-- **Static HD(3) angled-slab mass bound**, retaining the source logarithm
at the annulus's lower source-norm radius. -/
lemma angledSlabMass_case3_le (M : SourceModelData) (h3 : M.Case3HD)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    ∃ (j : Fin M.d) (D₁ D₂ : ℝ), u j ≠ 0 ∧ 0 < D₁ ∧ 0 < D₂ ∧
      ∀ (r s R ε : ℝ), 1 < s → 1 ≤ R → 0 < ε →
        angledSlabMass M r s R ε u ≤ ENNReal.ofReal
          (D₁ * ε * R ^ M.d * (Real.log s)⁻¹ * s ^ (-(M.d : ℝ) + 2) +
            D₂ * R ^ (M.d - 1) * (Real.log s)⁻¹ * s ^ (-(M.d : ℝ) + 2)) := by
  obtain ⟨C, hC, hb⟩ := h3.2.2
  obtain ⟨j, K₁, K₂, hj, hK₁, hK₂, hcard⟩ :=
    ncard_angledSlab_le_source_scale M hu
  refine ⟨j, K₁ * C, K₂ * C, hj, mul_pos hK₁ hC, mul_pos hK₂ hC, ?_⟩
  intro r s R ε hs hR hε
  have hcard := hcard s R ε hR hε
  let A : ℝ := C * (Real.log s)⁻¹ * s ^ (-(M.d : ℝ) + 2)
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hA : 0 < A := by
    exact mul_pos (mul_pos hC (inv_pos.mpr (Real.log_pos hs)))
      (Real.rpow_pos_of_pos hs0 _)
  have hbound : ∀ x : M.V, x ∈ angledSlab M s R ε u →
      M.twoPoint M.betaCrit 0 x ≤ A := by
    intro x hx
    exact twoPoint_le_case3_annulus_const M h3 hC hs hb hx.1
  have hmass := angledSlabMass_le_ofReal_card_mul M r s R ε A hA.le u hbound
  have hmul := mul_le_mul_of_nonneg_right hcard hA.le
  calc
    angledSlabMass M r s R ε u ≤
        ENNReal.ofReal (((angledSlab M s R ε u).ncard : ℝ) * A) := hmass
    _ ≤ ENNReal.ofReal ((K₁ * ε * R ^ M.d + K₂ * R ^ (M.d - 1)) * A) :=
      ENNReal.ofReal_le_ofReal hmul
    _ = ENNReal.ofReal
        (K₁ * C * ε * R ^ M.d * (Real.log s)⁻¹ * s ^ (-(M.d : ℝ) + 2) +
          K₂ * C * R ^ (M.d - 1) * (Real.log s)⁻¹ * s ^ (-(M.d : ℝ) + 2)) := by
      congr 1
      dsimp [A]
      ring

end PercLib.CriticalLRP.I514
