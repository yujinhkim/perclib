module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Slab.Basic

/-! # Cardinality and cutoff mass of angled slabs -/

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

/-- A one-coordinate version of the lattice angled-slab count.  The box `N`
is supplied by the source-norm comparison; no Euclidean substitution for the
source norm is made. -/
lemma ncard_angledSlab_le_of_pos_coordinate (M : SourceModelData)
    (s R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) (u : Fin M.d → ℝ)
    (j : Fin M.d) (hj : 0 < u j) (N : ℤ) (hN : 0 ≤ N)
    (hbox : ∀ x ∈ M.ball R, ∀ i, -N ≤ x i ∧ x i ≤ N) :
    ((angledSlab M s R ε u).ncard : ℝ) ≤
      (((2 * N + 1).toNat : ℕ) : ℝ) ^ (M.d - 1) * (2 * ε * R / u j + 1) := by
  let T : Set (Fin M.d → ℤ) := coordinateBox j N
  let F : (Fin M.d → ℤ) → Set M.V := fun y => slabFiber M s R ε u j y
  have hT : T.Finite := coordinateBox_finite j N
  have hdrop (x : M.V) (hx : x ∈ angledSlab M s R ε u) : dropCoordinate j x ∈ T := by
    rw [coordinateBox_mem_iff]
    refine ⟨dropCoordinate_apply_self j x, fun i hij => ?_⟩
    have hb := hbox x hx.2.1 i
    simpa [dropCoordinate, Function.update_of_ne hij] using hb
  have hcover : angledSlab M s R ε u = ⋃ y ∈ T, F y := by
    ext x
    constructor
    · intro hx
      exact Set.mem_biUnion (hdrop x hx) ⟨hx, rfl⟩
    · intro hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨y, hyT, hy⟩ := hx
      exact hy.1
  have hc := hT.ncard_biUnion_le F
  rw [← hcover, finsum_mem_eq_finite_toFinset_sum _ hT] at hc
  have hcreal : ((angledSlab M s R ε u).ncard : ℝ) ≤
      ∑ y ∈ hT.toFinset, ((F y).ncard : ℝ) := by exact_mod_cast hc
  apply hcreal.trans
  calc
    (∑ y ∈ hT.toFinset, ((F y).ncard : ℝ)) ≤
        ∑ _y ∈ hT.toFinset, (2 * ε * R / u j + 1) := by
      apply Finset.sum_le_sum
      intro y hy
      let cy : ℝ := dot (toVec y) u
      let a : ℝ := (-ε * R - cy) / u j
      let b : ℝ := (ε * R - cy) / u j
      have hyT : y ∈ T := hT.mem_toFinset.mp hy
      have hab : a ≤ b := by
        have hn : 0 < 2 * ε * R / u j := div_pos (mul_pos (mul_pos (by norm_num) hε) hR) hj
        dsimp [a, b]
        have heq : b - a = 2 * ε * R / u j := by
          dsimp [a, b]
          field_simp [hj.ne']
          ring
        linarith
      have hmaps : ∀ x ∈ F y, x j ∈ realIntegerInterval a b := by
        intro x hx
        have hxy : dropCoordinate j x = y := hx.2
        have hdot : dot (toVec x) u = (x j : ℝ) * u j + cy := by
          rw [dot_dropCoordinate, hxy]
        have habs := abs_le.mp hx.1.2.2
        rw [hdot] at habs
        constructor
        · rw [div_le_iff₀ hj]
          nlinarith [habs.1]
        · rw [le_div_iff₀ hj]
          nlinarith [habs.2]
      have hinj : Set.InjOn (fun x : M.V => x j) (F y) :=
        dropCoordinate_injOn_fiber M s R ε u j y
      have hc' := Set.ncard_le_ncard_of_injOn (fun x : M.V => x j) hmaps hinj
        (realIntegerInterval_finite a b)
      have hri := realIntegerInterval_ncard_le a b hab
      have hcR : ((F y).ncard : ℝ) ≤
          ((realIntegerInterval a b).ncard : ℝ) := by exact_mod_cast hc'
      have hreal : ((F y).ncard : ℝ) ≤ b - a + 1 := hcR.trans hri
      apply hreal.trans
      dsimp [a, b]
      have heq : (ε * R - cy) / u j - (-ε * R - cy) / u j + 1 =
          2 * ε * R / u j + 1 := by
        field_simp [hj.ne']
        ring
      exact le_of_eq heq
    _ = (hT.toFinset.card : ℝ) * (2 * ε * R / u j + 1) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = (((2 * N + 1).toNat : ℕ) : ℝ) ^ (M.d - 1) * (2 * ε * R / u j + 1) := by
      rw [← Set.ncard_eq_toFinset_card T hT]
      rw [show T = coordinateBox j N from rfl, coordinateBox_ncard j N hN]
      norm_cast

end PercLib.CriticalLRP.I514

namespace PercLib.CriticalLRP.I514

open PercLib.CriticalLRP Orchestration M2

/-- The source-norm ball is contained in an explicit integer coordinate box.
The conversion uses the lower sup-norm/source-norm comparison in the direction
`srcLowerUnit * ‖x‖ ≤ ρ(x)`. -/
lemma coordinateBox_sourceBall (M : SourceModelData) {R : ℝ} (hR : 0 < R) :
    0 ≤ ⌈R / CriticalLRPConv.srcLowerUnit M.S⌉ ∧
      ∀ x ∈ M.ball R, ∀ i, -⌈R / CriticalLRPConv.srcLowerUnit M.S⌉ ≤ x i ∧
        x i ≤ ⌈R / CriticalLRPConv.srcLowerUnit M.S⌉ := by
  let c : ℝ := CriticalLRPConv.srcLowerUnit M.S
  have hc : 0 < c := CriticalLRPConv.srcLowerUnit_pos M.S M.hd
  let N : ℤ := ⌈R / c⌉
  change 0 ≤ N ∧ ∀ x ∈ M.ball R, ∀ i, -N ≤ x i ∧ x i ≤ N
  have hNreal : R / c ≤ (N : ℝ) := by
    dsimp [N]
    exact Int.le_ceil (R / c)
  refine ⟨Int.ceil_nonneg (div_nonneg hR.le hc.le), ?_⟩
  intro x hx i
  have hxnorm : ‖x‖ ≤ R / c :=
    Orchestration.I513.norm_le_radius_div_srcLowerUnit M hx
  have hi : |(x i : ℝ)| ≤ (N : ℝ) := by
    have hle := norm_le_pi_norm (toVec x) i
    have hnorm : ‖(toVec x) i‖ = |(x i : ℝ)| := by
      simp [toVec, Real.norm_eq_abs]
    rw [hnorm] at hle
    have hnorm' : ‖toVec x‖ = ‖x‖ := by
      rw [CriticalLRPConv.norm_toVec_eq_linfNorm,
        CriticalLRPConv.coe_norm_eq_linfNorm]
    rw [hnorm'] at hle
    exact hle.trans (hxnorm.trans hNreal)
  have hb := abs_le.mp hi
  constructor
  · exact_mod_cast hb.1
  · exact_mod_cast hb.2

/-- Every nonzero direction has an explicit angled-slab count.  The selected
coordinate is absorbed by replacing `u` with `-u` when necessary; this is valid
because the slab uses `|⟨x,u⟩|`. -/
lemma ncard_angledSlab_le (M : SourceModelData) (s R ε : ℝ)
    (hR : 0 < R) (hε : 0 < ε) {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    ∃ j : Fin M.d, u j ≠ 0 ∧
      ((angledSlab M s R ε u).ncard : ℝ) ≤
        (((2 * ⌈R / CriticalLRPConv.srcLowerUnit M.S⌉ + 1).toNat : ℕ) : ℝ) ^
          (M.d - 1) * (2 * ε * R / |u j| + 1) := by
  let N : ℤ := ⌈R / CriticalLRPConv.srcLowerUnit M.S⌉
  obtain ⟨hN, hbox⟩ : 0 ≤ N ∧ ∀ x ∈ M.ball R, ∀ i, -N ≤ x i ∧ x i ≤ N := by
    simpa [N] using coordinateBox_sourceBall M hR
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  rcases lt_or_gt_of_ne hj with hjneg | hjpos
  · have hcard := ncard_angledSlab_le_of_pos_coordinate M s R ε hR hε
      (-u) j (by simpa using neg_pos.mpr hjneg) N hN hbox
    refine ⟨j, hj, ?_⟩
    rw [angledSlab_neg] at hcard
    simpa [abs_of_neg hjneg, N] using hcard
  · refine ⟨j, hj, ?_⟩
    simpa [abs_of_pos hjpos, N] using
      ncard_angledSlab_le_of_pos_coordinate M s R ε hR hε u j hjpos N hN hbox

end PercLib.CriticalLRP.I514
