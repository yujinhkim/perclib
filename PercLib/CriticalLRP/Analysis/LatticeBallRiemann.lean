module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.Order.Ring.Abs
public import PercLib.CriticalLRP.LatticeGeometry

/-! # Unit-cell Riemann analysis on the source norm. -/

open PercLib.CriticalLRP

/-!
# Lattice-ball Riemann sums for a general source norm

Source: Hutchcroft, *Critical long-range percolation I: High effective dimension*,
arXiv:2508.18807v1.

This module supplies two things that the paper states as standing facts:

* **Lemma I.4.6 sharpened** (p. 36), `|B_r| = r^d ± O(r^(d-1))`, for the *general* source
  norm of Definition I.1.3 with the paper's normalisation that the unit ball has Lebesgue
  measure one.  The proof is the paper's cell-tiling argument.
* the **weighted lattice-ball Riemann sum** input used in the proof of Lemma I.5.18 and
  Lemma I.5.29, where the lattice sum `∑_{y ∈ B_r} ⟨y,u⟩^{2c}` is replaced by the Lebesgue
  integral `∫_{B_r} ⟨y,u⟩^{2c}` (or, after homogeneity, by `r^{d+2c} ∫_{B_1} ⟨z,u⟩^{2c}`)
  with a relative error `O(r^{-1})`.

Nothing here uses a Euclidean-specific norm: `SourceNormData` carries the norm axioms and
the unit-ball normalisation, and the lattice-cell geometry is developed from those axioms
alone.  The lattice is `Fin d → ℤ` embedded in `Fin d → ℝ` by `Int.cast`.
-/


open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology Pointwise

@[expose] public section

namespace LongRangePercolation

namespace LatticeBallRiemann

variable {d : ℕ}



/-! ## The source norm data of Definition I.1.3 -/

/-- The standing data `(∗)` of Definition I.1.3: a norm on `ℝ^d` (`d` folded as `Fin d`) whose
unit ball has Lebesgue measure one.  The paper only ever uses the norm axioms and the
normalisation; the analytic consequences (continuity, the diameter bound for the unit cube, and
the coordinate lower bound) are *derived*, not assumed. -/
structure SourceNormData (d : ℕ) where
  /-- The norm. -/
  rho : (Fin d → ℝ) → ℝ
  nonneg : ∀ x, 0 ≤ rho x
  eq_zero : ∀ x, rho x = 0 ↔ x = 0
  smul : ∀ (c : ℝ) (x : Fin d → ℝ), rho (c • x) = |c| * rho x
  add_le : ∀ x y : Fin d → ℝ, rho (x + y) ≤ rho x + rho y
  /-- The paper's normalisation: the unit ball has Lebesgue measure one. -/
  unitBall_volume : volume {x : Fin d → ℝ | rho x ≤ 1} = 1

namespace SourceNormData

variable (N : SourceNormData d)

theorem rho_zero : N.rho 0 = 0 := (N.eq_zero 0).mpr rfl

theorem rho_nonpos_iff {x : Fin d → ℝ} : N.rho x ≤ 0 ↔ x = 0 := by
  constructor
  · intro h
    exact (N.eq_zero x).mp (le_antisymm h (N.nonneg x))
  · rintro rfl
    exact le_of_eq N.rho_zero

/-- The coordinate bound: `ρ x ≤ ∑ᵢ |xᵢ| ρ(eᵢ)`. -/
theorem rho_le_sum (x : Fin d → ℝ) :
    N.rho x ≤ ∑ i, |x i| * N.rho (Pi.single i (1 : ℝ)) := by
  have hx : x = ∑ i, x i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  refine (Finset.le_sum_of_subadditive N.rho (le_of_eq N.rho_zero) N.add_le _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [N.smul]

/-- The norm is dominated by the sup norm: `ρ x ≤ (∑ᵢ ρ(eᵢ)) ‖x‖`. -/
theorem rho_le_const_mul_norm (x : Fin d → ℝ) :
    N.rho x ≤ (∑ i, N.rho (Pi.single i (1 : ℝ))) * ‖x‖ := by
  refine (N.rho_le_sum x).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
  have h2 : 0 ≤ N.rho (Pi.single i (1 : ℝ)) := N.nonneg _
  calc |x i| * N.rho (Pi.single i (1 : ℝ)) ≤ ‖x‖ * N.rho (Pi.single i (1 : ℝ)) := by
        exact mul_le_mul_of_nonneg_right h1 h2
    _ = N.rho (Pi.single i (1 : ℝ)) * ‖x‖ := by ring

/-- `ρ` is Lipschitz for the ambient norm. -/
theorem abs_rho_sub_le (x y : Fin d → ℝ) :
    |N.rho x - N.rho y| ≤ (∑ i, N.rho (Pi.single i (1 : ℝ))) * ‖x - y‖ := by
  have h := N.rho_le_const_mul_norm (x - y)
  have hxy : N.rho x ≤ N.rho y + N.rho (x - y) := by
    have h3 := N.add_le (x - y) y
    rw [sub_add_cancel, add_comm] at h3
    exact h3
  have hyx : N.rho y ≤ N.rho x + N.rho (y - x) := by
    have h3 := N.add_le (y - x) x
    rw [sub_add_cancel, add_comm] at h3
    exact h3
  have hsym : N.rho (y - x) = N.rho (x - y) := by
    have : y - x = (-1 : ℝ) • (x - y) := by
      rw [neg_one_smul, neg_sub]
    rw [this, N.smul]
    simp
  rw [abs_le]
  constructor
  · linarith
  · rw [hsym] at hyx; linarith

/-- `ρ` is continuous.  This is derived from the norm axioms, not assumed. -/
theorem continuous : Continuous N.rho := by
  have hL : (0 : ℝ) ≤ ∑ i, N.rho (Pi.single i (1 : ℝ)) :=
    Finset.sum_nonneg fun i _ => N.nonneg _
  have hL1 : (0 : ℝ) < (∑ i, N.rho (Pi.single i (1 : ℝ))) + 1 := by linarith
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / ((∑ i, N.rho (Pi.single i (1 : ℝ))) + 1), by positivity, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy
  rcases eq_or_ne y x with rfl | hyx
  · simpa using hε
  · have hpos : (0 : ℝ) < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    have hb := N.abs_rho_sub_le y x
    rw [Real.dist_eq]
    have hstep : (∑ i, N.rho (Pi.single i (1 : ℝ))) * ‖y - x‖
        < ((∑ i, N.rho (Pi.single i (1 : ℝ))) + 1) * ‖y - x‖ := by
      have := mul_lt_mul_of_pos_right (by linarith :
        (∑ i, N.rho (Pi.single i (1 : ℝ))) < (∑ i, N.rho (Pi.single i (1 : ℝ))) + 1) hpos
      simpa using this
    have hfin : ((∑ i, N.rho (Pi.single i (1 : ℝ))) + 1) * ‖y - x‖ < ε := by
      have h4 : ((∑ i, N.rho (Pi.single i (1 : ℝ))) + 1)
          * (ε / ((∑ i, N.rho (Pi.single i (1 : ℝ))) + 1)) = ε := by
        field_simp
      have := mul_lt_mul_of_pos_left hy hL1
      linarith
    linarith

/-- The diameter bound for the unit cube: `ρ ≤ ∑ᵢ ρ(eᵢ)` on `[0,1]^d`. -/
theorem rho_unit_cube_le (z : Fin d → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    N.rho z ≤ ∑ i, N.rho (Pi.single i (1 : ℝ)) := by
  have hL : (0 : ℝ) ≤ ∑ i, N.rho (Pi.single i (1 : ℝ)) :=
    Finset.sum_nonneg fun i _ => N.nonneg _
  have hzi : ∀ i, ‖z i‖ ≤ 1 := by
    intro i
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hz i).1], (hz i).2⟩
  have hnorm : ‖z‖ ≤ 1 := by
    have hsup : Finset.univ.sup (fun b => ‖z b‖₊) ≤ 1 := by
      refine Finset.sup_le fun i _ => ?_
      rw [← NNReal.coe_le_coe]
      simpa using hzi i
    calc ‖z‖ = ((Finset.univ.sup (fun b => ‖z b‖₊) : ℝ≥0) : ℝ) := Pi.norm_def z
      _ ≤ 1 := by exact_mod_cast hsup
  calc N.rho z ≤ (∑ i, N.rho (Pi.single i (1 : ℝ))) * ‖z‖ := N.rho_le_const_mul_norm z
    _ ≤ (∑ i, N.rho (Pi.single i (1 : ℝ))) * 1 := by
        exact mul_le_mul_of_nonneg_left hnorm hL
    _ = ∑ i, N.rho (Pi.single i (1 : ℝ)) := mul_one _

/-- The coordinate lower bound `c ‖x‖ ≤ ρ x`: `ρ` is bounded below by a multiple of the sup
norm.  Derived from continuity and compactness of the unit sphere. -/
theorem exists_lower (hd : 0 < d) : ∃ c : ℝ, 0 < c ∧ ∀ x : Fin d → ℝ, c * ‖x‖ ≤ N.rho x := by
  have hne : (Metric.sphere (0 : Fin d → ℝ) 1).Nonempty := by
    refine ⟨Pi.single ⟨0, hd⟩ (1 : ℝ), ?_⟩
    rw [mem_sphere_zero_iff_norm, Pi.norm_single, norm_one]
  obtain ⟨x₀, hx₀, hmin⟩ :=
    (isCompact_sphere (0 : Fin d → ℝ) 1).exists_isMinOn hne N.continuous.continuousOn
  have hx₀ne : x₀ ≠ 0 := by
    rw [mem_sphere_zero_iff_norm] at hx₀
    exact norm_ne_zero_iff.mp (by rw [hx₀]; norm_num)
  refine ⟨N.rho x₀, ?_, ?_⟩
  · refine lt_of_le_of_ne (N.nonneg x₀) fun h => hx₀ne ?_
    exact (N.eq_zero x₀).mp h.symm
  · intro x
    rcases eq_or_ne x 0 with rfl | hx
    · rw [norm_zero, mul_zero]; exact N.nonneg 0
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
        field_simp
      have hle : N.rho x₀ ≤ N.rho (‖x‖⁻¹ • x) := hmin hmem
      have hscal : N.rho x = ‖x‖ * N.rho (‖x‖⁻¹ • x) := by
        conv_lhs => rw [← smul_inv_smul₀ hxpos.ne' x]
        rw [N.smul]
        simp
      rw [hscal]
      calc N.rho x₀ * ‖x‖ = ‖x‖ * N.rho x₀ := by ring
        _ ≤ ‖x‖ * N.rho (‖x‖⁻¹ • x) := by
            exact mul_le_mul_of_nonneg_left hle hxpos.le


end SourceNormData

/-! ## The unit-cell tiling of the lattice -/

/-- Lattice points, as real vectors. -/
noncomputable def toReal {d : ℕ} (x : Fin d → ℤ) : Fin d → ℝ := fun i => (x i : ℝ)

@[simp]
theorem toReal_apply {d : ℕ} (x : Fin d → ℤ) (i : Fin d) : toReal x i = (x i : ℝ) := rfl

theorem toReal_injective {d : ℕ} : Function.Injective (toReal (d := d)) := by
  intro x y h
  funext i
  have := congrFun h i
  simpa using this

/-- The half-open unit cell `x + [0,1)^d` of a lattice point. -/
def cell {d : ℕ} (x : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i => Set.Ico ((x i : ℝ)) ((x i : ℝ) + 1)

theorem mem_cell_iff {d : ℕ} {x : Fin d → ℤ} {y : Fin d → ℝ} :
    y ∈ cell x ↔ ∀ i, (x i : ℝ) ≤ y i ∧ y i < (x i : ℝ) + 1 := by
  simp [cell, Set.mem_pi]

theorem toReal_mem_cell {d : ℕ} (x : Fin d → ℤ) : toReal x ∈ cell x := by
  rw [mem_cell_iff]
  intro i
  simp

theorem measurableSet_cell {d : ℕ} (x : Fin d → ℤ) : MeasurableSet (cell x) := by
  refine MeasurableSet.pi Set.countable_univ ?_
  intro i _
  exact measurableSet_Ico

theorem volume_cell {d : ℕ} (x : Fin d → ℤ) : volume (cell x) = 1 := by
  rw [cell, volume_pi_pi]
  simp [Real.volume_Ico]

theorem cell_disjoint {d : ℕ} {x y : Fin d → ℤ} (hxy : x ≠ y) :
    Disjoint (cell x) (cell y) := by
  rw [Set.disjoint_left]
  intro z hx hy
  apply hxy
  funext i
  have h1 := (mem_cell_iff.mp hx) i
  have h2 := (mem_cell_iff.mp hy) i
  have hlt1 : x i < y i + 1 := by
    have : (x i : ℝ) < (y i : ℝ) + 1 := by linarith [h1.1, h2.2]
    exact_mod_cast this
  have hlt2 : y i < x i + 1 := by
    have : (y i : ℝ) < (x i : ℝ) + 1 := by linarith [h2.1, h1.2]
    exact_mod_cast this
  omega

/-- The lattice point of the unit cell containing a vector: coordinatewise floor. -/
noncomputable def cellOf {d : ℕ} (y : Fin d → ℝ) : Fin d → ℤ := fun i => ⌊y i⌋

theorem mem_cell_cellOf {d : ℕ} (y : Fin d → ℝ) : y ∈ cell (cellOf y) := by
  rw [mem_cell_iff]
  intro i
  exact ⟨Int.floor_le (y i), Int.lt_floor_add_one (y i)⟩

theorem iUnion_cell {d : ℕ} : (⋃ x, cell (d := d) x) = univ := by
  ext y
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨cellOf y, mem_cell_cellOf y⟩

/-- The volume of a finite union of cells is the number of cells. -/
theorem volume_biUnion_cell {d : ℕ} (s : Finset (Fin d → ℤ)) :
    volume (⋃ x ∈ s, (cell x : Set (Fin d → ℝ))) = (s.card : ℝ≥0∞) := by
  have hset : (⋃ x ∈ s, cell x) = ⋃ x : {x // x ∈ s}, cell (x : Fin d → ℤ) := by
    ext y
    simp [Set.mem_iUnion, exists_prop]
  rw [hset, ← setLIntegral_one (s := ⋃ x : {x // x ∈ s}, cell (x : Fin d → ℤ))]
  rw [lintegral_iUnion (fun i => measurableSet_cell _)
    (fun i j hij => cell_disjoint (fun h => hij (Subtype.ext h))) (fun _ => 1)]
  simp [volume_cell]

/-! ## Norm balls and lattice balls -/

namespace SourceNormData

/-- The closed `ρ`-ball of radius `R` in `ℝ^d`. -/
def normBall (N : SourceNormData d) (R : ℝ) : Set (Fin d → ℝ) := {y | N.rho y ≤ R}

/-- The lattice ball `B_R = {x ∈ ℤ^d : ρ(x) ≤ R}` of the paper. -/
def latticeBall (N : SourceNormData d) (R : ℝ) : Set (Fin d → ℤ) := {x | N.rho (toReal x) ≤ R}

theorem mem_normBall_iff {N : SourceNormData d} {R : ℝ} {y : Fin d → ℝ} :
    y ∈ normBall N R ↔ N.rho y ≤ R := Iff.rfl

theorem mem_latticeBall_iff {N : SourceNormData d} {R : ℝ} {x : Fin d → ℤ} :
    x ∈ latticeBall N R ↔ N.rho (toReal x) ≤ R := Iff.rfl

theorem measurableSet_normBall (N : SourceNormData d) (R : ℝ) :
    MeasurableSet (normBall N R) :=
  measurableSet_le N.continuous.measurable measurable_const

/-- `R • B_1 = B_R`: radius scaling of the norm ball. -/
theorem normBall_smul (N : SourceNormData d) {R : ℝ} (hR : 0 ≤ R) :
    R • normBall N 1 = normBall N R := by
  rcases eq_or_lt_of_le hR with h0 | hpos
  · subst h0
    have hzero : (0 : Fin d → ℝ) ∈ normBall N 1 := by
      rw [mem_normBall_iff, N.rho_zero]; norm_num
    ext y
    constructor
    · rintro ⟨z, -, rfl⟩
      change N.rho ((0 : ℝ) • z) ≤ (0 : ℝ)
      rw [zero_smul, N.rho_zero]
    · intro hy
      rw [mem_normBall_iff] at hy
      refine ⟨0, hzero, ?_⟩
      simpa using ((SourceNormData.rho_nonpos_iff N).mp hy).symm
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_normBall_iff] at hz ⊢
      rw [N.smul, abs_of_nonneg hpos.le]
      nlinarith
    · intro hy
      rw [mem_normBall_iff] at hy
      refine ⟨R⁻¹ • y, ?_, smul_inv_smul₀ hpos.ne' y⟩
      rw [mem_normBall_iff, N.smul, abs_of_pos (inv_pos.mpr hpos)]
      have h1 : R⁻¹ * N.rho y ≤ R⁻¹ * R :=
        mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hpos.le)
      rwa [inv_mul_cancel₀ hpos.ne'] at h1

/-- The Lebesgue volume of the norm ball, from the unit-ball normalisation `(∗)`. -/
theorem volume_normBall (N : SourceNormData d) {R : ℝ} (hR : 0 ≤ R) :
    volume (normBall N R) = ENNReal.ofReal (R ^ d) := by
  conv_lhs => rw [← N.normBall_smul hR]
  rw [Measure.addHaar_smul volume R (normBall N 1)]
  change ENNReal.ofReal |R ^ Module.finrank ℝ (Fin d → ℝ)| * volume {x : Fin d → ℝ | N.rho x ≤ 1}
    = ENNReal.ofReal (R ^ d)
  rw [N.unitBall_volume, mul_one, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    abs_of_nonneg (pow_nonneg hR d)]

/-- The diameter constant of the unit cube: `ρ ≤ cubeConst` on `[0,1]^d`. -/
noncomputable def cubeConst (N : SourceNormData d) : ℝ := ∑ i, N.rho (Pi.single i (1 : ℝ))

theorem cubeConst_nonneg (N : SourceNormData d) : 0 ≤ N.cubeConst :=
  Finset.sum_nonneg fun _ _ => N.nonneg _

theorem rho_sub_le_cubeConst {N : SourceNormData d} {x : Fin d → ℤ} {y : Fin d → ℝ}
    (hy : y ∈ cell x) : N.rho (y - toReal x) ≤ N.cubeConst := by
  refine N.rho_unit_cube_le _ fun i => ?_
  have h := (mem_cell_iff.mp hy) i
  simp only [Pi.sub_apply, toReal_apply]
  constructor <;> linarith [h.1, h.2]

theorem rho_toReal_sub_le_cubeConst {N : SourceNormData d} {x : Fin d → ℤ} {y : Fin d → ℝ}
    (hy : y ∈ cell x) : N.rho (toReal x - y) ≤ N.cubeConst := by
  have h : toReal x - y = (-1 : ℝ) • (y - toReal x) := by
    rw [neg_one_smul, neg_sub]
  rw [h, N.smul]
  simpa using rho_sub_le_cubeConst (N := N) hy

/-- A cell of a point of `B_R` is contained in `B_{R+C}`. -/
theorem cell_subset_normBall {N : SourceNormData d} {R : ℝ} {x : Fin d → ℤ}
    (hx : x ∈ latticeBall N R) : cell x ⊆ normBall N (R + N.cubeConst) := by
  intro y hy
  rw [mem_normBall_iff]
  have h1 : N.rho (toReal x) ≤ R := hx
  have h2 : N.rho (y - toReal x) ≤ N.cubeConst := rho_sub_le_cubeConst hy
  have h3 : N.rho y ≤ N.rho (y - toReal x) + N.rho (toReal x) := by
    have := N.add_le (y - toReal x) (toReal x)
    rwa [sub_add_cancel] at this
  linarith

/-- Every point of `B_{R-C}` lies in the cell of a point of `B_R`: the lattice cells cover
the ball up to the cube-diameter loss. -/
theorem normBall_subset_iUnion_cell {N : SourceNormData d} {R : ℝ} :
    normBall N (R - N.cubeConst) ⊆ ⋃ x ∈ latticeBall N R, cell x := by
  intro y hy
  rw [mem_normBall_iff] at hy
  simp only [mem_iUnion, exists_prop]
  refine ⟨cellOf y, ?_, mem_cell_cellOf y⟩
  rw [mem_latticeBall_iff]
  have h2 : N.rho (toReal (cellOf y) - y) ≤ N.cubeConst :=
    rho_toReal_sub_le_cubeConst (mem_cell_cellOf y)
  have h3 : N.rho (toReal (cellOf y)) ≤ N.rho (toReal (cellOf y) - y) + N.rho y := by
    have h := N.add_le (toReal (cellOf y) - y) y
    rwa [sub_add_cancel] at h
  linarith

/-- A point of `ℤ^d` as a real vector in the sup norm: the sup norm of `toReal x` is
`(x i).natAbs`, maximised coordinatewise. -/
theorem abs_intCast (a : ℤ) : |(a : ℝ)| = (a.natAbs : ℝ) := by
  rw [← Int.cast_abs, Nat.cast_natAbs a]

/-- The lattice ball is contained in a sup-norm box: `c ‖x‖ ≤ ρ x` forces each coordinate
to be bounded. -/
theorem latticeBall_subset_box (N : SourceNormData d) {c R : ℝ} (hc : 0 < c)
    (hlow : ∀ x : Fin d → ℝ, c * ‖x‖ ≤ N.rho x) :
    latticeBall N R ⊆ ↑(FiniteVolume.box d ⌈R / c⌉₊) := by
  intro x hx
  rw [Finset.mem_coe, FiniteVolume.mem_box_iff, FiniteVolume.linfNorm_le_iff]
  intro i
  have h1 : c * ‖toReal x‖ ≤ R := le_trans (hlow _) hx
  have h2 : (((x i).natAbs : ℕ) : ℝ) ≤ ‖toReal x‖ := by
    have h2' : ‖toReal x i‖ ≤ ‖toReal x‖ := norm_le_pi_norm _ i
    simpa only [Real.norm_eq_abs, toReal_apply, abs_intCast] using h2'
  have h3 : ((x i).natAbs : ℝ) ≤ R / c := by
    rw [le_div_iff₀ hc]
    calc ((x i).natAbs : ℝ) * c ≤ ‖toReal x‖ * c := mul_le_mul_of_nonneg_right h2 hc.le
      _ = c * ‖toReal x‖ := by ring
      _ ≤ R := h1
  calc (x i).natAbs = ⌈(((x i).natAbs : ℝ))⌉₊ := (Nat.ceil_natCast _).symm
    _ ≤ ⌈R / c⌉₊ := Nat.ceil_mono h3

/-- The lattice ball is finite: a closed bounded subset of `ℤ^d`. -/
theorem latticeBall_finite (N : SourceNormData d) (hd : 0 < d) (R : ℝ) :
    (latticeBall N R).Finite := by
  obtain ⟨c, hc, hlow⟩ := N.exists_lower hd
  rcases lt_or_ge R 0 with hR | hR
  · have hempty : latticeBall N R = ∅ := by
      ext x
      simp only [mem_latticeBall_iff, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hR (N.nonneg _)
    rw [hempty]
    exact Set.finite_empty
  · exact Set.Finite.subset (Finset.finite_toSet _)
      (N.latticeBall_subset_box hc hlow)

/-- Upper half of the sharpened Lemma I.4.6: `|B_R| ≤ |B_{R+C}| = (R+C)^d`. -/
theorem ncard_latticeBall_le_volume (N : SourceNormData d) (hd : 0 < d) (R : ℝ) :
    ((latticeBall N R).ncard : ℝ≥0∞) ≤ volume (normBall N (R + N.cubeConst)) := by
  have hfin := N.latticeBall_finite hd R
  have hunion : volume (⋃ x ∈ hfin.toFinset, cell x) = ((latticeBall N R).ncard : ℝ≥0∞) := by
    rw [volume_biUnion_cell]
    exact_mod_cast (Set.ncard_eq_toFinset_card (latticeBall N R) hfin).symm
  rw [← hunion]
  refine measure_mono ?_
  intro y hy
  simp only [mem_iUnion, exists_prop] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  exact N.cell_subset_normBall (hfin.mem_toFinset.mp hx) hxy

/-- Upper half of the sharpened Lemma I.4.6, in real form: `|B_R| ≤ (R+C)^d`. -/
theorem ncard_latticeBall_le (N : SourceNormData d) (hd : 0 < d) {R : ℝ} (hR : 0 ≤ R) :
    ((latticeBall N R).ncard : ℝ) ≤ (R + N.cubeConst) ^ d := by
  have h1 := N.ncard_latticeBall_le_volume hd R
  rw [N.volume_normBall (by linarith [N.cubeConst_nonneg])] at h1
  have h2 : ENNReal.ofReal (((latticeBall N R).ncard : ℝ))
      = ((latticeBall N R).ncard : ℝ≥0∞) := ENNReal.ofReal_natCast _
  rw [← h2] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (by linarith [N.cubeConst_nonneg]) d)).mp h1

/-- Lower half of the sharpened Lemma I.4.6: `(R-C)^d ≤ |B_R|`. -/
theorem ncard_latticeBall_ge (N : SourceNormData d) (hd : 0 < d) {R : ℝ}
    (hRC : N.cubeConst ≤ R) :
    (R - N.cubeConst) ^ d ≤ ((latticeBall N R).ncard : ℝ) := by
  have hfin := N.latticeBall_finite hd R
  have hmono : volume (normBall N (R - N.cubeConst)) ≤ ((latticeBall N R).ncard : ℝ≥0∞) := by
    have h1 : volume (normBall N (R - N.cubeConst))
        ≤ volume (⋃ x ∈ hfin.toFinset, cell x) := by
      refine measure_mono ?_
      intro y hy
      simp only [mem_iUnion, exists_prop] at hy ⊢
      have hy' : y ∈ ⋃ x ∈ latticeBall N R, cell x := normBall_subset_iUnion_cell hy
      simp only [mem_iUnion, exists_prop] at hy' ⊢
      obtain ⟨x, hx1, hx2⟩ := hy'
      exact ⟨x, hfin.mem_toFinset.mpr hx1, hx2⟩
    rw [volume_biUnion_cell, ← Set.ncard_eq_toFinset_card (latticeBall N R) hfin] at h1
    exact h1
  rw [N.volume_normBall (by linarith)] at hmono
  have h2 : ENNReal.ofReal (((latticeBall N R).ncard : ℝ))
      = ((latticeBall N R).ncard : ℝ≥0∞) := ENNReal.ofReal_natCast _
  rw [← h2] at hmono
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmono

/-! ## The lattice-cell Riemann-sum comparison -/

/-- The lattice ball as a `Finset`. -/
noncomputable def ballFinset (N : SourceNormData d) (hd : 0 < d) (R : ℝ) :
    Finset (Fin d → ℤ) :=
  (N.latticeBall_finite hd R).toFinset

@[simp]
theorem mem_ballFinset {N : SourceNormData d} {hd : 0 < d} {R : ℝ} {x : Fin d → ℤ} :
    x ∈ N.ballFinset hd R ↔ x ∈ N.latticeBall R :=
  Set.Finite.mem_toFinset _

theorem card_ballFinset {N : SourceNormData d} {hd : 0 < d} {R : ℝ} :
    (N.ballFinset hd R).card = (N.latticeBall R).ncard :=
  (Set.ncard_eq_toFinset_card (N.latticeBall R) (N.latticeBall_finite hd R)).symm

theorem monotone_normBall (N : SourceNormData d) : Monotone (normBall N) := by
  intro R S hRS y hy
  exact le_trans hy hRS

/-- The exact `L¹` discrepancy between the lattice sum and the integral over the union of the
cells, for a function that is `L`-Lipschitz for `ρ` near the ball. -/
theorem abs_sum_sub_unionIntegral_le (N : SourceNormData d) (hd : 0 < d)
    {f : (Fin d → ℝ) → ℝ} {R L : ℝ} (hL : 0 ≤ L)
    (hint : IntegrableOn f (normBall N (R + N.cubeConst)))
    (hlip : ∀ y z : Fin d → ℝ, N.rho y ≤ R + N.cubeConst → N.rho z ≤ R + N.cubeConst →
      |f y - f z| ≤ L * N.rho (y - z)) :
    |(∑ x ∈ N.ballFinset hd R, f (toReal x))
        - ∫ y in ⋃ x ∈ N.ballFinset hd R, cell x, f y|
      ≤ L * N.cubeConst * ((N.latticeBall R).ncard : ℝ) := by
  classical
  set C := N.cubeConst with hCdef
  set W := normBall N (R + C) with hWdef
  have hcellW : ∀ x ∈ N.ballFinset hd R, cell x ⊆ W := by
    intro x hx
    exact N.cell_subset_normBall (mem_ballFinset.mp hx)
  have hUint : ∫ y in ⋃ x ∈ N.ballFinset hd R, cell x, f y
      = ∑ x ∈ N.ballFinset hd R, ∫ y in cell x, f y :=
    integral_biUnion_finset _ (fun i _ => measurableSet_cell i)
      (fun i _ j _ hij => cell_disjoint hij) (fun i hi => hint.mono_set (hcellW i hi))
  have hsub : ∀ x ∈ N.ballFinset hd R,
      ∫ y in cell x, (f (toReal x) - f y) = f (toReal x) - ∫ y in cell x, f y := by
    intro x hx
    have hfi : IntegrableOn f (cell x) := hint.mono_set (hcellW x hx)
    have hvol : volume.real (cell x) = 1 := by
      rw [Measure.real, volume_cell]; simp
    have hci : IntegrableOn (fun _ : Fin d → ℝ => f (toReal x)) (cell x) :=
      integrableOn_const (by rw [volume_cell]; exact ENNReal.one_ne_top)
    rw [integral_sub hci hfi, setIntegral_const, hvol, one_smul]
  have hterm : ∀ x ∈ N.ballFinset hd R,
      |∫ y in cell x, (f (toReal x) - f y)| ≤ L * C := by
    intro x hx
    have hcx : cell x ⊆ W := hcellW x hx
    have htx : N.rho (toReal x) ≤ R + C := hcx (toReal_mem_cell x)
    have hle : ∀ y ∈ cell x, |f (toReal x) - f y| ≤ L * C := by
      intro y hy
      have hyW : N.rho y ≤ R + C := hcx hy
      have hρ : N.rho (toReal x - y) ≤ C := N.rho_toReal_sub_le_cubeConst hy
      calc |f (toReal x) - f y| ≤ L * N.rho (toReal x - y) := hlip _ _ htx hyW
        _ ≤ L * C := mul_le_mul_of_nonneg_left hρ hL
    have hne : volume (cell x) ≠ ⊤ := by rw [volume_cell]; exact ENNReal.one_ne_top
    have hfi : IntegrableOn (fun y => |f (toReal x) - f y|) (cell x) :=
      (integrableOn_const hne).sub (hint.mono_set hcx) |>.abs
    have hconst : IntegrableOn (fun _ : Fin d → ℝ => L * C) (cell x) :=
      integrableOn_const hne
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ y in cell x, |f (toReal x) - f y|
        ≤ ∫ y in cell x, (L * C) := setIntegral_mono_on hfi hconst (measurableSet_cell x) hle
      _ = (volume (cell x)).toReal * (L * C) := setIntegral_const _
      _ = L * C := by rw [volume_cell]; simp
  have hstep : (∑ x ∈ N.ballFinset hd R, f (toReal x))
      - ∫ y in ⋃ x ∈ N.ballFinset hd R, cell x, f y
      = ∑ x ∈ N.ballFinset hd R, ∫ y in cell x, (f (toReal x) - f y) := by
    rw [hUint, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x hx => (hsub x hx).symm
  rw [hstep]
  calc |∑ x ∈ N.ballFinset hd R, ∫ y in cell x, (f (toReal x) - f y)|
      ≤ ∑ x ∈ N.ballFinset hd R, |∫ y in cell x, (f (toReal x) - f y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ N.ballFinset hd R, L * C := Finset.sum_le_sum hterm
    _ = L * C * ((N.latticeBall R).ncard : ℝ) := by
        rw [Finset.sum_const, card_ballFinset, nsmul_eq_mul]
        ring

/-- The Lebesgue measure of the shell `B_{R+C} \ B_{R-C}`. -/
theorem volume_shell (N : SourceNormData d) {R : ℝ} (hRC : N.cubeConst ≤ R) :
    volume (normBall N (R + N.cubeConst) \ normBall N (R - N.cubeConst))
      = ENNReal.ofReal ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d) := by
  have hsub : normBall N (R - N.cubeConst) ⊆ normBall N (R + N.cubeConst) :=
    N.monotone_normBall (by linarith [N.cubeConst_nonneg])
  rw [measure_sdiff hsub (measurableSet_normBall _ _).nullMeasurableSet
    (by rw [N.volume_normBall (by linarith [N.cubeConst_nonneg])]; exact ENNReal.ofReal_ne_top),
    N.volume_normBall (by linarith [N.cubeConst_nonneg]), N.volume_normBall (by linarith),
    ← ENNReal.ofReal_sub _ (by positivity)]

/-- Replacement of `∫_{B_R}` by `∫` over the union of the cells, at the cost of the shell. -/
theorem abs_setIntegral_shell_le (N : SourceNormData d) (hd : 0 < d)
    {f : (Fin d → ℝ) → ℝ} {R M : ℝ} (hM : 0 ≤ M) (hRC : N.cubeConst ≤ R)
    (hint : IntegrableOn f (normBall N (R + N.cubeConst)))
    (hbd : ∀ y : Fin d → ℝ, N.rho y ≤ R + N.cubeConst → |f y| ≤ M) :
    |(∫ y in normBall N R, f y)
        - (∫ y in ⋃ x ∈ N.ballFinset hd R, cell x, f y)|
      ≤ 2 * M * ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d) := by
  classical
  have hCW : 0 ≤ N.cubeConst := N.cubeConst_nonneg
  have hAmono : (normBall N (R - N.cubeConst) : Set (Fin d → ℝ)) ⊆ normBall N R :=
    N.monotone_normBall (by linarith)
  have hAW : (normBall N (R - N.cubeConst) : Set (Fin d → ℝ))
      ⊆ normBall N (R + N.cubeConst) :=
    N.monotone_normBall (by linarith)
  have hVW : (normBall N R : Set (Fin d → ℝ)) ⊆ normBall N (R + N.cubeConst) :=
    N.monotone_normBall (by linarith)
  have hUeq : (⋃ x ∈ N.latticeBall R, cell x)
      = ⋃ x ∈ N.ballFinset hd R, cell x := by
    ext y
    simp only [mem_iUnion, exists_prop, mem_ballFinset]
  have hAU : (normBall N (R - N.cubeConst) : Set (Fin d → ℝ))
      ⊆ ⋃ x ∈ N.ballFinset hd R, cell x := by
    rw [← hUeq]
    exact N.normBall_subset_iUnion_cell
  have hUW : (⋃ x ∈ N.ballFinset hd R, cell x) ⊆ normBall N (R + N.cubeConst) := by
    intro y hy
    simp only [mem_iUnion, exists_prop] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    exact N.cell_subset_normBall (mem_ballFinset.mp hx) hxy
  have hmeasA : MeasurableSet (normBall N (R - N.cubeConst) : Set (Fin d → ℝ)) :=
    measurableSet_normBall N _
  have hmeasU : MeasurableSet (⋃ x ∈ N.ballFinset hd R, cell x : Set (Fin d → ℝ)) :=
    Finset.measurableSet_biUnion _ (fun i _ => measurableSet_cell i)
  have hfA : IntegrableOn f (normBall N (R - N.cubeConst)) := hint.mono_set hAW
  have hfU : IntegrableOn f (⋃ x ∈ N.ballFinset hd R, cell x) := hint.mono_set hUW
  set IA : ℝ := ∫ y in normBall N (R - N.cubeConst), f y with hIA
  set IU : ℝ := ∫ y in ⋃ x ∈ N.ballFinset hd R, cell x, f y with hIU
  set IV : ℝ := ∫ y in normBall N R, f y with hIV
  set IU' : ℝ := ∫ y in (⋃ x ∈ N.ballFinset hd R, cell x) \ normBall N (R - N.cubeConst), f y
    with hIU'
  set IV' : ℝ := ∫ y in normBall N R \ normBall N (R - N.cubeConst), f y with hIV'
  have key1 : IA + IU' = IU := by
    have h := integral_inter_add_sdiff (f := f) (s := ⋃ x ∈ N.ballFinset hd R, cell x)
      (t := normBall N (R - N.cubeConst)) hmeasA hfU
    rw [Set.inter_eq_right.mpr hAU] at h
    rwa [← hIA, ← hIU', ← hIU] at h
  have key2 : IA + IV' = IV := by
    have h := integral_inter_add_sdiff (f := f) (s := normBall N R)
      (t := normBall N (R - N.cubeConst)) hmeasA (hint.mono_set hVW)
    rw [Set.inter_eq_right.mpr hAmono] at h
    rwa [← hIA, ← hIV', ← hIV] at h
  have hbound : ∀ S : Set (Fin d → ℝ), S ⊆ normBall N (R + N.cubeConst) →
      MeasurableSet S → IntegrableOn f S →
      |∫ y in S \ normBall N (R - N.cubeConst), f y|
        ≤ M * ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d) := by
    intro S hSW hS hfS
    have hsub : S \ normBall N (R - N.cubeConst)
        ⊆ normBall N (R + N.cubeConst) \ normBall N (R - N.cubeConst) :=
      Set.sdiff_subset_sdiff hSW (le_refl _)
    have hshellne : volume (normBall N (R + N.cubeConst) \ normBall N (R - N.cubeConst))
        ≠ ⊤ := by
      rw [N.volume_shell hRC]; exact ENNReal.ofReal_ne_top
    have hfi : IntegrableOn f (S \ normBall N (R - N.cubeConst)) :=
      hfS.mono_set Set.sdiff_subset
    have hconst : IntegrableOn (fun _ : Fin d → ℝ => M) (S \ normBall N (R - N.cubeConst)) :=
      integrableOn_const (ne_top_of_le_ne_top hshellne (measure_mono hsub))
    refine (abs_integral_le_integral_abs).trans ?_
    have h1 : ∫ y in S \ normBall N (R - N.cubeConst), |f y|
        ≤ ∫ y in S \ normBall N (R - N.cubeConst), M :=
      setIntegral_mono_on hfi.abs hconst (hS.diff hmeasA) (fun y hy => hbd y (hSW hy.1))
    have h2 : (volume (S \ normBall N (R - N.cubeConst))).toReal
        ≤ ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d) := by
      have hmono : volume (S \ normBall N (R - N.cubeConst))
          ≤ volume (normBall N (R + N.cubeConst) \ normBall N (R - N.cubeConst)) :=
        measure_mono hsub
      have h3 := ENNReal.toReal_mono hshellne hmono
      have hnonneg : (0 : ℝ) ≤ (R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d := by
        have h1 : (0 : ℝ) ≤ R - N.cubeConst := by linarith
        have h2 : R - N.cubeConst ≤ R + N.cubeConst := by linarith [N.cubeConst_nonneg]
        have h4 := pow_le_pow_left₀ h1 h2 d
        linarith
      rwa [N.volume_shell hRC, ENNReal.toReal_ofReal hnonneg] at h3
    calc ∫ y in S \ normBall N (R - N.cubeConst), |f y|
        ≤ ∫ y in S \ normBall N (R - N.cubeConst), M := h1
      _ = (volume (S \ normBall N (R - N.cubeConst))).toReal * M :=
          setIntegral_const (μ := volume) M
      _ ≤ ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d) * M :=
          mul_le_mul_of_nonneg_right h2 hM
      _ = M * ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d) := by ring
  have hkey : IV - IU = IV' - IU' := by linarith
  have hgoal : (∫ y in normBall N R, f y) - IU = IV' - IU' := by
    rw [← hIV]
    exact hkey
  rw [hgoal]
  have htri : |IV' - IU'| ≤ |IV'| + |IU'| := by
    calc |IV' - IU'| = |IV' + (-IU')| := by rw [sub_eq_add_neg]
      _ ≤ |IV'| + |-IU'| := abs_add_le _ _
      _ = |IV'| + |IU'| := by rw [abs_neg]
  have hb1 : |IV'| ≤ M * ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d) := by
    rw [hIV']
    exact hbound (normBall N R) hVW (measurableSet_normBall N _) (hint.mono_set hVW)
  have hb2 : |IU'| ≤ M * ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d) := by
    rw [hIU']
    exact hbound (⋃ x ∈ N.ballFinset hd R, cell x) hUW hmeasU hfU
  linarith

/-- **The lattice-ball Riemann sum comparison.**  The lattice sum of `f` over `B_R` differs
from the Lebesgue integral of `f` over `B_R` by at most the cell-discrepancy term plus twice the
mass of the shell `B_{R+C} \ B_{R-C}`. -/
theorem abs_sum_sub_setIntegral_le (N : SourceNormData d) (hd : 0 < d)
    {f : (Fin d → ℝ) → ℝ} {R L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hRC : N.cubeConst ≤ R)
    (hint : IntegrableOn f (normBall N (R + N.cubeConst)))
    (hlip : ∀ y z : Fin d → ℝ, N.rho y ≤ R + N.cubeConst → N.rho z ≤ R + N.cubeConst →
      |f y - f z| ≤ L * N.rho (y - z))
    (hbd : ∀ y : Fin d → ℝ, N.rho y ≤ R + N.cubeConst → |f y| ≤ M) :
    |(∑ x ∈ N.ballFinset hd R, f (toReal x)) - (∫ y in normBall N R, f y)|
      ≤ L * N.cubeConst * ((N.latticeBall R).ncard : ℝ)
        + 2 * M * ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d) := by
  have h1 := N.abs_sum_sub_unionIntegral_le hd hL hint hlip
  have h2 := N.abs_setIntegral_shell_le hd hM hRC hint hbd
  have hsplit : (∑ x ∈ N.ballFinset hd R, f (toReal x)) - (∫ y in normBall N R, f y)
      = ((∑ x ∈ N.ballFinset hd R, f (toReal x))
          - (∫ y in ⋃ x ∈ N.ballFinset hd R, cell x, f y))
        + ((∫ y in ⋃ x ∈ N.ballFinset hd R, cell x, f y)
          - (∫ y in normBall N R, f y)) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_sub_comm (∫ y in ⋃ x ∈ N.ballFinset hd R, cell x, f y)
    (∫ y in normBall N R, f y)]
  linarith

/-- `a^(n+1) - b^(n+1) ≤ (n+1)(a-b)a^n` for `0 ≤ b ≤ a`. -/
theorem pow_succ_sub_pow_succ_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (n : ℕ) :
    a ^ (n + 1) - b ^ (n + 1) ≤ ((n : ℝ) + 1) * (a - b) * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : 0 ≤ a := le_trans hb hba
    have h1 : a ^ (n + 1 + 1) - b ^ (n + 1 + 1)
        = a * (a ^ (n + 1) - b ^ (n + 1)) + b ^ (n + 1) * (a - b) := by ring
    have h2 : a * (a ^ (n + 1) - b ^ (n + 1))
        ≤ a * (((n : ℝ) + 1) * (a - b) * a ^ n) := mul_le_mul_of_nonneg_left ih ha
    have h3 : b ^ (n + 1) * (a - b) ≤ a ^ (n + 1) * (a - b) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hba (n + 1)) (by linarith)
    have h4 : a * (((n : ℝ) + 1) * (a - b) * a ^ n) + a ^ (n + 1) * (a - b)
        = ((n : ℝ) + 1 + 1) * (a - b) * a ^ (n + 1) := by
      rw [pow_succ]; ring
    rw [h1]
    calc a * (a ^ (n + 1) - b ^ (n + 1)) + b ^ (n + 1) * (a - b)
        ≤ a * (((n : ℝ) + 1) * (a - b) * a ^ n) + a ^ (n + 1) * (a - b) := by linarith
      _ = ((n : ℝ) + 1 + 1) * (a - b) * a ^ (n + 1) := h4
      _ = (((n + 1 : ℕ) : ℝ) + 1) * (a - b) * a ^ (n + 1) := by push_cast; ring

/-- The even directional monomial `⟨y,u⟩^{2m}` written without the inner-product API. -/
noncomputable def wmono {d : ℕ} (u : Fin d → ℝ) (m : ℕ) (z : Fin d → ℝ) : ℝ :=
  (∑ i, z i * u i) ^ (2 * m)

/-- `|⟨z,u⟩| ≤ (∑ᵢ‖uᵢ‖) ‖z‖`. -/
theorem abs_sum_mul_le {d : ℕ} (u z : Fin d → ℝ) :
    |∑ i, z i * u i| ≤ (∑ i, ‖u i‖) * ‖z‖ := by
  have h1 : |∑ i, z i * u i| ≤ ∑ i, |z i * u i| := Finset.abs_sum_le_sum_abs _ _
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin d)), |z i * u i| ≤ ‖z‖ * ‖u i‖ := by
    intro i _
    rw [← Real.norm_eq_abs, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm z i) (norm_nonneg _)
  calc |∑ i, z i * u i| ≤ ∑ i, |z i * u i| := h1
    _ ≤ ∑ i, ‖z‖ * ‖u i‖ := Finset.sum_le_sum h2
    _ = ‖z‖ * (∑ i, ‖u i‖) := by rw [Finset.mul_sum]
    _ = (∑ i, ‖u i‖) * ‖z‖ := by ring

/-- The monomial bound `|⟨y,u⟩^{2m}| ≤ ((∑‖uᵢ‖)·R')^{2m}` on `‖y‖ ≤ R'`. -/
theorem abs_wmono_le {d : ℕ} {u : Fin d → ℝ} {m : ℕ} {y : Fin d → ℝ} {R' : ℝ}
    (hy : ‖y‖ ≤ R') :
    |wmono u m y| ≤ ((∑ i, ‖u i‖) * R') ^ (2 * m) := by
  have hU : (0 : ℝ) ≤ ∑ i, ‖u i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have h1 : |∑ i, y i * u i| ≤ (∑ i, ‖u i‖) * R' := by
    refine (abs_sum_mul_le u y).trans ?_
    exact mul_le_mul_of_nonneg_left hy hU
  have h2 : |wmono u m y| = |∑ i, y i * u i| ^ (2 * m) := by
    rw [wmono, abs_pow]
  rw [h2]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 _

/-- The local Lipschitz bound for the monomial on `‖y‖, ‖z‖ ≤ R'`. -/
theorem abs_wmono_sub_le {d : ℕ} {u : Fin d → ℝ} {m : ℕ} {y z : Fin d → ℝ} {R' : ℝ}
    (hy : ‖y‖ ≤ R') (hz : ‖z‖ ≤ R') :
    |wmono u m y - wmono u m z|
      ≤ ((2 * m : ℕ) : ℝ) * ((∑ i, ‖u i‖) * R') ^ (2 * m - 1) * ((∑ i, ‖u i‖) * ‖y - z‖) := by
  have hU : (0 : ℝ) ≤ ∑ i, ‖u i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hA : |∑ i, y i * u i| ≤ (∑ i, ‖u i‖) * R' := (abs_sum_mul_le u y).trans
    (mul_le_mul_of_nonneg_left hy hU)
  have hB : |∑ i, z i * u i| ≤ (∑ i, ‖u i‖) * R' := (abs_sum_mul_le u z).trans
    (mul_le_mul_of_nonneg_left hz hU)
  have hmax : max |∑ i, y i * u i| |∑ i, z i * u i| ≤ (∑ i, ‖u i‖) * R' := max_le hA hB
  have hab : |∑ i, y i * u i - ∑ i, z i * u i| ≤ (∑ i, ‖u i‖) * ‖y - z‖ := by
    have heq : ∑ i, y i * u i - ∑ i, z i * u i = ∑ i, (y - z) i * u i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp [Pi.sub_apply]; ring
    rw [heq]
    exact abs_sum_mul_le u (y - z)
  rw [wmono]
  have key := abs_pow_sub_pow_le (∑ i, y i * u i) (∑ i, z i * u i) (2 * m)
  have hmono : max |∑ i, y i * u i| |∑ i, z i * u i| ^ (2 * m - 1)
      ≤ ((∑ i, ‖u i‖) * R') ^ (2 * m - 1) :=
    pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) hmax _
  calc |(∑ i, y i * u i) ^ (2 * m) - (∑ i, z i * u i) ^ (2 * m)|
      ≤ |∑ i, y i * u i - ∑ i, z i * u i| * ((2 * m : ℕ) : ℝ)
        * max |∑ i, y i * u i| |∑ i, z i * u i| ^ (2 * m - 1) := key
    _ ≤ ((∑ i, ‖u i‖) * ‖y - z‖) * ((2 * m : ℕ) : ℝ) * ((∑ i, ‖u i‖) * R') ^ (2 * m - 1) := by
        gcongr
    _ = ((2 * m : ℕ) : ℝ) * ((∑ i, ‖u i‖) * R') ^ (2 * m - 1) * ((∑ i, ‖u i‖) * ‖y - z‖) := by
        ring

/-- **Weighted lattice-ball Riemann-sum discrepancy.**  For the even directional monomial
`⟨y,u⟩^{2m}` the lattice sum over `B_R` differs from the Lebesgue integral over `B_R` by at most
the explicit cell term plus twice the shell mass, with all constants explicit in `R` and in the
norm data. -/
theorem latticeBall_wmono_discrepancy (N : SourceNormData d) (hd : 0 < d)
    (u : Fin d → ℝ) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ (∀ y : Fin d → ℝ, c * ‖y‖ ≤ N.rho y) ∧
      ∀ R : ℝ, max 1 N.cubeConst ≤ R →
        |(∑ x ∈ N.ballFinset hd R, wmono u m (toReal x))
            - (∫ y in normBall N R, wmono u m y)|
          ≤ (2 * (m : ℝ) * ((∑ i, ‖u i‖) / c)
                * (((∑ i, ‖u i‖) / c) * (R + N.cubeConst)) ^ (2 * m - 1))
              * N.cubeConst * ((N.latticeBall R).ncard : ℝ)
            + 2 * (((∑ i, ‖u i‖) / c) * (R + N.cubeConst)) ^ (2 * m)
              * ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d) := by
  obtain ⟨c, hc, hlow⟩ := N.exists_lower hd
  refine ⟨c, hc, hlow, ?_⟩
  intro R hR
  have hR1 : (1 : ℝ) ≤ R := le_trans (le_max_left _ _) hR
  have hRC : N.cubeConst ≤ R := le_trans (le_max_right _ _) hR
  have hRpos : (0 : ℝ) < R := lt_of_lt_of_le one_pos hR1
  set U : ℝ := ∑ i, ‖u i‖ with hUdef
  have hU : (0 : ℝ) ≤ U := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hUp : (0 : ℝ) ≤ U / c := div_nonneg hU hc.le
  have hRC0 : (0 : ℝ) ≤ R + N.cubeConst := by linarith [N.cubeConst_nonneg]
  have hK : (0 : ℝ) ≤ U / c * (R + N.cubeConst) := mul_nonneg hUp hRC0
  -- the sup-norm bound on the ball
  have hnorm : ∀ y : Fin d → ℝ, N.rho y ≤ R + N.cubeConst → ‖y‖ ≤ (R + N.cubeConst) / c := by
    intro y hy
    have h1 : c * ‖y‖ ≤ R + N.cubeConst := le_trans (hlow y) hy
    rw [le_div_iff₀ hc]
    linarith
  have hUeq : ∀ y : Fin d → ℝ, U * ((R + N.cubeConst) / c) = (U / c) * (R + N.cubeConst) := by
    intro y
    field_simp
  -- Lipschitz bound
  have hlip : ∀ y z : Fin d → ℝ, N.rho y ≤ R + N.cubeConst → N.rho z ≤ R + N.cubeConst →
      |wmono u m y - wmono u m z|
        ≤ (2 * (m : ℝ) * (U / c) * ((U / c) * (R + N.cubeConst)) ^ (2 * m - 1))
            * N.rho (y - z) := by
    intro y z hy hz
    have hy' : ‖y‖ ≤ (R + N.cubeConst) / c := hnorm y hy
    have hz' : ‖z‖ ≤ (R + N.cubeConst) / c := hnorm z hz
    have key := abs_wmono_sub_le (u := u) (m := m) (R' := (R + N.cubeConst) / c) hy' hz'
    have hdiff : ‖y - z‖ ≤ (1 / c) * N.rho (y - z) := by
      have h1 : c * ‖y - z‖ ≤ N.rho (y - z) := hlow (y - z)
      have h2 : ‖y - z‖ ≤ N.rho (y - z) / c := by
        rw [le_div_iff₀ hc]; linarith
      calc ‖y - z‖ ≤ N.rho (y - z) / c := h2
        _ = (1 / c) * N.rho (y - z) := by ring
    rw [hUeq y] at key
    calc |wmono u m y - wmono u m z|
        ≤ ((2 * m : ℕ) : ℝ) * ((U / c) * (R + N.cubeConst)) ^ (2 * m - 1)
            * (U * ‖y - z‖) := key
      _ ≤ ((2 * m : ℕ) : ℝ) * ((U / c) * (R + N.cubeConst)) ^ (2 * m - 1)
            * (U * ((1 / c) * N.rho (y - z))) := by gcongr
      _ = (2 * (m : ℝ) * (U / c) * ((U / c) * (R + N.cubeConst)) ^ (2 * m - 1))
            * N.rho (y - z) := by
          push_cast
          field_simp
  -- pointwise bound
  have hbd : ∀ y : Fin d → ℝ, N.rho y ≤ R + N.cubeConst →
      |wmono u m y| ≤ ((U / c) * (R + N.cubeConst)) ^ (2 * m) := by
    intro y hy
    have hy' : ‖y‖ ≤ (R + N.cubeConst) / c := hnorm y hy
    have key := abs_wmono_le (u := u) (m := m) hy'
    rwa [hUeq y] at key
  -- integrability on the ball
  have hint : IntegrableOn (wmono u m) (normBall N (R + N.cubeConst)) := by
    have hcont : Continuous fun y : Fin d → ℝ => (∑ i, y i * u i) ^ (2 * m) := by
      fun_prop
    refine IntegrableOn.of_bound (f := wmono u m) (s := normBall N (R + N.cubeConst)) ?_
      hcont.aestronglyMeasurable (((U / c) * (R + N.cubeConst)) ^ (2 * m)) ?_
    · rw [N.volume_normBall hRC0]; exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem (measurableSet_normBall N _)] with y hy
      rw [Real.norm_eq_abs]
      exact hbd y hy
  have hL : (0 : ℝ) ≤ 2 * (m : ℝ) * (U / c) * ((U / c) * (R + N.cubeConst)) ^ (2 * m - 1) := by
    have h1 : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ ((U / c) * (R + N.cubeConst)) ^ (2 * m - 1) := pow_nonneg hK _
    exact mul_nonneg (mul_nonneg h1 hUp) h2
  exact N.abs_sum_sub_setIntegral_le hd hL (pow_nonneg hK _) hRC hint hlip hbd

/-- **Homogeneity of the monomial integral**: `∫_{B_R} ⟨y,u⟩^{2m} = R^{d+2m} ∫_{B_1} ⟨z,u⟩^{2m}`,
the scaling normalisation used in the source. -/
theorem setIntegral_wmono_normBall (N : SourceNormData d) {R : ℝ} (hR : 0 < R)
    (u : Fin d → ℝ) (m : ℕ) :
    (∫ y in normBall N R, wmono u m y)
      = R ^ (d + 2 * m) * (∫ z in normBall N 1, wmono u m z) := by
  have h1 := Measure.setIntegral_comp_smul_of_pos (μ := volume) (f := wmono u m)
    (s := normBall N 1) hR
  rw [N.normBall_smul hR.le, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  have h2 : ∀ x : Fin d → ℝ, wmono u m (R • x) = R ^ (2 * m) * wmono u m x := by
    intro x
    have hsum : ∑ i, (R • x) i * u i = R * ∑ i, x i * u i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    simp only [wmono, hsum, mul_pow]
  simp only [h2] at h1
  rw [MeasureTheory.integral_const_mul, smul_eq_mul] at h1
  have hfin : R ^ d ≠ 0 := pow_ne_zero _ hR.ne'
  have key : (∫ y in normBall N R, wmono u m y)
      = R ^ d * (R ^ (2 * m) * (∫ z in normBall N 1, wmono u m z)) := by
    have h3 : (∫ y in normBall N R, wmono u m y)
        = R ^ d * ((R ^ d)⁻¹ * (∫ y in normBall N R, wmono u m y)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hfin, one_mul]
    rw [h3, ← h1]
  rw [key, ← mul_assoc, ← pow_add]

/-- **Lemma I.4.6, sharpened form**: for the general source norm of Definition I.1.3 with
unit-ball Lebesgue measure one, `|B_R| = R^d ± O(R^{d-1})`, with explicit constant. -/
theorem ncard_latticeBall_sub_pow_isBigO (N : SourceNormData d) (hd : 0 < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, max 1 N.cubeConst ≤ R →
      |((N.latticeBall R).ncard : ℝ) - R ^ d| ≤ K * R ^ (d - 1) := by
  have hC : (0 : ℝ) ≤ N.cubeConst := N.cubeConst_nonneg
  refine ⟨(d : ℝ) * (2 * N.cubeConst) * (1 + N.cubeConst) ^ (d - 1), ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ (d : ℝ) * (2 * N.cubeConst) := by positivity
    exact mul_nonneg h1 (pow_nonneg (by linarith) _)
  · intro R hR
    have hR1 : (1 : ℝ) ≤ R := le_trans (le_max_left _ _) hR
    have hRC : N.cubeConst ≤ R := le_trans (le_max_right _ _) hR
    have hCd0 : (0 : ℝ) ≤ R - N.cubeConst := by linarith
    have hle := N.ncard_latticeBall_le hd (by linarith)
    have hge := N.ncard_latticeBall_ge hd hRC
    have hmono : (R - N.cubeConst) ^ d ≤ R ^ d := pow_le_pow_left₀ hCd0 (by linarith) d
    have hmono2 : R ^ d ≤ (R + N.cubeConst) ^ d :=
      pow_le_pow_left₀ (by linarith) (by linarith) d
    have habs : |((N.latticeBall R).ncard : ℝ) - R ^ d|
        ≤ (R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d := by
      rw [abs_le]
      constructor <;> linarith
    refine habs.trans ?_
    have hshell : (R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d
        ≤ (d : ℝ) * (2 * N.cubeConst) * (R + N.cubeConst) ^ (d - 1) := by
      have hpow := pow_succ_sub_pow_succ_le (a := R + N.cubeConst) (b := R - N.cubeConst)
        hCd0 (by linarith) (d - 1)
      have hdd : d - 1 + 1 = d := Nat.sub_add_cancel hd
      rw [hdd] at hpow
      have hcast : (((d - 1 : ℕ)) : ℝ) + 1 = (d : ℝ) := by
        rw [Nat.cast_sub hd]
        norm_num
      rw [hcast] at hpow
      calc (R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d
          ≤ (d : ℝ) * ((R + N.cubeConst) - (R - N.cubeConst))
              * (R + N.cubeConst) ^ (d - 1) := hpow
        _ = (d : ℝ) * (2 * N.cubeConst) * (R + N.cubeConst) ^ (d - 1) := by ring
    refine hshell.trans ?_
    have hBR : R + N.cubeConst ≤ (1 + N.cubeConst) * R := by nlinarith
    calc (d : ℝ) * (2 * N.cubeConst) * (R + N.cubeConst) ^ (d - 1)
        ≤ (d : ℝ) * (2 * N.cubeConst) * (((1 + N.cubeConst) * R) ^ (d - 1)) := by
          have h0 : (0 : ℝ) ≤ (d : ℝ) * (2 * N.cubeConst) := by positivity
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hBR _) h0
      _ = (d : ℝ) * (2 * N.cubeConst) * ((1 + N.cubeConst) ^ (d - 1) * R ^ (d - 1)) := by
          rw [mul_pow]
      _ = ((d : ℝ) * (2 * N.cubeConst) * (1 + N.cubeConst) ^ (d - 1)) * R ^ (d - 1) := by ring

end SourceNormData

end LatticeBallRiemann





end LongRangePercolation


/-! ## Axiom audit of the exported capstones -/

set_option linter.hashCommand false in
#print axioms LongRangePercolation.LatticeBallRiemann.SourceNormData.ncard_latticeBall_le

set_option linter.hashCommand false in
#print axioms LongRangePercolation.LatticeBallRiemann.SourceNormData.ncard_latticeBall_ge

set_option linter.hashCommand false in
#print axioms LongRangePercolation.LatticeBallRiemann.SourceNormData.abs_sum_sub_setIntegral_le

set_option linter.hashCommand false in
#print axioms LongRangePercolation.LatticeBallRiemann.SourceNormData.latticeBall_wmono_discrepancy

set_option linter.hashCommand false in
#print axioms LongRangePercolation.LatticeBallRiemann.SourceNormData.setIntegral_wmono_normBall

set_option linter.hashCommand false in
#print axioms LongRangePercolation.LatticeBallRiemann.volume_biUnion_cell

set_option linter.hashCommand false in
#print axioms
  LongRangePercolation.LatticeBallRiemann.SourceNormData.ncard_latticeBall_sub_pow_isBigO
