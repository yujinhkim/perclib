/-
Accepted and independently rebuilt from Ultramath `smx44ymlk`, member `m8`.
Production review base `eb0e9de789cc7ac8f1e5c576092a3260e27d450e`;
reviewed scratch source `.ultramath/smx44ymlk/m8/Basic.lean`.

Arbitrary-dimensional finite-box centre geometry for Hutchcroft,
arXiv:2404.07276, Lemma 2.2 (random box exit decomposition).

This file proves the geometric inclusion and cardinality estimates only.  It
neither asserts the subsequent analytic induction nor a pointwise two-point
estimate.  In particular, it does not use the false centred-box betweenness
assertion recorded by `RandomBoxExit.betweenness_counterexample`.
-/
module

public import PercLib.CriticalLRP.Tightness.RandomBoxExit.Basic
public import PercLib.CriticalLRP.LatticeGeometry

/-!
# Arbitrary-dimensional random-box exit decomposition

The coordinate-cover estimate retains the exact lattice `l¹` displacement and
centre-box volume. This is not the arbitrary-norm display (2.1) or Theorem
I.2.14, whose analytic input and other constants remain open.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace PercLib.CriticalLRP.RandomBoxExit

open PercLib.CriticalLRP Orchestration FiniteVolume
open PercLib.Percolation.Bond

noncomputable section

/-- The translate of the ordinary `l∞` lattice box by `z`. -/
def translatedBox (d : ℕ) (z : Fin d → ℤ) (n : ℕ) : Finset (Fin d → ℤ) :=
  (box d n).image (fun y => y + z)

@[simp] theorem mem_translatedBox {d : ℕ} {z x : Fin d → ℤ} {n : ℕ} :
    x ∈ translatedBox d z n ↔ x - z ∈ box d n := by
  rw [translatedBox, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨x - z, h, by abel⟩

theorem card_translatedBox {d : ℕ} (z : Fin d → ℤ) (n : ℕ) :
    (translatedBox d z n).card = (2 * n + 1) ^ d := by
  rw [translatedBox, Finset.card_image_of_injective _ (add_left_injective z), card_box]

/-- Centres whose translated box contains `u` but not `v`. -/
def crossing (d m n : ℕ) (u v : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (box d m).filter (fun z => u ∈ translatedBox d z n ∧ v ∉ translatedBox d z n)

/-- The one-dimensional centre interval arising when `u` belongs to an interval
of radius `n` and `v` does not.  Unlike an alleged betweenness condition, this
statement remains valid when `u` and `z` lie on the same side of each other. -/
def exitInterval (n : ℕ) (u v : ℤ) : Finset ℤ :=
  if u ≤ v then Finset.Ico (u - (n : ℤ)) (v - (n : ℤ))
  else Finset.Ioc (v + (n : ℤ)) (u + (n : ℤ))

theorem mem_exitInterval_of_mem_of_not_mem {n : ℕ} {u v z : ℤ}
    (hu : -(n : ℤ) ≤ u - z ∧ u - z ≤ (n : ℤ))
    (hv : ¬ (-(n : ℤ) ≤ v - z ∧ v - z ≤ (n : ℤ))) :
    z ∈ exitInterval n u v := by
  have hv' : v - z < -(n : ℤ) ∨ (n : ℤ) < v - z := by omega
  by_cases huv : u ≤ v
  · simp only [exitInterval, huv, ↓reduceIte, Finset.mem_Ico]
    omega
  · have hvu : v ≤ u := le_of_not_ge huv
    simp only [exitInterval, huv, ↓reduceIte, Finset.mem_Ioc]
    omega

@[simp] theorem card_exitInterval (n : ℕ) (u v : ℤ) :
    (exitInterval n u v).card = (v - u).natAbs := by
  by_cases huv : u ≤ v
  · simp only [exitInterval, huv, ↓reduceIte, Int.card_Ico]
    have heq : v - (n : ℤ) - (u - (n : ℤ)) = v - u := by ring
    rw [heq]
    omega
  · have hvu : v ≤ u := le_of_not_ge huv
    simp only [exitInterval, huv, ↓reduceIte, Int.card_Ioc]
    have heq : u + (n : ℤ) - (v + (n : ℤ)) = u - v := by ring
    rw [heq]
    omega

/-- The coordinate-`i` part of the centre cover.  At `i` it is the exact exit
interval; at all other coordinates it is the centre box's coordinate interval. -/
def coordinateCover (d m n : ℕ) (u v : Fin d → ℤ) (i : Fin d) :
    Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j => if j = i then exitInterval n (u i) (v i)
    else Finset.Icc (-(m : ℤ)) (m : ℤ)

/-- Exact containment of a crossing centre in one of the coordinate covers.
The exceptional coordinate is one on which `v` leaves the translated box. -/
theorem mem_coordinateCover_of_mem_crossing {d m n : ℕ} {u v z : Fin d → ℤ}
    (hz : z ∈ crossing d m n u v) : ∃ i : Fin d, z ∈ coordinateCover d m n u v i := by
  classical
  rcases Finset.mem_filter.mp hz with ⟨hzbox, hu, hv⟩
  rw [mem_translatedBox] at hu hv
  have hu' : ∀ i, -(n : ℤ) ≤ u i - z i ∧ u i - z i ≤ (n : ℤ) := by
    intro i
    have hi := Fintype.mem_piFinset.mp hu i
    simpa [Pi.sub_apply] using hi
  have hzbox' : z ∈ Fintype.piFinset
      (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
    simpa only [box] using hzbox
  have hv' : ∃ i, ¬ (-(n : ℤ) ≤ v i - z i ∧ v i - z i ≤ (n : ℤ)) := by
    by_contra h
    push Not at h
    apply hv
    refine Fintype.mem_piFinset.mpr fun i => ?_
    simpa [Pi.sub_apply] using h i
  obtain ⟨i, hi⟩ := hv'
  refine ⟨i, Fintype.mem_piFinset.mpr fun j => ?_⟩
  by_cases hji : j = i
  · subst j
    simp only [↓reduceIte]
    exact mem_exitInterval_of_mem_of_not_mem (hu' i) hi
  · simp only [hji, ↓reduceIte, Finset.mem_Icc]
    have hj := Fintype.mem_piFinset.mp hzbox' j
    simpa using hj

/-- Exact cardinality of each coordinate cover.  One coordinate has exactly
`|v_i-u_i|` possibilities and the other `d-1` coordinates each have `2m+1`. -/
theorem card_coordinateCover (d m n : ℕ) (u v : Fin d → ℤ) (i : Fin d) :
    (coordinateCover d m n u v i).card =
      (v i - u i).natAbs * (2 * m + 1) ^ (d - 1) := by
  classical
  have hm : (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2 * m + 1 := by
    rw [Int.card_Icc]
    have h' : (m : ℤ) + 1 - (-(m : ℤ)) = ((2 * m + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [h', Int.toNat_natCast]
  rw [coordinateCover, Fintype.card_piFinset]
  simp only [apply_ite, card_exitInterval, hm]
  rw [Fintype.prod_eq_mul_prod_compl i]
  simp only [↓reduceIte]
  congr 1
  calc
    (∏ j ∈ ({i}ᶜ : Finset (Fin d)),
        if j = i then (v i - u i).natAbs else 2 * m + 1) =
        (2 * m + 1) ^ ({i}ᶜ : Finset (Fin d)).card := by
      apply Finset.prod_eq_pow_card
      intro j hj
      have hji : j ≠ i := by simpa using hj
      simp [hji]
    _ = (2 * m + 1) ^ (d - 1) := by
      rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

theorem zero_mem_box {d n : ℕ} : (0 : Fin d → ℤ) ∈ box d n := by
  rw [mem_box_iff, linfNorm_le_iff]
  simp

theorem zero_mem_translatedBox {d m n : ℕ} (hmn : m ≤ n) {z : Fin d → ℤ}
    (hz : z ∈ box d m) : (0 : Fin d → ℤ) ∈ translatedBox d z n := by
  rw [mem_translatedBox, mem_box_iff, linfNorm_le_iff]
  intro i
  have hi := linfNorm_le_iff.mp (mem_box_iff.mp hz) i
  have hmn' : (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast hmn
  simp only [Pi.zero_apply, Pi.sub_apply, zero_sub]
  rw [Int.natAbs_neg]
  omega

theorem mem_box_of_mem_translatedBox {d m n N : ℕ} (hnN : n + m ≤ N)
    {z x : Fin d → ℤ} (hz : z ∈ box d m) (hx : x ∈ translatedBox d z n) :
    x ∈ box d N := by
  rw [mem_translatedBox] at hx
  rw [mem_box_iff, linfNorm_le_iff]
  intro i
  have hzi := natAbs_le_iff_int.mp (linfNorm_le_iff.mp (mem_box_iff.mp hz) i)
  have hxi := natAbs_le_iff_int.mp (linfNorm_le_iff.mp (mem_box_iff.mp hx) i)
  rw [natAbs_le_iff_int]
  have hnN' : (n : ℤ) + (m : ℤ) ≤ (N : ℤ) := by exact_mod_cast hnN
  simp only [Pi.sub_apply] at hxi
  have hxeq : x i = (x - z) i + z i := by simp [Pi.sub_apply]
  omega

theorem mem_translatedBox_of_mem_box {d m n : ℕ} (hmn : 2 * m ≤ n)
    {z v : Fin d → ℤ} (hz : z ∈ box d m) (hv : v ∈ box d m) :
    v ∈ translatedBox d z n := by
  rw [mem_translatedBox, mem_box_iff, linfNorm_le_iff]
  intro i
  have hzi := natAbs_le_iff_int.mp (linfNorm_le_iff.mp (mem_box_iff.mp hz) i)
  have hvi := natAbs_le_iff_int.mp (linfNorm_le_iff.mp (mem_box_iff.mp hv) i)
  rw [natAbs_le_iff_int]
  have hmn' : 2 * (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast hmn
  simp only [Pi.sub_apply]
  omega

/-- Crossing centres are contained in the union of the coordinate covers. -/
theorem crossing_subset_biUnion (d m n : ℕ) (u v : Fin d → ℤ) :
    crossing d m n u v ⊆ Finset.univ.biUnion (coordinateCover d m n u v) := by
  intro z hz
  obtain ⟨i, hi⟩ := mem_coordinateCover_of_mem_crossing hz
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩

/-- The sharp finite-box centre multiplicity, with the codimension-one box
factor and the exact `l¹` displacement. -/
theorem card_crossing_le_l1 (d m n : ℕ) (u v : Fin d → ℤ) :
    (crossing d m n u v).card ≤
      (∑ i, (v i - u i).natAbs) * (2 * m + 1) ^ (d - 1) := by
  classical
  calc
    (crossing d m n u v).card ≤
        (Finset.univ.biUnion (coordinateCover d m n u v)).card :=
      Finset.card_le_card (crossing_subset_biUnion d m n u v)
    _ ≤ ∑ i : Fin d, (coordinateCover d m n u v i).card := by
      simpa using (Finset.card_biUnion_le
        (s := (Finset.univ : Finset (Fin d))) (t := coordinateCover d m n u v))
    _ = (∑ i, (v i - u i).natAbs) * (2 * m + 1) ^ (d - 1) := by
      simp_rw [card_coordinateCover, Finset.sum_mul]

/-- The centre multiplicity is also capped by the total centre-box volume. -/
theorem card_crossing_le_box (d m n : ℕ) (u v : Fin d → ℤ) :
    (crossing d m n u v).card ≤ (2 * m + 1) ^ d := by
  rw [← card_box (d := d) m]
  exact Finset.card_le_card (Finset.filter_subset (s := box d m)
    (p := fun z => u ∈ translatedBox d z n ∧ v ∉ translatedBox d z n))

/-- The two centre bounds simultaneously, in the form needed after averaging. -/
theorem card_crossing_le_min (d m n : ℕ) (u v : Fin d → ℤ) :
    (crossing d m n u v).card ≤ min
      ((∑ i, (v i - u i).natAbs) * (2 * m + 1) ^ (d - 1)) ((2 * m + 1) ^ d) :=
  le_min (card_crossing_le_l1 d m n u v) (card_crossing_le_box d m n u v)

/-- The `l¹` displacement is bounded by `d` times the existing `l∞` norm. -/
theorem sum_natAbs_sub_le_mul_linfNorm {d : ℕ} (u v : Fin d → ℤ) :
    (∑ i, (v i - u i).natAbs) ≤ d * linfNorm (v - u) := by
  calc
    (∑ i, (v i - u i).natAbs) ≤ ∑ _i : Fin d, linfNorm (v - u) := by
      apply Finset.sum_le_sum
      intro i _
      exact (linfNorm_le_iff (y := v - u) (n := linfNorm (v - u))).mp le_rfl i
    _ = d * linfNorm (v - u) := by simp

/-- Averaging over the centre box turns the geometric estimate into the
source-shaped cap `min 1 (l¹-displacement / (2m+1))`. -/
theorem normalized_crossing_card_le_min {d : ℕ} (hd : 1 ≤ d) (m n : ℕ)
    (u v : Fin d → ℤ) :
    (((box d m).card : ℕ) : ℝ≥0∞)⁻¹ * ((crossing d m n u v).card : ℝ≥0∞) ≤
      min 1 ((((2 * m + 1 : ℕ) : ℝ≥0∞)⁻¹) *
        (((∑ i, (v i - u i).natAbs : ℕ)) : ℝ≥0∞)) := by
  have hB0 : (((2 * m + 1 : ℕ) : ℝ≥0∞)) ≠ 0 := by positivity
  have hBtop : (((2 * m + 1 : ℕ) : ℝ≥0∞)) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hP0 : (((2 * m + 1) ^ (d - 1) : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hPtop : (((2 * m + 1) ^ (d - 1) : ℕ) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  have hpow : (2 * m + 1) ^ d = (2 * m + 1) ^ (d - 1) * (2 * m + 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [pow_succ]
  have hid (L : ℕ) :
      ((((2 * m + 1) ^ d : ℕ) : ℝ≥0∞)⁻¹) *
          ((L * (2 * m + 1) ^ (d - 1) : ℕ) : ℝ≥0∞) =
        (((2 * m + 1 : ℕ) : ℝ≥0∞)⁻¹) * (L : ℝ≥0∞) := by
    rw [hpow, Nat.cast_mul, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl hP0) (Or.inl hPtop)]
    calc
      (((2 * m + 1) ^ (d - 1) : ℕ) : ℝ≥0∞)⁻¹ *
            (((2 * m + 1 : ℕ) : ℝ≥0∞)⁻¹) *
          ((L : ℝ≥0∞) * (((2 * m + 1) ^ (d - 1) : ℕ) : ℝ≥0∞)) =
          (((2 * m + 1 : ℕ) : ℝ≥0∞)⁻¹) * (L : ℝ≥0∞) *
            (((((2 * m + 1) ^ (d - 1) : ℕ) : ℝ≥0∞)⁻¹) *
              (((2 * m + 1) ^ (d - 1) : ℕ) : ℝ≥0∞)) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hP0 hPtop, mul_one]
  rw [card_box]
  apply le_min
  · calc
      ((((2 * m + 1) ^ d : ℕ) : ℝ≥0∞)⁻¹) * ((crossing d m n u v).card : ℝ≥0∞) ≤
          (((2 * m + 1) ^ d : ℕ) : ℝ≥0∞)⁻¹ * (((2 * m + 1) ^ d : ℕ) : ℝ≥0∞) := by
        apply mul_le_mul' le_rfl
        exact_mod_cast card_crossing_le_box d m n u v
      _ = 1 := ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)
  · calc
      ((((2 * m + 1) ^ d : ℕ) : ℝ≥0∞)⁻¹) * ((crossing d m n u v).card : ℝ≥0∞) ≤
          (((2 * m + 1) ^ d : ℕ) : ℝ≥0∞)⁻¹ *
            (((∑ i, (v i - u i).natAbs) * (2 * m + 1) ^ (d - 1) : ℕ) : ℝ≥0∞) := by
        apply mul_le_mul' le_rfl
        exact_mod_cast card_crossing_le_l1 d m n u v
      _ = _ := hid _

/-- The explicit capped coefficient appearing in the normalized first-exit
decomposition has the same source-shaped upper bound. -/
theorem normalized_crossingMultiplier_le_min {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (u v : Fin d → ℤ) :
    ((((2 * m + 1) ^ d : ℕ) : ℝ≥0∞)⁻¹) *
        (min ((∑ i, (v i - u i).natAbs) * (2 * m + 1) ^ (d - 1))
          ((2 * m + 1) ^ d) : ℕ) ≤
      min 1 ((((2 * m + 1 : ℕ) : ℝ≥0∞)⁻¹) *
        (((∑ i, (v i - u i).natAbs : ℕ)) : ℝ≥0∞)) := by
  have hP0 : (((2 * m + 1) ^ (d - 1) : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hPtop : (((2 * m + 1) ^ (d - 1) : ℕ) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  have hpow : (2 * m + 1) ^ d = (2 * m + 1) ^ (d - 1) * (2 * m + 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [pow_succ]
  have hid (L : ℕ) :
      ((((2 * m + 1) ^ d : ℕ) : ℝ≥0∞)⁻¹) *
          ((L * (2 * m + 1) ^ (d - 1) : ℕ) : ℝ≥0∞) =
        (((2 * m + 1 : ℕ) : ℝ≥0∞)⁻¹) * (L : ℝ≥0∞) := by
    rw [hpow, Nat.cast_mul, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl hP0) (Or.inl hPtop)]
    calc
      (((2 * m + 1) ^ (d - 1) : ℕ) : ℝ≥0∞)⁻¹ *
            (((2 * m + 1 : ℕ) : ℝ≥0∞)⁻¹) *
          ((L : ℝ≥0∞) * (((2 * m + 1) ^ (d - 1) : ℕ) : ℝ≥0∞)) =
          (((2 * m + 1 : ℕ) : ℝ≥0∞)⁻¹) * (L : ℝ≥0∞) *
            (((((2 * m + 1) ^ (d - 1) : ℕ) : ℝ≥0∞)⁻¹) *
              (((2 * m + 1) ^ (d - 1) : ℕ) : ℝ≥0∞)) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hP0 hPtop, mul_one]
  apply le_min
  · calc
      ((((2 * m + 1) ^ d : ℕ) : ℝ≥0∞)⁻¹) *
          (min ((∑ i, (v i - u i).natAbs) * (2 * m + 1) ^ (d - 1))
            ((2 * m + 1) ^ d) : ℕ) ≤
          (((2 * m + 1) ^ d : ℕ) : ℝ≥0∞)⁻¹ * (((2 * m + 1) ^ d : ℕ) : ℝ≥0∞) := by
        apply mul_le_mul' le_rfl
        exact_mod_cast (min_le_right
          ((∑ i, (v i - u i).natAbs) * (2 * m + 1) ^ (d - 1)) ((2 * m + 1) ^ d))
      _ = 1 := ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)
  · calc
      ((((2 * m + 1) ^ d : ℕ) : ℝ≥0∞)⁻¹) *
          (min ((∑ i, (v i - u i).natAbs) * (2 * m + 1) ^ (d - 1))
            ((2 * m + 1) ^ d) : ℕ) ≤
          (((2 * m + 1) ^ d : ℕ) : ℝ≥0∞)⁻¹ *
            (((∑ i, (v i - u i).natAbs) * (2 * m + 1) ^ (d - 1) : ℕ) : ℝ≥0∞) := by
        apply mul_le_mul' le_rfl
        exact_mod_cast (min_le_left
          ((∑ i, (v i - u i).natAbs) * (2 * m + 1) ^ (d - 1)) ((2 * m + 1) ^ d))
      _ = _ := hid _

/-- **Arbitrary-dimensional random-box exit decomposition.**  This is the
literal uncut long-range law on `Fin d → ℤ`.  The centre multiplicity is capped
by both the exact `l¹`-displacement estimate and the centre-box volume. -/
theorem twoPointFunction_sum_translatedBox_le {d : ℕ} {J : Sym2 (Fin d → ℤ) → ℝ}
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) {m n N : ℕ}
    (hmn : m ≤ n) (hcentre : 2 * m ≤ n) (hnN : n + m ≤ N)
    {x : Fin d → ℤ} (hx : x ∉ box d N) :
    (∑ _z ∈ box d m, twoPointFunction J hJ β 0 x) ≤
      ∑ u ∈ box d N, ∑' v : Fin d → ℤ,
        (min ((∑ i, (v i - u i).natAbs) * (2 * m + 1) ^ (d - 1))
          ((2 * m + 1) ^ d) : ℕ) *
          (if v ∈ box d m then 0 else
            twoPointFunction J hJ β 0 u * ENNReal.ofReal ((β : ℝ) * J s(u, v)) *
              twoPointFunction J hJ β v x) := by
  have hprob : ∀ e : Sym2 (Fin d → ℤ),
      (unitInterval.toNNReal (bernoulliEdgeProb J hJ β e) : ℝ≥0∞) ≤
        ENNReal.ofReal ((β : ℝ) * J e) := by
    intro e
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, bernoulliEdgeProb_coe]
    apply ENNReal.ofReal_le_ofReal
    have h := Real.add_one_le_exp (-((β : ℝ) * J e))
    linarith
  let S : (Fin d → ℤ) → Finset (Fin d → ℤ) := fun z => translatedBox d z n
  let K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ≥0∞ := fun u v =>
    if v ∈ box d m then 0 else
      twoPointFunction J hJ β 0 u * ENNReal.ofReal ((β : ℝ) * J s(u, v)) *
        twoPointFunction J hJ β v x
  have hstep : ∀ z ∈ box d m, twoPointFunction J hJ β 0 x ≤
      ∑ u ∈ box d N, ∑' v : Fin d → ℤ, if u ∈ S z ∧ v ∉ S z then K u v else 0 := by
    intro z hz
    have h0 : (0 : Fin d → ℤ) ∈ S z := zero_mem_translatedBox hmn hz
    have hxS : x ∉ S z := by
      intro hzx
      exact hx (mem_box_of_mem_translatedBox hnN hz hzx)
    let q := bernoulliEdgeProb J hJ β
    have hfixed : tau q 0 x ≤ ∑ u ∈ S z, ∑' v : Fin d → ℤ,
        if v ∈ S z then 0 else
          tau q 0 u * ENNReal.ofReal ((β : ℝ) * J s(u, v)) * tau q v x := by
      refine (tau_le_firstExit q (S z) h0 hxS).trans
        (Finset.sum_le_sum fun u _ => ENNReal.tsum_le_tsum fun v => ?_)
      by_cases hv : v ∈ S z
      · simp [hv]
      · simp only [hv, ↓reduceIte]
        exact mul_le_mul' (mul_le_mul' le_rfl (hprob s(u, v))) le_rfl
    calc twoPointFunction J hJ β 0 x = tau q 0 x := rfl
      _ ≤ _ := hfixed
      _ = ∑ u ∈ S z, ∑' v : Fin d → ℤ, if u ∈ S z ∧ v ∉ S z then K u v else 0 := by
          refine Finset.sum_congr rfl fun u hu => tsum_congr fun v => ?_
          have huS : u ∈ S z := hu
          by_cases hv : v ∈ box d m
          · have hvS : v ∈ S z := mem_translatedBox_of_mem_box hcentre hz hv
            simp only [huS, hvS, not_true, and_false, ↓reduceIte, K]
          · by_cases hvS : v ∈ S z
            · simp only [huS, hvS, not_true, and_false, ↓reduceIte, K]
            · simp only [huS, hvS, not_false_eq_true, and_true, ↓reduceIte, K, hv,
                q, tau, twoPointFunction, longRangeMeasure, conn]
      _ ≤ ∑ u ∈ box d N, ∑' v : Fin d → ℤ, if u ∈ S z ∧ v ∉ S z then K u v else 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro u hu
            exact mem_box_of_mem_translatedBox hnN hz hu
          · intro u _ _
            exact zero_le
  calc (∑ z ∈ box d m, twoPointFunction J hJ β 0 x) ≤
        ∑ z ∈ box d m, ∑ u ∈ box d N, ∑' v : Fin d → ℤ,
          if u ∈ S z ∧ v ∉ S z then K u v else 0 :=
      Finset.sum_le_sum hstep
    _ = ∑ u ∈ box d N, ∑' v : Fin d → ℤ,
          ∑ z ∈ box d m, if u ∈ S z ∧ v ∉ S z then K u v else 0 :=
      sum_firstExit_eq (box d m) (box d N) S K
    _ = ∑ u ∈ box d N, ∑' v : Fin d → ℤ, ((crossing d m n u v).card : ℝ≥0∞) * K u v := by
      refine Finset.sum_congr rfl fun u _ => tsum_congr fun v => ?_
      rw [← Finset.sum_filter]
      change (∑ z ∈ crossing d m n u v, K u v) = _
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ box d N, ∑' v : Fin d → ℤ,
          (min ((∑ i, (v i - u i).natAbs) * (2 * m + 1) ^ (d - 1))
            ((2 * m + 1) ^ d) : ℕ) * K u v := by
      refine Finset.sum_le_sum fun u _ => ENNReal.tsum_le_tsum fun v => ?_
      apply mul_le_mul' _ le_rfl
      exact_mod_cast card_crossing_le_min d m n u v
    _ = _ := rfl

/-- Normalized arbitrary-dimensional decomposition.  The factor in front of
each exit edge is the capped centre multiplicity divided by `(2m+1)^d`, the
exact number of centres. -/
theorem twoPointFunction_average_translatedBox_le {d : ℕ} {J : Sym2 (Fin d → ℤ) → ℝ}
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) {m n N : ℕ}
    (hmn : m ≤ n) (hcentre : 2 * m ≤ n) (hnN : n + m ≤ N)
    {x : Fin d → ℤ} (hx : x ∉ box d N) :
    twoPointFunction J hJ β 0 x ≤
      ∑ u ∈ box d N, ∑' v : Fin d → ℤ,
        (((((2 * m + 1) ^ d : ℕ) : ℝ≥0∞)⁻¹) *
          (min ((∑ i, (v i - u i).natAbs) * (2 * m + 1) ^ (d - 1))
            ((2 * m + 1) ^ d) : ℕ)) *
          (if v ∈ box d m then 0 else
            twoPointFunction J hJ β 0 u * ENNReal.ofReal ((β : ℝ) * J s(u, v)) *
              twoPointFunction J hJ β v x) := by
  have h := twoPointFunction_sum_translatedBox_le hJ β hmn hcentre hnN hx
  have hleft : (∑ _z ∈ box d m, twoPointFunction J hJ β 0 x) =
      (((2 * m + 1) ^ d : ℕ) : ℝ≥0∞) * twoPointFunction J hJ β 0 x := by
    rw [Finset.sum_const, nsmul_eq_mul, card_box]
  rw [hleft] at h
  have hA0 : ((((2 * m + 1) ^ d : ℕ) : ℝ≥0∞)) ≠ 0 := by positivity
  have hAtop : ((((2 * m + 1) ^ d : ℕ) : ℝ≥0∞)) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcancel : twoPointFunction J hJ β 0 x =
      (((2 * m + 1) ^ d : ℕ) : ℝ≥0∞)⁻¹ *
        ((((2 * m + 1) ^ d : ℕ) : ℝ≥0∞) * twoPointFunction J hJ β 0 x) := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hA0 hAtop, one_mul]
  calc twoPointFunction J hJ β 0 x =
        (((2 * m + 1) ^ d : ℕ) : ℝ≥0∞)⁻¹ *
          ((((2 * m + 1) ^ d : ℕ) : ℝ≥0∞) * twoPointFunction J hJ β 0 x) := hcancel
    _ ≤ (((2 * m + 1) ^ d : ℕ) : ℝ≥0∞)⁻¹ *
          (∑ u ∈ box d N, ∑' v : Fin d → ℤ,
            (min ((∑ i, (v i - u i).natAbs) * (2 * m + 1) ^ (d - 1))
              ((2 * m + 1) ^ d) : ℕ) *
            (if v ∈ box d m then 0 else
              twoPointFunction J hJ β 0 u * ENNReal.ofReal ((β : ℝ) * J s(u, v)) *
                twoPointFunction J hJ β v x)) := mul_le_mul' le_rfl h
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun v => ?_
      ring

/-- The normalized arbitrary-dimensional decomposition at the source's own
critical parameter. -/
theorem twoPointFunction_average_translatedBox_le_critical {d : ℕ}
    {J : Sym2 (Fin d → ℤ) → ℝ} (hJ : ∀ e, 0 ≤ J e) {m n N : ℕ}
    (hmn : m ≤ n) (hcentre : 2 * m ≤ n) (hnN : n + m ≤ N)
    {x : Fin d → ℤ} (hx : x ∉ box d N) :
    twoPointFunction J hJ (criticalBeta J hJ) 0 x ≤
      ∑ u ∈ box d N, ∑' v : Fin d → ℤ,
        (((((2 * m + 1) ^ d : ℕ) : ℝ≥0∞)⁻¹) *
          (min ((∑ i, (v i - u i).natAbs) * (2 * m + 1) ^ (d - 1))
            ((2 * m + 1) ^ d) : ℕ)) *
          (if v ∈ box d m then 0 else
            twoPointFunction J hJ (criticalBeta J hJ) 0 u *
              ENNReal.ofReal (((criticalBeta J hJ : ℝ≥0) : ℝ) * J s(u, v)) *
              twoPointFunction J hJ (criticalBeta J hJ) v x) :=
  twoPointFunction_average_translatedBox_le hJ (criticalBeta J hJ) hmn hcentre hnN hx

/-- Source-shaped version with the averaged centre coefficient bounded by
`min 1 (l¹-displacement / (2m+1))`. -/
theorem twoPointFunction_average_translatedBox_le_l1Cap {d : ℕ}
    {J : Sym2 (Fin d → ℤ) → ℝ} (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) (hd : 1 ≤ d)
    {m n N : ℕ} (hmn : m ≤ n) (hcentre : 2 * m ≤ n) (hnN : n + m ≤ N)
    {x : Fin d → ℤ} (hx : x ∉ box d N) :
    twoPointFunction J hJ β 0 x ≤
      ∑ u ∈ box d N, ∑' v : Fin d → ℤ,
        (min 1 ((((2 * m + 1 : ℕ) : ℝ≥0∞)⁻¹) *
          (((∑ i, (v i - u i).natAbs : ℕ)) : ℝ≥0∞))) *
          (if v ∈ box d m then 0 else
            twoPointFunction J hJ β 0 u * ENNReal.ofReal ((β : ℝ) * J s(u, v)) *
              twoPointFunction J hJ β v x) := by
  have h := twoPointFunction_average_translatedBox_le hJ β hmn hcentre hnN hx
  refine h.trans (Finset.sum_le_sum fun u _ => ENNReal.tsum_le_tsum fun v => ?_)
  exact mul_le_mul' (normalized_crossingMultiplier_le_min hd m u v) le_rfl

/-- The `l¹`-cap version at `criticalBeta`. -/
theorem twoPointFunction_average_translatedBox_le_l1Cap_critical {d : ℕ}
    {J : Sym2 (Fin d → ℤ) → ℝ} (hJ : ∀ e, 0 ≤ J e) (hd : 1 ≤ d)
    {m n N : ℕ} (hmn : m ≤ n) (hcentre : 2 * m ≤ n) (hnN : n + m ≤ N)
    {x : Fin d → ℤ} (hx : x ∉ box d N) :
    twoPointFunction J hJ (criticalBeta J hJ) 0 x ≤
      ∑ u ∈ box d N, ∑' v : Fin d → ℤ,
        (min 1 ((((2 * m + 1 : ℕ) : ℝ≥0∞)⁻¹) *
          (((∑ i, (v i - u i).natAbs : ℕ)) : ℝ≥0∞))) *
          (if v ∈ box d m then 0 else
            twoPointFunction J hJ (criticalBeta J hJ) 0 u *
              ENNReal.ofReal (((criticalBeta J hJ : ℝ≥0) : ℝ) * J s(u, v)) *
              twoPointFunction J hJ (criticalBeta J hJ) v x) :=
  twoPointFunction_average_translatedBox_le_l1Cap hJ (criticalBeta J hJ) hd hmn hcentre hnN hx

example : (translatedBox 2 (fun _ => 0) 1).card = 9 := by
  rw [card_translatedBox]
  norm_num

example : (0 : Fin 2 → ℤ) ∈ crossing 2 0 1 0 (fun _ => 2) := by
  rw [crossing, Finset.mem_filter]
  refine ⟨?_, ?_, ?_⟩
  · rw [box_zero_eq_singleton]
    simp
  · rw [mem_translatedBox]
    simpa using (zero_mem_box (d := 2) (n := 1))
  · rw [mem_translatedBox]
    simp only [sub_zero]
    intro h
    have hi := linfNorm_le_iff.mp (mem_box_iff.mp h) ⟨0, by norm_num⟩
    norm_num at hi

end

end PercLib.CriticalLRP.RandomBoxExit

#print axioms PercLib.CriticalLRP.RandomBoxExit.card_exitInterval
#print axioms PercLib.CriticalLRP.RandomBoxExit.mem_coordinateCover_of_mem_crossing
#print axioms PercLib.CriticalLRP.RandomBoxExit.card_coordinateCover
#print axioms PercLib.CriticalLRP.RandomBoxExit.card_crossing_le_l1
#print axioms PercLib.CriticalLRP.RandomBoxExit.card_crossing_le_min
#print axioms PercLib.CriticalLRP.RandomBoxExit.normalized_crossing_card_le_min
#print axioms PercLib.CriticalLRP.RandomBoxExit.normalized_crossingMultiplier_le_min
#print axioms PercLib.CriticalLRP.RandomBoxExit.twoPointFunction_sum_translatedBox_le
#print axioms PercLib.CriticalLRP.RandomBoxExit.twoPointFunction_average_translatedBox_le
#print axioms PercLib.CriticalLRP.RandomBoxExit.twoPointFunction_average_translatedBox_le_critical
#print axioms PercLib.CriticalLRP.RandomBoxExit.twoPointFunction_average_translatedBox_le_l1Cap
#print axioms
  PercLib.CriticalLRP.RandomBoxExit.twoPointFunction_average_translatedBox_le_l1Cap_critical
