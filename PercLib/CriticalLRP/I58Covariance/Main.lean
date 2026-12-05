/-
# Lemma I.5.8: separated covariance and connected weighted remainders

Proof layer for `I58Covariance/Basic.lean`.
-/
module

public import PercLib.CriticalLRP.I58Covariance.Basic

/-! Sharp two-cluster covariance, weighted connected transport, and signed
I.5.8 cross-remainder bounds. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I58Covariance

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.I58FluxTransport

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Countable V]

/-- The cluster-coordinate separated event is exactly the `apartSet` of the
proved Lemma I.2.2 interface. -/
theorem pairDisjSet_eq_canonicalApartSet (o x y z : V) :
    pairDisjSet o x y z = apartSet o x y z := by
  ext ω
  simp only [pairDisjSet, apartSet, connSet, Set.mem_inter_iff, Set.mem_compl_iff,
    Set.mem_ofPred_eq]
  tauto

/-- Rotating the four terminals does not change the all-connected event. -/
theorem pairAllSet_rotate (o x y z : V) :
    pairAllSet o x y z = pairAllSet y z o x := by
  ext ω
  constructor
  · rintro ⟨⟨hox, hoy⟩, hoz⟩
    exact ⟨⟨connects_trans (connects_symm hoy) hoz, connects_symm hoy⟩,
      connects_trans (connects_symm hoy) hox⟩
  · rintro ⟨⟨hyz, hyo⟩, hyx⟩
    exact ⟨⟨connects_trans (connects_symm hyo) hyx, connects_symm hyo⟩,
      connects_trans (connects_symm hyo) hyz⟩

/-- Swapping the two noncentral leaves does not change the all-connected event. -/
theorem pairAllSet_swap_leaves (o x y z : V) :
    pairAllSet o x y z = pairAllSet o z y x := by
  ext ω
  constructor <;> rintro ⟨⟨hox, hoy⟩, hoz⟩ <;> exact ⟨⟨hoz, hoy⟩, hox⟩


/-- Cluster-membership form of `pairAllSet`. -/
theorem pairAllSet_eq_cluster (o x y z : V) :
    pairAllSet o x y z = {ω : Config V |
      x ∈ Percolation.Bond.cluster ω o ∧ y ∈ Percolation.Bond.cluster ω o ∧
        z ∈ Percolation.Bond.cluster ω o} := by
  ext ω
  simp only [pairAllSet, connSet, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Percolation.Bond.mem_cluster_iff]
  tauto

/-- The three weighted cluster indicators select the four-point event. -/
theorem indicator_pairAllSet_spatial (q : V → ℝ) (o x y z : V) (ω : Config V) :
    (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y *
        ((Percolation.Bond.cluster ω o).indicator
            (fun _ => ENNReal.ofReal (q x)) x *
          (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) z) =
      (pairAllSet o x y z).indicator (fun _ => ENNReal.ofReal (q x)) ω := by
  rw [pairAllSet_eq_cluster]
  by_cases hx : x ∈ Percolation.Bond.cluster ω o <;>
    by_cases hy : y ∈ Percolation.Bond.cluster ω o <;>
    by_cases hz : z ∈ Percolation.Bond.cluster ω o <;>
    simp [hx, hy, hz, Set.mem_ofPred_eq]

/-- Product of cluster volume and an arbitrary spatial moment as a double sum. -/
theorem clusterVol_mul_spatialMomentENN (q : V → ℝ) (o : V) (ω : Config V) :
    clusterVol ω o * spatialMomentENN q o ω = ∑' x, ∑' z,
      (Percolation.Bond.cluster ω o).indicator (fun _ => ENNReal.ofReal (q x)) x *
        (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) z := by
  calc
    clusterVol ω o * spatialMomentENN q o ω =
        (∑' z, (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) z) *
          spatialMomentENN q o ω := by rw [clusterVol_eq_tsum]
    _ = ∑' z, (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) z *
          spatialMomentENN q o ω := ENNReal.tsum_mul_right.symm
    _ = ∑' z, ∑' x, (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) z *
          (Percolation.Bond.cluster ω o).indicator (fun _ => ENNReal.ofReal (q x)) x := by
      refine tsum_congr fun z => ?_
      rw [spatialMomentENN, ← ENNReal.tsum_mul_left]
      rfl
    _ = ∑' x, ∑' z,
        (Percolation.Bond.cluster ω o).indicator (fun _ => ENNReal.ofReal (q x)) x *
          (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) z := by
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun x => tsum_congr fun z => mul_comm _ _

/-- A fixed-`y` slice of the four-point connected `q(x)` majorant. -/
theorem lintegral_pairAll_spatial (π : Sym2 V → unitInterval) (q : V → ℝ) (o y : V) :
    (∫⁻ ω, (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y *
        (clusterVol ω o * spatialMomentENN q o ω) ∂(edgeMeasure π)) =
      ∑' x, ∑' z, edgeMeasure π (pairAllSet o x y z) * ENNReal.ofReal (q x) := by
  have hpt : ∀ ω : Config V,
      (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y *
          (clusterVol ω o * spatialMomentENN q o ω) =
        ∑' x, ∑' z,
          (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y *
            ((Percolation.Bond.cluster ω o).indicator
                (fun _ => ENNReal.ofReal (q x)) x *
              (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) z) := by
    intro ω
    rw [clusterVol_mul_spatialMomentENN, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun x => by rw [← ENNReal.tsum_mul_left]
  have hmeas : ∀ x z : V, Measurable fun ω : Config V =>
      (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y *
        ((Percolation.Bond.cluster ω o).indicator
            (fun _ => ENNReal.ofReal (q x)) x *
          (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) z) := by
    intro x z
    exact (measurable_const.indicator (measurableSet_cluster_mem o y)).mul
      ((measurable_const.indicator (measurableSet_cluster_mem o x)).mul
        (measurable_const.indicator (measurableSet_cluster_mem o z)))
  calc
    (∫⁻ ω, (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y *
        (clusterVol ω o * spatialMomentENN q o ω) ∂(edgeMeasure π)) =
      ∫⁻ ω, ∑' x, ∑' z,
        (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y *
          ((Percolation.Bond.cluster ω o).indicator
              (fun _ => ENNReal.ofReal (q x)) x *
            (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) z)
        ∂(edgeMeasure π) := by simp only [hpt]
    _ = ∑' x, ∫⁻ ω, ∑' z,
        (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y *
          ((Percolation.Bond.cluster ω o).indicator
              (fun _ => ENNReal.ofReal (q x)) x *
            (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) z)
        ∂(edgeMeasure π) := by
      refine lintegral_tsum fun x => ?_
      exact (Measurable.tsum fun z => hmeas x z).aemeasurable
    _ = ∑' x, ∑' z, ∫⁻ ω,
        (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y *
          ((Percolation.Bond.cluster ω o).indicator
              (fun _ => ENNReal.ofReal (q x)) x *
            (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) z)
        ∂(edgeMeasure π) := by
      exact tsum_congr fun x => lintegral_tsum fun z => (hmeas x z).aemeasurable
    _ = ∑' x, ∑' z, edgeMeasure π (pairAllSet o x y z) * ENNReal.ofReal (q x) := by
      refine tsum_congr fun x => tsum_congr fun z => ?_
      calc
        (∫⁻ ω, (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y *
            ((Percolation.Bond.cluster ω o).indicator
                (fun _ => ENNReal.ofReal (q x)) x *
              (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) z)
            ∂(edgeMeasure π)) =
            ∫⁻ ω, (pairAllSet o x y z).indicator
              (fun _ => ENNReal.ofReal (q x)) ω ∂(edgeMeasure π) :=
          lintegral_congr fun ω => indicator_pairAllSet_spatial q o x y z ω
        _ = ENNReal.ofReal (q x) * edgeMeasure π (pairAllSet o x y z) :=
          lintegral_indicator_const (measurableSet_pairAllSet o x y z) _
        _ = _ := mul_comm _ _


/-- A constant spatial weight is the corresponding multiple of cluster volume. -/
theorem spatialMomentENN_const (c : ℝ) (o : V) (ω : Config V) :
    spatialMomentENN (fun _ => c) o ω = ENNReal.ofReal c * clusterVol ω o := by
  rw [spatialMomentENN, clusterVol_eq_tsum, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ cluster ω o <;> simp [hx]

/-- Fixed-`y` slice of the four-point connected `q(z-y)` majorant. -/
theorem lintegral_pairAll_relative [Sub V] (π : Sym2 V → unitInterval) (q : V → ℝ) (o y : V) :
    (∫⁻ ω, (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y *
        (spatialMomentENN (fun z => q (z - y)) o ω * clusterVol ω o) ∂(edgeMeasure π)) =
      ∑' x, ∑' z, edgeMeasure π (pairAllSet o x y z) * ENNReal.ofReal (q (z - y)) := by
  calc
    (∫⁻ ω, (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y *
        (spatialMomentENN (fun z => q (z - y)) o ω * clusterVol ω o) ∂(edgeMeasure π)) =
      ∫⁻ ω, (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y *
        (clusterVol ω o * spatialMomentENN (fun z => q (z - y)) o ω) ∂(edgeMeasure π) := by
      refine lintegral_congr fun ω => ?_
      rw [mul_comm (clusterVol ω o)]
    _ = ∑' a, ∑' b, edgeMeasure π (pairAllSet o a y b) * ENNReal.ofReal (q (a - y)) :=
      lintegral_pairAll_spatial π (fun a => q (a - y)) o y
    _ = ∑' x, ∑' z, edgeMeasure π (pairAllSet o x y z) * ENNReal.ofReal (q (z - y)) := by
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun x => tsum_congr fun z => by rw [pairAllSet_swap_leaves]

/-- Fixed-`y` slice of the four-point connected `q(y)` majorant. -/
theorem lintegral_pairAll_at_root (π : Sym2 V → unitInterval) (q : V → ℝ) (o y : V) :
    (∫⁻ ω, (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y *
        (clusterVol ω o ^ 2 * ENNReal.ofReal (q y)) ∂(edgeMeasure π)) =
      ∑' x, ∑' z, edgeMeasure π (pairAllSet o x y z) * ENNReal.ofReal (q y) := by
  calc
    (∫⁻ ω, (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y *
        (clusterVol ω o ^ 2 * ENNReal.ofReal (q y)) ∂(edgeMeasure π)) =
      ∫⁻ ω, (Percolation.Bond.cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y *
        (clusterVol ω o * spatialMomentENN (fun _ => q y) o ω) ∂(edgeMeasure π) := by
      refine lintegral_congr fun ω => ?_
      rw [spatialMomentENN_const]
      ring
    _ = ∑' x, ∑' z, edgeMeasure π (pairAllSet o x y z) * ENNReal.ofReal (q y) :=
      lintegral_pairAll_spatial π (fun _ => q y) o y


/-- Preimage of the all-connected event under lattice translation. -/
theorem pairAllSet_shift_preimage {d : ℕ} (o x y z t : Lat d) :
    shiftConfig t ⁻¹' pairAllSet o x y z =
      pairAllSet (o - t) (x - t) (y - t) (z - t) := by
  ext ω
  change ((Connects (shiftConfig t ω) o x ∧ Connects (shiftConfig t ω) o y) ∧
    Connects (shiftConfig t ω) o z) ↔ _
  have hx : Connects (shiftConfig t ω) o x ↔ Connects ω (o - t) (x - t) := by
    simpa using connects_shiftConfig_iff t ω (o - t) (x - t)
  have hy : Connects (shiftConfig t ω) o y ↔ Connects ω (o - t) (y - t) := by
    simpa using connects_shiftConfig_iff t ω (o - t) (y - t)
  have hz : Connects (shiftConfig t ω) o z ↔ Connects ω (o - t) (z - t) := by
    simpa using connects_shiftConfig_iff t ω (o - t) (z - t)
  rw [hx, hy, hz, pairAllSet_eq_cluster]
  simp only [Set.mem_ofPred_eq, Percolation.Bond.mem_cluster_iff,
    Percolation.Bond.mem_conn_iff]
  tauto

/-- A finite `ENNReal` absolute double sum controls the signed real double sum.
No equality is asserted when the dominating sum is `⊤`. -/
theorem abs_tsum_tsum_le_of_sum_ofReal_abs_ne_top {α β : Type*} (f : α → β → ℝ)
    (h : (∑' a, ∑' b, ENNReal.ofReal |f a b|) ≠ ⊤) :
    |∑' a, ∑' b, f a b| ≤ (∑' a, ∑' b, ENNReal.ofReal |f a b|).toReal := by
  have hprod : (∑' p : α × β, ENNReal.ofReal |f p.1 p.2|) ≠ ⊤ := by
    rw [ENNReal.tsum_prod']
    exact h
  have habs : Summable fun p : α × β => |f p.1 p.2| := by
    have hs := ENNReal.summable_toReal hprod
    exact hs.congr fun p => ENNReal.toReal_ofReal (abs_nonneg _)
  have hsum : Summable fun p : α × β => f p.1 p.2 := Summable.of_abs habs
  calc
    |∑' a, ∑' b, f a b| = ‖∑' p : α × β, f p.1 p.2‖ := by
      rw [Real.norm_eq_abs]
      exact congrArg abs hsum.tsum_prod.symm
    _ ≤ ∑' p : α × β, ‖f p.1 p.2‖ := norm_tsum_le_tsum_norm hsum.norm
    _ = ∑' p : α × β, (ENNReal.ofReal |f p.1 p.2|).toReal := by
      exact tsum_congr fun p => by rw [Real.norm_eq_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
    _ = (∑' p : α × β, ENNReal.ofReal |f p.1 p.2|).toReal :=
      (ENNReal.tsum_toReal_eq fun p => ENNReal.ofReal_ne_top).symm
    _ = (∑' a, ∑' b, ENNReal.ofReal |f a b|).toReal := by rw [ENNReal.tsum_prod']

namespace SourceModelData

variable (M : SourceModelData)

/-- Translation covariance of the all-connected probability at the cutoff law. -/
theorem cutLaw_pairAllSet_sub (r : ℝ) (o x y z t : M.V) :
    M.cutLaw r (pairAllSet o x y z) =
      M.cutLaw r (pairAllSet (o - t) (x - t) (y - t) (z - t)) := by
  calc
    M.cutLaw r (pairAllSet o x y z) =
        (M.cutLaw r).map (shiftConfig t) (pairAllSet o x y z) :=
      congrArg (fun ν => ν (pairAllSet o x y z)) (M.cutLaw_map_shiftConfig r t).symm
    _ = M.cutLaw r (shiftConfig t ⁻¹' pairAllSet o x y z) :=
      Measure.map_apply (measurable_shiftConfig t) (measurableSet_pairAllSet o x y z)
    _ = _ := by rw [pairAllSet_shift_preimage]

/-- The relative second half at `y` is the absolute first half at `-y`. -/
theorem connectedZ_eq_connectedX_neg (r : ℝ) (u : Fin M.d → ℝ) (y : M.V) :
    connectedZ M r u y = connectedX M r u (-y) := by
  calc
    connectedZ M r u y = ∑' x, ∑' z,
        M.cutLaw r (pairAllSet (0 : M.V) x y z) * qWeight u (z - y) := rfl
    _ = ∑' x, ∑' z, M.cutLaw r
        (pairAllSet (-y) (x - y) 0 (z - y)) * qWeight u (z - y) := by
      refine tsum_congr fun x => tsum_congr fun z => ?_
      exact congrArg (fun a => a * qWeight u (z - y))
        (by simpa using cutLaw_pairAllSet_sub M r (0 : M.V) x y z y)
    _ = ∑' b, ∑' z, M.cutLaw r
        (pairAllSet (-y) ((b + y) - y) 0 (z - y)) * qWeight u (z - y) := by
      symm
      exact Equiv.tsum_eq (Equiv.addRight y) (fun x => ∑' z,
        M.cutLaw r (pairAllSet (-y) (x - y) 0 (z - y)) * qWeight u (z - y))
    _ = ∑' b, ∑' z, M.cutLaw r
        (pairAllSet (-y) b 0 (z - y)) * qWeight u (z - y) := by
      simp only [add_sub_cancel_right]
    _ = ∑' b, ∑' a, M.cutLaw r (pairAllSet (-y) b 0 a) * qWeight u a := by
      refine tsum_congr fun b => ?_
      calc
        (∑' z, M.cutLaw r (pairAllSet (-y) b 0 (z - y)) * qWeight u (z - y)) =
            ∑' a, M.cutLaw r (pairAllSet (-y) b 0 ((a + y) - y)) *
              qWeight u ((a + y) - y) := by
          symm
          exact Equiv.tsum_eq (Equiv.addRight y) (fun z =>
            M.cutLaw r (pairAllSet (-y) b 0 (z - y)) * qWeight u (z - y))
        _ = ∑' a, M.cutLaw r (pairAllSet (-y) b 0 a) * qWeight u a := by
          simp only [add_sub_cancel_right]
    _ = ∑' a, ∑' b, M.cutLaw r (pairAllSet (0 : M.V) a (-y) b) * qWeight u a := by
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun a => tsum_congr fun b => by rw [pairAllSet_rotate]
    _ = connectedX M r u (-y) := rfl

/-- The closed source ball is invariant under point reflection. -/
theorem ballWeight_neg (r : ℝ) (y : M.V) :
    ballWeight M.S.ρ r (-y) = ballWeight M.S.ρ r y := by
  have hvec : toVec (-y) = -toVec y := by
    funext i
    simp [toVec]
  change (if M.S.ρ (toVec (-y)) ≤ r then 1 else 0) =
    (if M.S.ρ (toVec y) ≤ r then 1 else 0)
  rw [hvec, M.S.ρ_neg]

/-- The summed relative connected majorant equals the summed absolute one on the
actual closed source ball. -/
theorem tsum_ballWeight_connectedZ (r : ℝ) (u : Fin M.d → ℝ) :
    (∑' y, ballWeight M.S.ρ r y * connectedZ M r u y) =
      ∑' y, ballWeight M.S.ρ r y * connectedX M r u y := by
  calc
    (∑' y, ballWeight M.S.ρ r y * connectedZ M r u y) =
        ∑' y, ballWeight M.S.ρ r y * connectedX M r u (-y) := by
      exact tsum_congr fun y => by rw [connectedZ_eq_connectedX_neg]
    _ = ∑' y, ballWeight M.S.ρ r (-y) * connectedX M r u y := by
      simpa only [Equiv.neg_apply, neg_neg] using
        (Equiv.tsum_eq (Equiv.neg M.V)
          (fun y => ballWeight M.S.ρ r (-y) * connectedX M r u y))
    _ = ∑' y, ballWeight M.S.ρ r y * connectedX M r u y := by
      exact tsum_congr fun y => by rw [ballWeight_neg]

/-- Exact cluster-expectation form of `connectedX`. -/
theorem connectedX_eq_lintegral (r : ℝ) (u : Fin M.d → ℝ) (y : M.V) :
    connectedX M r u y =
      ∫⁻ ω, (Percolation.Bond.cluster ω 0).indicator (fun _ => (1 : ℝ≥0∞)) y *
        (clusterVol ω 0 * spatialMomentENN (fun x => dotR u x ^ 2) 0 ω) ∂(M.cutLaw r) := by
  change (∑' x, ∑' z, edgeMeasure (M.cutProb r) (pairAllSet (0 : M.V) x y z) *
    ENNReal.ofReal (dotR u x ^ 2)) = _
  exact (lintegral_pairAll_spatial (M.cutProb r) (fun x => dotR u x ^ 2) 0 y).symm

/-- Exact cluster-expectation form of `connectedZ`. -/
theorem connectedZ_eq_lintegral (r : ℝ) (u : Fin M.d → ℝ) (y : M.V) :
    connectedZ M r u y =
      ∫⁻ ω, (Percolation.Bond.cluster ω 0).indicator (fun _ => (1 : ℝ≥0∞)) y *
        (spatialMomentENN (fun z => dotR u (z - y) ^ 2) 0 ω * clusterVol ω 0)
        ∂(M.cutLaw r) := by
  change (∑' x, ∑' z, edgeMeasure (M.cutProb r) (pairAllSet (0 : M.V) x y z) *
    ENNReal.ofReal (dotR u (z - y) ^ 2)) = _
  exact (lintegral_pairAll_relative (M.cutProb r) (fun x => dotR u x ^ 2) 0 y).symm

/-- The ball weight times a root-cluster indicator is the windowed indicator. -/
theorem ballWeight_mul_cluster_indicator (r : ℝ) (ω : Config M.V) (y : M.V) :
    ballWeight M.S.ρ r y *
        (Percolation.Bond.cluster ω 0).indicator (fun _ => (1 : ℝ≥0∞)) y =
      ((Percolation.Bond.cluster ω 0) ∩ M.ball r).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  have hball : y ∈ M.ball r ↔ M.S.ρ (toVec y) ≤ r := Iff.rfl
  have hvec : (fun i => (y i : ℝ)) = toVec y := rfl
  by_cases hc : y ∈ Percolation.Bond.cluster ω (0 : M.V) <;>
    by_cases hb : M.S.ρ (toVec y) ≤ r <;>
    simp [ballWeight, hvec, hball, hc, hb]

/-- The `q(x)` connected majorant summed over the source ball is exactly the
mixed cluster/window/spatial expectation of I.5.8. -/
theorem tsum_ballWeight_connectedX_eq (r : ℝ) (u : Fin M.d → ℝ) :
    (∑' y, ballWeight M.S.ρ r y * connectedX M r u y) =
      ∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
        spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r) := by
  have hper : ∀ y : M.V, Measurable fun ω : Config M.V =>
      (Percolation.Bond.cluster ω 0).indicator (fun _ => (1 : ℝ≥0∞)) y *
        (clusterVol ω 0 * spatialMomentENN (fun x => dotR u x ^ 2) 0 ω) := by
    intro y
    exact (measurable_const.indicator (measurableSet_cluster_mem 0 y)).mul
      ((measurable_clusterVol 0).mul (measurable_spatialMomentENN _ _))
  calc
    (∑' y, ballWeight M.S.ρ r y * connectedX M r u y) =
        ∑' y, ballWeight M.S.ρ r y *
          (∫⁻ ω, (Percolation.Bond.cluster ω 0).indicator (fun _ => (1 : ℝ≥0∞)) y *
            (clusterVol ω 0 * spatialMomentENN (fun x => dotR u x ^ 2) 0 ω)
            ∂(M.cutLaw r)) := by
      exact tsum_congr fun y => by rw [connectedX_eq_lintegral]
    _ = ∑' y, ∫⁻ ω, ballWeight M.S.ρ r y *
          ((Percolation.Bond.cluster ω 0).indicator (fun _ => (1 : ℝ≥0∞)) y *
            (clusterVol ω 0 * spatialMomentENN (fun x => dotR u x ^ 2) 0 ω))
          ∂(M.cutLaw r) := by
      exact tsum_congr fun y => (lintegral_const_mul _ (hper y)).symm
    _ = ∫⁻ ω, ∑' y, ballWeight M.S.ρ r y *
          ((Percolation.Bond.cluster ω 0).indicator (fun _ => (1 : ℝ≥0∞)) y *
            (clusterVol ω 0 * spatialMomentENN (fun x => dotR u x ^ 2) 0 ω))
          ∂(M.cutLaw r) := by
      symm
      exact lintegral_tsum fun y => (measurable_const.mul (hper y)).aemeasurable
    _ = ∫⁻ ω, clusterVolIn ω 0 (M.ball r) *
          (clusterVol ω 0 * spatialMomentENN (fun x => dotR u x ^ 2) 0 ω)
          ∂(M.cutLaw r) := by
      refine lintegral_congr fun ω => ?_
      rw [clusterVolIn_eq_tsum, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun y => by rw [← mul_assoc, ballWeight_mul_cluster_indicator]
    _ = ∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
          spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r) := by
      refine lintegral_congr fun ω => ?_
      ring

/-- Spatially weighted version of `ballWeight_mul_cluster_indicator`. -/
theorem ballWeight_mul_cluster_indicator_spatial (r : ℝ) (q : M.V → ℝ) (A : ℝ≥0∞)
    (ω : Config M.V) (y : M.V) :
    ballWeight M.S.ρ r y * ((Percolation.Bond.cluster ω 0).indicator
        (fun _ => (1 : ℝ≥0∞)) y * (A * ENNReal.ofReal (q y))) =
      A * ((Percolation.Bond.cluster ω 0) ∩ M.ball r).indicator
        (fun x => ENNReal.ofReal (q x)) y := by
  have hball : y ∈ M.ball r ↔ M.S.ρ (toVec y) ≤ r := Iff.rfl
  have hvec : (fun i => (y i : ℝ)) = toVec y := rfl
  by_cases hc : y ∈ Percolation.Bond.cluster ω (0 : M.V) <;>
    by_cases hb : M.S.ρ (toVec y) ≤ r <;>
    simp [ballWeight, hvec, hball, hc, hb]

/-- The `q(y)` connected majorant summed over the source ball is exactly the
second-cluster-volume times the windowed spatial moment. -/
theorem tsum_ballWeight_connectedY_eq (r : ℝ) (u : Fin M.d → ℝ) :
    (∑' y, ballWeight M.S.ρ r y * connectedY M r u y) =
      ∫⁻ ω, clusterVol ω 0 ^ 2 *
        spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω ∂(M.cutLaw r) := by
  have hper : ∀ y : M.V, Measurable fun ω : Config M.V =>
      (Percolation.Bond.cluster ω 0).indicator (fun _ => (1 : ℝ≥0∞)) y *
        (clusterVol ω 0 ^ 2 * qWeight u y) := by
    intro y
    exact (measurable_const.indicator (measurableSet_cluster_mem 0 y)).mul
      (((measurable_clusterVol 0).pow_const 2).mul measurable_const)
  calc
    (∑' y, ballWeight M.S.ρ r y * connectedY M r u y) =
        ∑' y, ballWeight M.S.ρ r y *
          (∫⁻ ω, (Percolation.Bond.cluster ω 0).indicator (fun _ => (1 : ℝ≥0∞)) y *
            (clusterVol ω 0 ^ 2 * qWeight u y) ∂(M.cutLaw r)) := by
      refine tsum_congr fun y => congrArg (fun a => ballWeight M.S.ρ r y * a) ?_
      exact (lintegral_pairAll_at_root (M.cutProb r) (fun x => dotR u x ^ 2) 0 y).symm
    _ = ∑' y, ∫⁻ ω, ballWeight M.S.ρ r y *
          ((Percolation.Bond.cluster ω 0).indicator (fun _ => (1 : ℝ≥0∞)) y *
            (clusterVol ω 0 ^ 2 * qWeight u y)) ∂(M.cutLaw r) := by
      exact tsum_congr fun y => (lintegral_const_mul _ (hper y)).symm
    _ = ∫⁻ ω, ∑' y, ballWeight M.S.ρ r y *
          ((Percolation.Bond.cluster ω 0).indicator (fun _ => (1 : ℝ≥0∞)) y *
            (clusterVol ω 0 ^ 2 * qWeight u y)) ∂(M.cutLaw r) := by
      symm
      exact lintegral_tsum fun y => (measurable_const.mul (hper y)).aemeasurable
    _ = ∫⁻ ω, clusterVol ω 0 ^ 2 *
          spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω ∂(M.cutLaw r) := by
      refine lintegral_congr fun ω => ?_
      rw [spatialMomentInENN, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun y => ?_
      simpa only [qWeight] using
        (ballWeight_mul_cluster_indicator_spatial M r (fun y => dotR u y ^ 2)
          (clusterVol ω 0 ^ 2) ω y)

/-- Exact cluster-expectation form of `connectedY`. -/
theorem connectedY_eq_lintegral (r : ℝ) (u : Fin M.d → ℝ) (y : M.V) :
    connectedY M r u y =
      ∫⁻ ω, (Percolation.Bond.cluster ω 0).indicator (fun _ => (1 : ℝ≥0∞)) y *
        (clusterVol ω 0 ^ 2 * qWeight u y) ∂(M.cutLaw r) := by
  change (∑' x, ∑' z, edgeMeasure (M.cutProb r) (pairAllSet (0 : M.V) x y z) *
    ENNReal.ofReal (dotR u y ^ 2)) = _
  exact (lintegral_pairAll_at_root (M.cutProb r) (fun x => dotR u x ^ 2) 0 y).symm

/-- Lemma I.2.2 at the genuine normalized cutoff law, in the same cluster
coordinates as the I.5.8 cross terms. -/
theorem cutLaw_twoCluster_gap (r : ℝ) (x y z : M.V) :
    0 ≤ M.cutTwoPoint r 0 x * M.cutTwoPoint r y z -
        (M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) ∧
      M.cutTwoPoint r 0 x * M.cutTwoPoint r y z -
        (M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) ≤
      (M.cutLaw r).real (pairAllSet (0 : M.V) x y z) := by
  rw [pairDisjSet_eq_canonicalApartSet, pairAllSet_eq_allConnSet]
  change 0 ≤ (edgeMeasure (M.cutProb r)).real (connSet (0 : M.V) x) *
        (edgeMeasure (M.cutProb r)).real (connSet y z) -
      (edgeMeasure (M.cutProb r)).real (apartSet (0 : M.V) x y z) ∧
    (edgeMeasure (M.cutProb r)).real (connSet (0 : M.V) x) *
        (edgeMeasure (M.cutProb r)).real (connSet y z) -
      (edgeMeasure (M.cutProb r)).real (apartSet (0 : M.V) x y z) ≤
    (edgeMeasure (M.cutProb r)).real (allConnSet (0 : M.V) x y z)
  exact edgeMeasure_threePoint (M.cutProb r)
    (fun e => bernoulliEdgeProb_lt_one (M.cutKernel_nonneg r) M.betaCrit e) 0 x y z

/-- Sharp constant-one bound on the genuine signed covariance. -/
theorem abs_cutCov_le (r : ℝ) (x y z : M.V) :
    |cutCov M r x y z| ≤ (M.cutLaw r).real (pairAllSet (0 : M.V) x y z) := by
  have h := cutLaw_twoCluster_gap M r x y z
  change |(M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) -
    M.cutTwoPoint r 0 x * M.cutTwoPoint r y z| ≤ _
  calc
    |(M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) -
        M.cutTwoPoint r 0 x * M.cutTwoPoint r y z| =
      |M.cutTwoPoint r 0 x * M.cutTwoPoint r y z -
        (M.cutLaw r).real (pairDisjSet (0 : M.V) x y z)| := abs_sub_comm _ _
    _ = M.cutTwoPoint r 0 x * M.cutTwoPoint r y z -
        (M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) := abs_of_nonneg h.1
    _ ≤ (M.cutLaw r).real (pairAllSet (0 : M.V) x y z) := h.2

/-- Pointwise T3 covariance bound with the source's exact AM--GM half. -/
theorem abs_cutCov_T3_summand_le (r : ℝ) (u : Fin M.d → ℝ) (x y z : M.V) :
    |cutCov M r x y z * (dotR u x * dotR u (z - y))| ≤
      (M.cutLaw r).real (pairAllSet (0 : M.V) x y z) *
        ((1 / 2 : ℝ) * (dotR u x ^ 2 + dotR u (z - y) ^ 2)) := by
  calc
    |cutCov M r x y z * (dotR u x * dotR u (z - y))| =
        |cutCov M r x y z| * |dotR u x * dotR u (z - y)| := abs_mul _ _
    _ ≤ (M.cutLaw r).real (pairAllSet (0 : M.V) x y z) *
        |dotR u x * dotR u (z - y)| :=
      mul_le_mul_of_nonneg_right (abs_cutCov_le M r x y z) (abs_nonneg _)
    _ ≤ (M.cutLaw r).real (pairAllSet (0 : M.V) x y z) *
        ((1 / 2 : ℝ) * (dotR u x ^ 2 + dotR u (z - y) ^ 2)) :=
      mul_le_mul_of_nonneg_left (I58.abs_mul_le_half _ _) ENNReal.toReal_nonneg

/-- Pointwise T4 covariance bound with the source's exact AM--GM half. -/
theorem abs_cutCov_T4_summand_le (r : ℝ) (u : Fin M.d → ℝ) (x y z : M.V) :
    |cutCov M r x y z * (dotR u x * dotR u y)| ≤
      (M.cutLaw r).real (pairAllSet (0 : M.V) x y z) *
        ((1 / 2 : ℝ) * (dotR u x ^ 2 + dotR u y ^ 2)) := by
  calc
    |cutCov M r x y z * (dotR u x * dotR u y)| =
        |cutCov M r x y z| * |dotR u x * dotR u y| := abs_mul _ _
    _ ≤ (M.cutLaw r).real (pairAllSet (0 : M.V) x y z) *
        |dotR u x * dotR u y| :=
      mul_le_mul_of_nonneg_right (abs_cutCov_le M r x y z) (abs_nonneg _)
    _ ≤ (M.cutLaw r).real (pairAllSet (0 : M.V) x y z) *
        ((1 / 2 : ℝ) * (dotR u x ^ 2 + dotR u y ^ 2)) :=
      mul_le_mul_of_nonneg_left (I58.abs_mul_le_half _ _) ENNReal.toReal_nonneg


/-- `ENNReal.ofReal` preserves the numerical factor `1/2`. -/
theorem ofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- `ℝ≥0∞` form of the per-triple T3 estimate. -/
theorem ofReal_abs_cutCov_T3_summand_le (r : ℝ) (u : Fin M.d → ℝ) (x y z : M.V) :
    ENNReal.ofReal |cutCov M r x y z * (dotR u x * dotR u (z - y))| ≤
      (1 / 2 : ℝ≥0∞) *
        (M.cutLaw r (pairAllSet (0 : M.V) x y z) * qWeight u x +
          M.cutLaw r (pairAllSet (0 : M.V) x y z) * qWeight u (z - y)) := by
  calc
    ENNReal.ofReal |cutCov M r x y z * (dotR u x * dotR u (z - y))| ≤
        ENNReal.ofReal ((M.cutLaw r).real (pairAllSet (0 : M.V) x y z) *
          ((1 / 2 : ℝ) * (dotR u x ^ 2 + dotR u (z - y) ^ 2))) :=
      ENNReal.ofReal_le_ofReal (abs_cutCov_T3_summand_le M r u x y z)
    _ = _ := by
      change ENNReal.ofReal ((M.cutLaw r (pairAllSet (0 : M.V) x y z)).toReal *
        ((1 / 2 : ℝ) * (dotR u x ^ 2 + dotR u (z - y) ^ 2))) = _
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ENNReal.ofReal_toReal (measure_ne_top _ _), ofReal_half]
      simp only [qWeight]
      ring

/-- `ℝ≥0∞` form of the per-triple T4 estimate. -/
theorem ofReal_abs_cutCov_T4_summand_le (r : ℝ) (u : Fin M.d → ℝ) (x y z : M.V) :
    ENNReal.ofReal |cutCov M r x y z * (dotR u x * dotR u y)| ≤
      (1 / 2 : ℝ≥0∞) *
        (M.cutLaw r (pairAllSet (0 : M.V) x y z) * qWeight u x +
          M.cutLaw r (pairAllSet (0 : M.V) x y z) * qWeight u y) := by
  calc
    ENNReal.ofReal |cutCov M r x y z * (dotR u x * dotR u y)| ≤
        ENNReal.ofReal ((M.cutLaw r).real (pairAllSet (0 : M.V) x y z) *
          ((1 / 2 : ℝ) * (dotR u x ^ 2 + dotR u y ^ 2))) :=
      ENNReal.ofReal_le_ofReal (abs_cutCov_T4_summand_le M r u x y z)
    _ = _ := by
      change ENNReal.ofReal ((M.cutLaw r (pairAllSet (0 : M.V) x y z)).toReal *
        ((1 / 2 : ℝ) * (dotR u x ^ 2 + dotR u y ^ 2))) = _
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ENNReal.ofReal_toReal (measure_ne_top _ _), ofReal_half]
      simp only [qWeight]
      ring

/-- The absolute T3 double sum is dominated by the two connected weighted sums,
with no summability hypothesis. -/
theorem absCrossT3_le (r : ℝ) (u : Fin M.d → ℝ) (y : M.V) :
    absCrossT3 M r u y ≤
      (1 / 2 : ℝ≥0∞) * (connectedX M r u y + connectedZ M r u y) := by
  calc
    absCrossT3 M r u y = ∑' x, ∑' z,
        ENNReal.ofReal |cutCov M r x y z * (dotR u x * dotR u (z - y))| := rfl
    _ ≤ ∑' x, ∑' z, (1 / 2 : ℝ≥0∞) *
        (M.cutLaw r (pairAllSet (0 : M.V) x y z) * qWeight u x +
          M.cutLaw r (pairAllSet (0 : M.V) x y z) * qWeight u (z - y)) :=
      ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun z =>
        ofReal_abs_cutCov_T3_summand_le M r u x y z
    _ = (1 / 2 : ℝ≥0∞) * (connectedX M r u y + connectedZ M r u y) := by
      simp only [connectedX, connectedZ, mul_add, ENNReal.tsum_add,
        ENNReal.tsum_mul_left]

/-- The absolute T4 double sum is dominated by the two connected weighted sums,
with no summability hypothesis. -/
theorem absCrossT4_le (r : ℝ) (u : Fin M.d → ℝ) (y : M.V) :
    absCrossT4 M r u y ≤
      (1 / 2 : ℝ≥0∞) * (connectedX M r u y + connectedY M r u y) := by
  calc
    absCrossT4 M r u y = ∑' x, ∑' z,
        ENNReal.ofReal |cutCov M r x y z * (dotR u x * dotR u y)| := rfl
    _ ≤ ∑' x, ∑' z, (1 / 2 : ℝ≥0∞) *
        (M.cutLaw r (pairAllSet (0 : M.V) x y z) * qWeight u x +
          M.cutLaw r (pairAllSet (0 : M.V) x y z) * qWeight u y) :=
      ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun z =>
        ofReal_abs_cutCov_T4_summand_le M r u x y z
    _ = (1 / 2 : ℝ≥0∞) * (connectedX M r u y + connectedY M r u y) := by
      simp only [connectedX, connectedY, mul_add, ENNReal.tsum_add,
        ENNReal.tsum_mul_left]


/-- Signed T3 is controlled by its absolute double sum whenever the latter is
finite. -/
theorem abs_crossT3_le_toReal (r : ℝ) (u : Fin M.d → ℝ) (y : M.V)
    (h : absCrossT3 M r u y ≠ ⊤) : |crossT3 M r u y| ≤ (absCrossT3 M r u y).toReal :=
  abs_tsum_tsum_le_of_sum_ofReal_abs_ne_top
    (fun x z => cutCov M r x y z * (dotR u x * dotR u (z - y))) h

/-- Signed T4 is controlled by its absolute double sum whenever the latter is
finite. -/
theorem abs_crossT4_le_toReal (r : ℝ) (u : Fin M.d → ℝ) (y : M.V)
    (h : absCrossT4 M r u y ≠ ⊤) : |crossT4 M r u y| ≤ (absCrossT4 M r u y).toReal :=
  abs_tsum_tsum_le_of_sum_ofReal_abs_ne_top
    (fun x z => cutCov M r x y z * (dotR u x * dotR u y)) h

/-- A finite absolute ball sum controls the actual signed source-ball sum. -/
theorem abs_sum_ball_le_toReal_of_ne_top (r : ℝ) (F : M.V → ℝ) (A : M.V → ℝ≥0∞)
    (hper : ∀ y : M.V, A y ≠ ⊤ → |F y| ≤ (A y).toReal)
    (h : (∑' y, ballWeight M.S.ρ r y * A y) ≠ ⊤) :
    |∑ y ∈ (M.finite_ball r).toFinset, F y| ≤
      (∑' y, ballWeight M.S.ρ r y * A y).toReal := by
  let S := (M.finite_ball r).toFinset
  have hbw : ∀ y ∈ S, ballWeight M.S.ρ r y = 1 := by
    intro y hy
    have hb : y ∈ M.ball r := (M.finite_ball r).mem_toFinset.mp hy
    have hb' : M.S.ρ (toVec y) ≤ r := hb
    have hvec : (fun i => (y i : ℝ)) = toVec y := rfl
    rw [ballWeight, hvec, ite_eq_left hb']
  have hperTop : ∀ y ∈ S, A y ≠ ⊤ := by
    intro y hy
    have hle : A y ≤ ∑' y, ballWeight M.S.ρ r y * A y := by
      calc
        A y = ballWeight M.S.ρ r y * A y := by rw [hbw y hy, one_mul]
        _ ≤ _ := ENNReal.le_tsum (f := fun y : M.V => ballWeight M.S.ρ r y * A y) y
    exact ne_top_of_le_ne_top h hle
  have hout : ∀ y ∉ S, ballWeight M.S.ρ r y * A y = 0 := by
    intro y hy
    have hyb : y ∉ M.ball r := by
      intro hyb
      exact hy ((M.finite_ball r).mem_toFinset.mpr hyb)
    have hρ : ¬ M.S.ρ (toVec y) ≤ r := hyb
    have hvec : (fun i => (y i : ℝ)) = toVec y := rfl
    simp [ballWeight, hvec, hρ]
  have hfin : ∀ y ∈ S, ballWeight M.S.ρ r y * A y ≠ ⊤ := by
    intro y hy
    rw [hbw y hy, one_mul]
    exact hperTop y hy
  have hreal : (∑' y, ballWeight M.S.ρ r y * A y).toReal = ∑ y ∈ S, (A y).toReal := by
    rw [tsum_eq_sum hout, ENNReal.toReal_sum hfin]
    exact Finset.sum_congr rfl fun y hy => by rw [hbw y hy, one_mul]
  calc
    |∑ y ∈ S, F y| ≤ ∑ y ∈ S, |F y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ S, (A y).toReal :=
      Finset.sum_le_sum fun y hy => hper y (hperTop y hy)
    _ = (∑' y, ballWeight M.S.ρ r y * A y).toReal := hreal.symm

/-- The two existing spellings of the lattice/direction pairing agree. -/
theorem dotR_eq_M2_dot (u : Fin M.d → ℝ) (x : M.V) :
    dotR u x = M2.dot (toVec x) u := by
  unfold dotR M2.dot
  refine Finset.sum_congr rfl fun i _ => ?_
  exact mul_comm _ _

/-- Windowed second spatial moment bound on a closed source-norm ball. -/
theorem spatialMomentIn_le (u : Fin M.d → ℝ) {r C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) (ω : Config M.V) :
    spatialMomentInENN (fun x => dotR u x ^ 2) 0 (M.ball r) ω ≤
      ENNReal.ofReal (C * r ^ 2) * clusterVolIn ω 0 (M.ball r) := by
  rw [spatialMomentInENN, clusterVolIn_eq_tsum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ Percolation.Bond.cluster ω (0 : M.V) ∩ M.ball r
  · have hxρ : M.S.ρ (toVec x) ≤ r := hx.2
    have hρ0 : 0 ≤ M.S.ρ (toVec x) := CriticalLRPConv.src_nonneg M.S (toVec x)
    have hρsq : M.S.ρ (toVec x) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hρ0 hxρ 2
    have hqx : dotR u x ^ 2 ≤ C * r ^ 2 := by
      calc
        dotR u x ^ 2 = M2.dot (toVec x) u ^ 2 := by rw [dotR_eq_M2_dot]
        _ ≤ C * M.S.ρ (toVec x) ^ 2 := hCle (toVec x)
        _ ≤ C * r ^ 2 := mul_le_mul_of_nonneg_left hρsq hC
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
    exact ENNReal.ofReal_le_ofReal hqx
  · simp only [Set.indicator_of_notMem hx, mul_zero, zero_le]

/-- The accepted fifth-moment majorant for `G`, after identifying the two
pairing notations. -/
theorem tsum_connectedX_le_cutMoment_five (u : Fin M.d → ℝ) {r C : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
      spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)) ≤
    ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 5 r := by
  simpa only [dotR_eq_M2_dot] using M.mixedSpatialRemainder_le u r C hr hC hCle

/-- Third-moment majorant for the windowed `q(y)` remainder `Gq`. -/
theorem tsum_connectedY_le_cutMoment_three (u : Fin M.d → ℝ) {r C : ℝ}
    (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    (∫⁻ ω, clusterVol ω 0 ^ 2 *
      spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω ∂(M.cutLaw r)) ≤
    ENNReal.ofReal (C * r ^ 2) * M.cutMoment 3 r := by
  calc
    (∫⁻ ω, clusterVol ω 0 ^ 2 *
        spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω ∂(M.cutLaw r)) ≤
      ∫⁻ ω, clusterVol ω 0 ^ 2 *
        (ENNReal.ofReal (C * r ^ 2) * clusterVolIn ω 0 (M.ball r)) ∂(M.cutLaw r) := by
      refine lintegral_mono fun ω => ?_
      exact mul_le_mul_of_nonneg_left (spatialMomentIn_le M u hC hCle ω) zero_le
    _ = ∫⁻ ω, ENNReal.ofReal (C * r ^ 2) *
        (clusterVol ω 0 ^ 2 * clusterVolIn ω 0 (M.ball r)) ∂(M.cutLaw r) := by
      refine lintegral_congr fun ω => ?_
      ring
    _ = ENNReal.ofReal (C * r ^ 2) *
        (∫⁻ ω, clusterVol ω 0 ^ 2 * clusterVolIn ω 0 (M.ball r) ∂(M.cutLaw r)) :=
      lintegral_const_mul _
        (((measurable_clusterVol 0).pow_const 2).mul (measurable_clusterVolIn 0 (M.ball r)))
    _ ≤ ENNReal.ofReal (C * r ^ 2) * M.cutMoment 3 r :=
      mul_le_mul_of_nonneg_left (M.cubeWindowRemainder_le r) zero_le

/-- The actual finite source-ball sum of signed T3 is bounded by the `toReal`
of its finite absolute majorant. -/
theorem abs_sum_crossT3_le_toReal (r : ℝ) (u : Fin M.d → ℝ)
    (h : (∑' y, ballWeight M.S.ρ r y * absCrossT3 M r u y) ≠ ⊤) :
    |∑ y ∈ (M.finite_ball r).toFinset, crossT3 M r u y| ≤
      (∑' y, ballWeight M.S.ρ r y * absCrossT3 M r u y).toReal :=
  abs_sum_ball_le_toReal_of_ne_top M r (crossT3 M r u) (absCrossT3 M r u)
    (abs_crossT3_le_toReal M r u) h

/-- The actual finite source-ball sum of signed T4 is bounded by the `toReal`
of its finite absolute majorant. -/
theorem abs_sum_crossT4_le_toReal (r : ℝ) (u : Fin M.d → ℝ)
    (h : (∑' y, ballWeight M.S.ρ r y * absCrossT4 M r u y) ≠ ⊤) :
    |∑ y ∈ (M.finite_ball r).toFinset, crossT4 M r u y| ≤
      (∑' y, ballWeight M.S.ρ r y * absCrossT4 M r u y).toReal :=
  abs_sum_ball_le_toReal_of_ne_top M r (crossT4 M r u) (absCrossT4 M r u)
    (abs_crossT4_le_toReal M r u) h

/-- Global absolute T3 majorant on the actual closed source ball. -/
theorem tsum_ballWeight_absCrossT3_le (r : ℝ) (u : Fin M.d → ℝ) :
    (∑' y, ballWeight M.S.ρ r y * absCrossT3 M r u y) ≤
      ∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
        spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r) := by
  calc
    (∑' y, ballWeight M.S.ρ r y * absCrossT3 M r u y) ≤
        ∑' y, ballWeight M.S.ρ r y *
          ((1 / 2 : ℝ≥0∞) * (connectedX M r u y + connectedZ M r u y)) :=
      ENNReal.tsum_le_tsum fun y => mul_le_mul_of_nonneg_left (absCrossT3_le M r u y) zero_le
    _ = (1 / 2 : ℝ≥0∞) *
        ((∑' y, ballWeight M.S.ρ r y * connectedX M r u y) +
          ∑' y, ballWeight M.S.ρ r y * connectedZ M r u y) := by
      have hterm : ∀ y : M.V, ballWeight M.S.ρ r y *
          ((1 / 2 : ℝ≥0∞) * (connectedX M r u y + connectedZ M r u y)) =
          (1 / 2 : ℝ≥0∞) * (ballWeight M.S.ρ r y * connectedX M r u y +
            ballWeight M.S.ρ r y * connectedZ M r u y) := by
        intro y
        ring
      simp only [hterm, ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ = (1 / 2 : ℝ≥0∞) *
        ((∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
          spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)) +
        ∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
          spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)) := by
      rw [tsum_ballWeight_connectedZ, tsum_ballWeight_connectedX_eq]
    _ = _ := by
      rw [← two_mul, one_div]
      exact ENNReal.inv_mul_cancel_left (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)

/-- Global absolute T4 majorant on the actual closed source ball. -/
theorem tsum_ballWeight_absCrossT4_le (r : ℝ) (u : Fin M.d → ℝ) :
    (∑' y, ballWeight M.S.ρ r y * absCrossT4 M r u y) ≤
      (1 / 2 : ℝ≥0∞) *
        ((∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
          spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)) +
        ∫⁻ ω, clusterVol ω 0 ^ 2 *
          spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω ∂(M.cutLaw r)) := by
  calc
    (∑' y, ballWeight M.S.ρ r y * absCrossT4 M r u y) ≤
        ∑' y, ballWeight M.S.ρ r y *
          ((1 / 2 : ℝ≥0∞) * (connectedX M r u y + connectedY M r u y)) :=
      ENNReal.tsum_le_tsum fun y => mul_le_mul_of_nonneg_left (absCrossT4_le M r u y) zero_le
    _ = (1 / 2 : ℝ≥0∞) *
        ((∑' y, ballWeight M.S.ρ r y * connectedX M r u y) +
          ∑' y, ballWeight M.S.ρ r y * connectedY M r u y) := by
      have hterm : ∀ y : M.V, ballWeight M.S.ρ r y *
          ((1 / 2 : ℝ≥0∞) * (connectedX M r u y + connectedY M r u y)) =
          (1 / 2 : ℝ≥0∞) * (ballWeight M.S.ρ r y * connectedX M r u y +
            ballWeight M.S.ρ r y * connectedY M r u y) := by
        intro y
        ring
      simp only [hterm, ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ = _ := by rw [tsum_ballWeight_connectedX_eq, tsum_ballWeight_connectedY_eq]


/-- Direct signed T3 bound by the connected mixed remainder, assuming only its
finiteness. -/
theorem abs_sum_crossT3_le_toReal_mixed (r : ℝ) (u : Fin M.d → ℝ)
    (hG : (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
      spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)) ≠ ⊤) :
    |∑ y ∈ (M.finite_ball r).toFinset, crossT3 M r u y| ≤
      (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
        spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)).toReal := by
  have hle := tsum_ballWeight_absCrossT3_le M r u
  have htotal : (∑' y, ballWeight M.S.ρ r y * absCrossT3 M r u y) ≠ ⊤ :=
    ne_top_of_le_ne_top hG hle
  calc
    |∑ y ∈ (M.finite_ball r).toFinset, crossT3 M r u y| ≤
        (∑' y, ballWeight M.S.ρ r y * absCrossT3 M r u y).toReal :=
      abs_sum_crossT3_le_toReal M r u htotal
    _ ≤ (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
        spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)).toReal :=
      ENNReal.toReal_mono hG hle

/-- Direct signed T4 bound by the two connected remainders, assuming only their
finiteness. -/
theorem abs_sum_crossT4_le_toReal_mixed (r : ℝ) (u : Fin M.d → ℝ)
    (hG : (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
      spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)) ≠ ⊤)
    (hGq : (∫⁻ ω, clusterVol ω 0 ^ 2 *
      spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω ∂(M.cutLaw r)) ≠ ⊤) :
    |∑ y ∈ (M.finite_ball r).toFinset, crossT4 M r u y| ≤
      ((1 / 2 : ℝ≥0∞) *
        ((∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
          spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)) +
        ∫⁻ ω, clusterVol ω 0 ^ 2 *
          spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω ∂(M.cutLaw r))).toReal := by
  have hhalf : (1 / 2 : ℝ≥0∞) *
      ((∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
        spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)) +
      ∫⁻ ω, clusterVol ω 0 ^ 2 *
        spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω ∂(M.cutLaw r)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hG, hGq⟩)
  have hle := tsum_ballWeight_absCrossT4_le M r u
  have htotal : (∑' y, ballWeight M.S.ρ r y * absCrossT4 M r u y) ≠ ⊤ :=
    ne_top_of_le_ne_top hhalf hle
  calc
    |∑ y ∈ (M.finite_ball r).toFinset, crossT4 M r u y| ≤
        (∑' y, ballWeight M.S.ρ r y * absCrossT4 M r u y).toReal :=
      abs_sum_crossT4_le_toReal M r u htotal
    _ ≤ ((1 / 2 : ℝ≥0∞) *
        ((∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
          spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)) +
        ∫⁻ ω, clusterVol ω 0 ^ 2 *
          spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω ∂(M.cutLaw r))).toReal :=
      ENNReal.toReal_mono hhalf hle

/-- Source-faithful signed T3 bound from one finite ordinary cutoff moment. -/
theorem abs_sum_crossT3_le_cutMoment_five_of_one (u : Fin M.d → ℝ) {r C : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤) :
    |∑ y ∈ (M.finite_ball r).toFinset, crossT3 M r u y| ≤
      (ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 5 r).toReal := by
  have hmajor : ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 5 r ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (cutMoment_ne_top_of_one M r h1 5)
  have hle : (∑' y, ballWeight M.S.ρ r y * absCrossT3 M r u y) ≤
      ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 5 r :=
    (tsum_ballWeight_absCrossT3_le M r u).trans
      (tsum_connectedX_le_cutMoment_five M u hr hC hCle)
  have htotal : (∑' y, ballWeight M.S.ρ r y * absCrossT3 M r u y) ≠ ⊤ :=
    ne_top_of_le_ne_top hmajor hle
  calc
    |∑ y ∈ (M.finite_ball r).toFinset, crossT3 M r u y| ≤
        (∑' y, ballWeight M.S.ρ r y * absCrossT3 M r u y).toReal :=
      abs_sum_crossT3_le_toReal M r u htotal
    _ ≤ (ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 5 r).toReal :=
      ENNReal.toReal_mono hmajor hle

/-- Source-faithful signed T4 bound from one finite ordinary cutoff moment. -/
theorem abs_sum_crossT4_le_cutMoments_of_one (u : Fin M.d → ℝ) {r C : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤) :
    |∑ y ∈ (M.finite_ball r).toFinset, crossT4 M r u y| ≤
      ((1 / 2 : ℝ≥0∞) *
        ((ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 5 r) +
          ENNReal.ofReal (C * r ^ 2) * M.cutMoment 3 r)).toReal := by
  have h5 : ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 5 r ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (cutMoment_ne_top_of_one M r h1 5)
  have h3 : ENNReal.ofReal (C * r ^ 2) * M.cutMoment 3 r ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (cutMoment_ne_top_of_one M r h1 3)
  have hmajor : (1 / 2 : ℝ≥0∞) *
      ((ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 5 r) +
        ENNReal.ofReal (C * r ^ 2) * M.cutMoment 3 r) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨h5, h3⟩)
  have hmoms : (1 / 2 : ℝ≥0∞) *
        ((∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
          spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)) +
        ∫⁻ ω, clusterVol ω 0 ^ 2 *
          spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω ∂(M.cutLaw r)) ≤
      (1 / 2 : ℝ≥0∞) *
        ((ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 5 r) +
          ENNReal.ofReal (C * r ^ 2) * M.cutMoment 3 r) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (tsum_connectedX_le_cutMoment_five M u hr hC hCle)
        (tsum_connectedY_le_cutMoment_three M u hC hCle)) zero_le
  have hle := (tsum_ballWeight_absCrossT4_le M r u).trans hmoms
  have htotal : (∑' y, ballWeight M.S.ρ r y * absCrossT4 M r u y) ≠ ⊤ :=
    ne_top_of_le_ne_top hmajor hle
  calc
    |∑ y ∈ (M.finite_ball r).toFinset, crossT4 M r u y| ≤
        (∑' y, ballWeight M.S.ρ r y * absCrossT4 M r u y).toReal :=
      abs_sum_crossT4_le_toReal M r u htotal
    _ ≤ ((1 / 2 : ℝ≥0∞) *
        ((ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 5 r) +
          ENNReal.ofReal (C * r ^ 2) * M.cutMoment 3 r)).toReal :=
      ENNReal.toReal_mono hmajor hle

end SourceModelData
end PercLib.CriticalLRP.I58Covariance
