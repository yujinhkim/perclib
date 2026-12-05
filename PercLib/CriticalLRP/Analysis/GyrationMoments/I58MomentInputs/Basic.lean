module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Untruncated.Specialization
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.SubcriticalAllMoments
public import PercLib.CriticalLRP.Analysis.MomentRegularVariation
public import PercLib.CriticalLRP.Analysis.GyrationMoments.DirectionalCovariance
public import PercLib.CriticalLRP.Analysis.LatticeConvolution.NormShell
public import PercLib.Percolation.Bond.Forest

/-!
# Finite moment inputs for the untruncated I.5.8 derivative

Deterministic range/path estimates at the actual cutoff configuration, followed by
moment-finiteness consequences.  No finite-window law or zero-percolation moment inference.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory Measure Filter Finset
open scoped ENNReal NNReal Topology

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

open PercLib.CriticalLRP

variable (M : SourceModelData)

/-- Every directional linear functional is bounded by the source norm, with an explicit
finite-dimensional norm-equivalence constant. -/
theorem exists_directional_sq_le_srcNorm (u : Fin M.d → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2 := by
  obtain ⟨m, hm, hmle⟩ := M2.DirectionalCovariance.exists_pos_mul_norm_le M.S
    (by exact_mod_cast (Nat.zero_lt_of_lt M.hd))
  let U : ℝ := ∑ i : Fin M.d, |u i|
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(U / m) ^ 2, sq_nonneg _, fun v => ?_⟩
  have hdot : |M2.dot v u| ≤ ‖v‖ * U := by
    unfold M2.dot
    calc
      |∑ i : Fin M.d, v i * u i| ≤ ∑ i : Fin M.d, |v i * u i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin M.d, |v i| * |u i| := by simp only [abs_mul]
      _ ≤ ∑ i : Fin M.d, ‖v‖ * |u i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i)
          (abs_nonneg _)
      _ = ‖v‖ * U := by rw [Finset.mul_sum]
  have hvr : ‖v‖ ≤ M.S.ρ v / m := by
    apply (le_div_iff₀ hm).2
    simpa [mul_comm] using hmle v
  have hρ : 0 ≤ M.S.ρ v := CriticalLRPConv.src_nonneg M.S v
  have hbound : |M2.dot v u| ≤ (U / m) * M.S.ρ v := by
    calc
      |M2.dot v u| ≤ ‖v‖ * U := hdot
      _ ≤ (M.S.ρ v / m) * U := mul_le_mul_of_nonneg_right hvr hU
      _ = (U / m) * M.S.ρ v := by ring
  calc
    M2.dot v u ^ 2 = |M2.dot v u| ^ 2 := by rw [sq_abs]
    _ ≤ ((U / m) * M.S.ρ v) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hbound 2
    _ = (U / m) ^ 2 * M.S.ρ v ^ 2 := by ring

/-- At the actual loop-safe cutoff law, almost surely every open edge has source length at
most the cutoff radius.  This is an almost-sure support statement, not a finite-cluster claim. -/
theorem ae_open_edge_dist_le (r : ℝ) :
    ∀ᵐ ω ∂(M.cutLaw r), ∀ {x y : M.V}, (openGraph ω).Adj x y → M.S.dist x y ≤ r := by
  change ∀ᵐ ω ∂(edgeMeasure (M.cutProb r)), _
  filter_upwards [PercLib.Percolation.Bond.ae_openGraph_le_support (M.cutProb r)] with ω hω
  intro x y hxy
  have hpos : 0 < M.cutProb r s(x, y) := by
    have hmem := hω hxy
    rw [SimpleGraph.fromEdgeSet_adj] at hmem
    exact hmem.1
  by_contra hle
  have hk0 : M.cutKernel r s(x, y) = 0 := by
    rw [M.cutKernel_offdiag r hxy.ne,
      PercLib.CriticalLRP.FiniteVolume.cutoffProfile_of_lt (lt_of_not_ge hle)]
  have hp0 : M.cutProb r s(x, y) = 0 := by
    apply Subtype.ext
    rw [M.cutProb_coe, hk0]
    simp
  exact (ne_of_gt hpos) hp0

/-- A walk in the open graph has source-norm length at most `r` times its number of edges
whenever every open edge has length at most `r`. -/
theorem dist_le_mul_walk_length {r : ℝ} {ω : Config M.V}
    (hedge : ∀ {x y : M.V}, (openGraph ω).Adj x y → M.S.dist x y ≤ r)
    {o x : M.V} (p : (openGraph ω).Walk o x) :
    M.S.dist o x ≤ r * (p.length : ℝ) := by
  induction p with
  | nil =>
      have hz : toVec (0 : M.V) = 0 := by funext i; simp [toVec]
      simp [SourceNormData.dist, hz, M.S.ρ_zero]
  | @cons u v w huv p ih =>
      rw [SimpleGraph.Walk.length_cons]
      calc
        M.S.dist u w ≤ M.S.dist u v + M.S.dist v w := by
          unfold SourceNormData.dist
          have hvec : toVec (u - w) = toVec (u - v) + toVec (v - w) := by
            funext i
            simp only [toVec, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add]
            ring
          rw [hvec]
          exact M.S.ρ_add_le _ _
        _ ≤ r + r * (p.length : ℝ) := add_le_add (hedge huv) ih
        _ = r * ((p.length + 1 : ℕ) : ℝ) := by push_cast; ring

/-- The simple-path support is a set of distinct vertices in the cluster, so path length plus
one is bounded by the extended cluster cardinality. -/
theorem walk_length_add_one_le_encard_cluster {ω : Config M.V} {o x : M.V}
    (p : (openGraph ω).Walk o x) (hp : p.IsPath) :
    (p.length + 1 : ℕ∞) ≤ (cluster ω o).encard := by
  have hsub : ∀ z ∈ p.support.toFinset, z ∈ cluster ω o := by
    intro z hz
    rw [List.mem_toFinset] at hz
    exact (p.takeUntil z hz).reachable
  have hc := Finset.card_le_encard hsub
  rwa [List.toFinset_card_of_nodup hp.support_nodup, p.length_support] at hc

/-- The same simple-path cardinality bound in production's `ℝ≥0∞` cluster-volume notation. -/
theorem walk_length_add_one_le_clusterVol {ω : Config M.V} {o x : M.V}
    (p : (openGraph ω).Walk o x) (hp : p.IsPath) :
    ((p.length + 1 : ℕ) : ℝ≥0∞) ≤ clusterVol ω o := by
  rw [clusterVol_eq_encard]
  exact_mod_cast M.walk_length_add_one_le_encard_cluster p hp

/-- On a finite cluster, cutoff-support bounds turn the simple-path estimate into a real
cluster-volume bound.  Finiteness is an explicit premise: no `toReal ⊤` cancellation occurs. -/
theorem dist_zero_le_mul_clusterVol_toReal {r : ℝ} (hr : 0 ≤ r) {ω : Config M.V}
    (hedge : ∀ {x y : M.V}, (openGraph ω).Adj x y → M.S.dist x y ≤ r)
    {x : M.V} (hx : x ∈ cluster ω (0 : M.V)) (hfin : clusterVol ω (0 : M.V) ≠ ⊤) :
    M.S.dist (0 : M.V) x ≤ r * (clusterVol ω (0 : M.V)).toReal := by
  obtain ⟨p, hp⟩ := hx.exists_isPath
  have hlen : (p.length : ℝ) ≤ (clusterVol ω (0 : M.V)).toReal := by
    have hc := ENNReal.toReal_mono hfin (M.walk_length_add_one_le_clusterVol p hp)
    simp only [ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_one, Nat.cast_add, Nat.cast_one] at hc
    have hnat : (p.length : ℝ) ≤ (p.length : ℝ) + 1 := by norm_num
    exact hnat.trans hc
  calc
    M.S.dist (0 : M.V) x ≤ r * (p.length : ℝ) := M.dist_le_mul_walk_length hedge p
    _ ≤ r * (clusterVol ω (0 : M.V)).toReal := mul_le_mul_of_nonneg_left hlen hr

/-- The source distance from the origin is the source norm of `toVec x`. -/
theorem dist_zero_left_eq_srcNorm (x : M.V) :
    M.S.dist (0 : M.V) x = M.S.ρ (toVec x) := by
  have hvec : toVec ((0 : M.V) - x) = -(toVec x) := by
    funext i
    simp [toVec]
  rw [SourceNormData.dist, hvec, M.S.ρ_neg]


/-- On a finite cluster, the squared directional displacement is dominated by the squared
cluster volume, with the cutoff radius and source-norm comparison entering only in the constant. -/
theorem directional_sq_le_clusterVol_sq_toReal (u : Fin M.d → ℝ) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    {ω : Config M.V}
    (hedge : ∀ {x y : M.V}, (openGraph ω).Adj x y → M.S.dist x y ≤ r)
    {x : M.V} (hx : x ∈ cluster ω (0 : M.V)) (hfin : clusterVol ω (0 : M.V) ≠ ⊤) :
    M2.dot (toVec x) u ^ 2 ≤ (C * r ^ 2) * (clusterVol ω (0 : M.V)).toReal ^ 2 := by
  have hρ : 0 ≤ M.S.ρ (toVec x) := CriticalLRPConv.src_nonneg M.S _
  have hdist : M.S.ρ (toVec x) ≤ r * (clusterVol ω (0 : M.V)).toReal := by
    rw [← M.dist_zero_left_eq_srcNorm x]
    exact M.dist_zero_le_mul_clusterVol_toReal hr hedge hx hfin
  calc
    M2.dot (toVec x) u ^ 2 ≤ C * M.S.ρ (toVec x) ^ 2 := hCle _
    _ ≤ C * (r * (clusterVol ω (0 : M.V)).toReal) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hdist 2) hC
    _ = (C * r ^ 2) * (clusterVol ω (0 : M.V)).toReal ^ 2 := by ring

/-- The genuine untruncated second spatial observation is dominated by the third power of the
cluster volume.  The infinite-cluster case is handled in `ℝ≥0∞`, without real conversion. -/
theorem spatialMomentENN_second_le (u : Fin M.d → ℝ) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    {ω : Config M.V}
    (hedge : ∀ {x y : M.V}, (openGraph ω).Adj x y → M.S.dist x y ≤ r) :
    spatialMomentENN (fun x : M.V => M2.dot (toVec x) u ^ 2) (0 : M.V) ω ≤
      ENNReal.ofReal (C * r ^ 2 + 1) * clusterVol ω (0 : M.V) ^ 3 := by
  let D : ℝ := C * r ^ 2 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hD0 : 0 ≤ D := hD.le
  have hterm : ∀ x : M.V,
      (cluster ω (0 : M.V)).indicator
          (fun x => ENNReal.ofReal (M2.dot (toVec x) u ^ 2)) x ≤
        (ENNReal.ofReal D * clusterVol ω (0 : M.V) ^ 2) *
          (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ cluster ω (0 : M.V)
    · by_cases htop : clusterVol ω (0 : M.V) = ⊤
      · have htopD : ENNReal.ofReal D * clusterVol ω (0 : M.V) ^ 2 = ⊤ := by
          rw [htop, show (⊤ : ℝ≥0∞) ^ 2 = ⊤ by simp]
          exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr hD).ne'
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, htopD]
        simp
      · have hreal := M.directional_sq_le_clusterVol_sq_toReal u hr hC hCle hedge hx htop
        have hrealD : M2.dot (toVec x) u ^ 2 ≤
            D * (clusterVol ω (0 : M.V)).toReal ^ 2 := by
          calc
            M2.dot (toVec x) u ^ 2 ≤
                (C * r ^ 2) * (clusterVol ω (0 : M.V)).toReal ^ 2 := hreal
            _ ≤ D * (clusterVol ω (0 : M.V)).toReal ^ 2 := by
              apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
              dsimp [D]
              linarith
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        calc
          ENNReal.ofReal (M2.dot (toVec x) u ^ 2) ≤
              ENNReal.ofReal (D * (clusterVol ω (0 : M.V)).toReal ^ 2) :=
            ENNReal.ofReal_le_ofReal hrealD
          _ = ENNReal.ofReal D *
              ENNReal.ofReal ((clusterVol ω (0 : M.V)).toReal ^ 2) :=
            ENNReal.ofReal_mul hD0
          _ = ENNReal.ofReal D * clusterVol ω (0 : M.V) ^ 2 := by
            rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]
          _ = (ENNReal.ofReal D * clusterVol ω (0 : M.V) ^ 2) * 1 := by ring
    · simp [Set.indicator_of_notMem hx]
  change (∑' x : M.V, (cluster ω (0 : M.V)).indicator
      (fun x => ENNReal.ofReal (M2.dot (toVec x) u ^ 2)) x) ≤ _
  calc
    (∑' x : M.V, (cluster ω (0 : M.V)).indicator
        (fun x => ENNReal.ofReal (M2.dot (toVec x) u ^ 2)) x) ≤
      ∑' x : M.V, (ENNReal.ofReal D * clusterVol ω (0 : M.V) ^ 2) *
        (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) x :=
      ENNReal.tsum_le_tsum hterm
    _ = (ENNReal.ofReal D * clusterVol ω (0 : M.V) ^ 2) *
        ∑' x : M.V, (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) x :=
      ENNReal.tsum_mul_left
    _ = ENNReal.ofReal D * clusterVol ω (0 : M.V) ^ 3 := by
      rw [← clusterVol_eq_tsum]
      ring
    _ = ENNReal.ofReal (C * r ^ 2 + 1) * clusterVol ω (0 : M.V) ^ 3 := by
      rfl

/-- Expectation form: the actual second displacement moment is bounded by a finite constant
times the actual third ordinary cutoff moment. -/
theorem displacementMoment_one_le (u : Fin M.d → ℝ) (r C : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    M2.displacementMoment M 1 r u ≤ ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 3 r := by
  rw [M2.displacementMoment_eq_spatialMomentENN]
  simp only [mul_one]
  calc
    (∫⁻ ω, spatialMomentENN (fun x : M.V => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
        ∂(M.cutLaw r)) ≤
      ∫⁻ ω, ENNReal.ofReal (C * r ^ 2 + 1) * clusterVol ω (0 : M.V) ^ 3
        ∂(M.cutLaw r) := by
      apply lintegral_mono_ae
      filter_upwards [M.ae_open_edge_dist_le r] with ω hω
      exact M.spatialMomentENN_second_le u hr hC hCle hω
    _ = ENNReal.ofReal (C * r ^ 2 + 1) *
        ∫⁻ ω, clusterVol ω (0 : M.V) ^ 3 ∂(M.cutLaw r) :=
      lintegral_const_mul _ ((measurable_clusterVol (0 : M.V)).pow_const 3)
    _ = ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 3 r := rfl

/-- The first I.5.8 error observable, before any signed estimate, is bounded by the third
ordinary cluster moment. -/
theorem cubeWindowRemainder_le (r : ℝ) :
    (∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 * clusterVolIn ω (0 : M.V) (M.ball r)
      ∂(M.cutLaw r)) ≤ M.cutMoment 3 r := by
  calc
    (∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 * clusterVolIn ω (0 : M.V) (M.ball r)
        ∂(M.cutLaw r)) ≤
      ∫⁻ ω, clusterVol ω (0 : M.V) ^ 3 ∂(M.cutLaw r) := by
      apply lintegral_mono
      intro ω
      calc
        clusterVol ω (0 : M.V) ^ 2 * clusterVolIn ω (0 : M.V) (M.ball r) ≤
            clusterVol ω (0 : M.V) ^ 2 * clusterVol ω (0 : M.V) :=
          mul_le_mul_of_nonneg_left (Percolation.clusterVolIn_le_clusterVol ω (0 : M.V) (M.ball r)) zero_le
        _ = clusterVol ω (0 : M.V) ^ 3 := by ring
    _ = M.cutMoment 3 r := rfl

/-- Global integrability majorant for the mixed spatial I.5.8 remainder.  No signed
cancellation is used or claimed. -/
theorem mixedSpatialRemainder_le (u : Fin M.d → ℝ) (r C : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
        spatialMomentENN (fun x : M.V => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)) ≤ ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 5 r := by
  calc
    (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
        spatialMomentENN (fun x : M.V => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
        ∂(M.cutLaw r)) ≤
      ∫⁻ ω, ENNReal.ofReal (C * r ^ 2 + 1) * clusterVol ω (0 : M.V) ^ 5
        ∂(M.cutLaw r) := by
      apply lintegral_mono_ae
      filter_upwards [M.ae_open_edge_dist_le r] with ω hω
      have hsp := M.spatialMomentENN_second_le u hr hC hCle hω
      have hwin := Percolation.clusterVolIn_le_clusterVol ω (0 : M.V) (M.ball r)
      calc
        clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
            spatialMomentENN (fun x : M.V => M2.dot (toVec x) u ^ 2) (0 : M.V) ω ≤
          (clusterVol ω (0 : M.V) * clusterVol ω (0 : M.V)) *
            (ENNReal.ofReal (C * r ^ 2 + 1) * clusterVol ω (0 : M.V) ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hwin zero_le) hsp zero_le zero_le
        _ = ENNReal.ofReal (C * r ^ 2 + 1) * clusterVol ω (0 : M.V) ^ 5 := by ring
    _ = ENNReal.ofReal (C * r ^ 2 + 1) *
        ∫⁻ ω, clusterVol ω (0 : M.V) ^ 5 ∂(M.cutLaw r) :=
      lintegral_const_mul _ ((measurable_clusterVol (0 : M.V)).pow_const 5)
    _ = ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 5 r := rfl

/-- Finiteness of both actual remainder expectations from one finite ordinary first cutoff
moment.  These are `ℝ≥0∞` bounds, so no signed real integral is defined by cancelling `∞-∞`. -/
theorem i58_remainders_ne_top_of_one (u : Fin M.d → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h1 : M.cutMoment 1 r ≠ ⊤) :
    (∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 * clusterVolIn ω (0 : M.V) (M.ball r)
        ∂(M.cutLaw r)) ≠ ⊤ ∧
      (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
          spatialMomentENN (fun x : M.V => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
        ∂(M.cutLaw r)) ≠ ⊤ := by
  constructor
  · exact ne_top_of_le_ne_top (cutMoment_ne_top_of_one M r h1 3) (M.cubeWindowRemainder_le r)
  · obtain ⟨C, hC, hCle⟩ := M.exists_directional_sq_le_srcNorm u
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (cutMoment_ne_top_of_one M r h1 5)) (M.mixedSpatialRemainder_le u r C hr hC hCle)

/-- A finite third ordinary cutoff moment gives a finite full second displacement moment. -/
theorem displacementMoment_one_ne_top_of_three (r : ℝ) (hr : 0 ≤ r)
    (h3 : M.cutMoment 3 r ≠ ⊤) (u : Fin M.d → ℝ) :
    M2.displacementMoment M 1 r u ≠ ⊤ := by
  obtain ⟨C, hC, hCle⟩ := M.exists_directional_sq_le_srcNorm u
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h3)
    (M.displacementMoment_one_le u r C hr hC hCle)

/-- A finite first ordinary cutoff moment supplies the full second displacement moment through
production's all-volume-moments bound and the deterministic range/path inequality above. -/
theorem displacementMoment_one_ne_top_of_one (r : ℝ) (hr : 0 ≤ r)
    (h1 : M.cutMoment 1 r ≠ ⊤) (u : Fin M.d → ℝ) :
    M2.displacementMoment M 1 r u ≠ ⊤ :=
  M.displacementMoment_one_ne_top_of_three r hr (cutMoment_ne_top_of_one M r h1 3) u

/-- The existing first-cutoff-moment asymptotic also supplies the full second displacement
moment, after the range/path argument above.  It is not being identified with an ordinary volume
moment by definition. -/
theorem displacementMoment_one_ne_top_of_asymptotic {c : ℝ}
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal / (c * r ^ M.α)) atTop (𝓝 1))
    (r : ℝ) (hr : 0 ≤ r) (u : Fin M.d → ℝ) :
    M2.displacementMoment M 1 r u ≠ ⊤ :=
  M.displacementMoment_one_ne_top_of_one r hr (M.cutMoment_one_ne_top_of_asymptotic hP r) u

/-- Strict subcritical first-moment finiteness gives both required I.5.8 inputs at every
positive cutoff radius: all ordinary moments and the full directional second spatial moment. -/
theorem displacementMoment_one_ne_top_of_subcritical_first
    (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤)
    {r : ℝ} (hr : 0 < r) (u : Fin M.d → ℝ) :
    M2.displacementMoment M 1 r u ≠ ⊤ :=
  M.displacementMoment_one_ne_top_of_one r hr.le
    (cutMoment_ne_top_of_subcritical_first M hβ hsub hr 1) u


/-- The full compact-window package: interval integrability, integrated flux identity and the
almost-everywhere derivative, with both moment inputs discharged from subcritical sharpness. -/
theorem exists_secondDisplacementMoment_flux_package_of_subcritical_first
    (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {I : Set ℝ} {a b : ℝ}, (∀ r ∈ I, R ≤ r) → (∀ r ∈ I, r ≤ R + 1) →
      Set.uIcc a b ⊆ I → ∀ (A : ℕ → Finset M.V), Monotone A →
      (∀ x : M.V, ∃ n, x ∈ A n) →
      ∀ (S : ℕ → Finset (Sym2 M.V)), Monotone S → (∀ e : Sym2 M.V, ∃ n, e ∈ S n) →
      (∀ r ∈ I, r ∉ M.cornerRadii) →
      ∀ (u : Fin M.d → ℝ), a ≤ b →
      IntervalIntegrable (fun r => (spatialFluxLimitENN A
        (fun z : M.V => M2.dot (toVec z) u ^ 2) 0 M.cutProb M.cutEdgeDeriv r).toReal)
        volume a b ∧
      ((∫ r in a..b, (spatialFluxLimitENN A (fun z : M.V => M2.dot (toVec z) u ^ 2)
          0 M.cutProb M.cutEdgeDeriv r).toReal)
        = (M2.displacementMoment M 1 b u).toReal
          - (M2.displacementMoment M 1 a u).toReal) ∧
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          (spatialFluxLimitENN A (fun z : M.V => M2.dot (toVec z) u ^ 2)
            0 M.cutProb M.cutEdgeDeriv x).toReal x := by
  obtain ⟨R, hR1, hR⟩ := M.exists_ae_hasDerivAt_displacementMoment_of_source
  refine ⟨R, hR1, ?_⟩
  intro I a b hRI hIR hsubI A hAmono hA S hSmono hS hcorner u hab
  have hpos : 0 < R + 1 := by linarith
  simpa only [mul_one] using
    (hR hRI hIR hsubI A hAmono hA S hSmono hS hcorner
      (cutMoment_ne_top_of_subcritical_first M hβ hsub hpos 1) 1 u
      (M.displacementMoment_one_ne_top_of_subcritical_first hβ hsub hpos u) hab)

/-- **I.5.8 untruncated second-moment derivative on the subcritical-sharpness source domain.**
The two finite-moment inputs of `exists_ae_hasDerivAt_secondDisplacementMoment_of_source` are
proved here, not appended as target-shaped hypotheses.  All genuine window, corner, interval and
almost-everywhere quantifiers are unchanged. -/
theorem exists_ae_hasDerivAt_secondDisplacementMoment_of_subcritical_first
    (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {I : Set ℝ} {a b : ℝ}, (∀ r ∈ I, R ≤ r) → (∀ r ∈ I, r ≤ R + 1) →
      Set.uIcc a b ⊆ I → ∀ (A : ℕ → Finset M.V), Monotone A →
      (∀ x : M.V, ∃ n, x ∈ A n) →
      ∀ (S : ℕ → Finset (Sym2 M.V)), Monotone S → (∀ e : Sym2 M.V, ∃ n, e ∈ S n) →
      (∀ r ∈ I, r ∉ M.cornerRadii) →
      ∀ (u : Fin M.d → ℝ), a ≤ b →
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          (spatialFluxLimitENN A (fun z : M.V => M2.dot (toVec z) u ^ 2)
            0 M.cutProb M.cutEdgeDeriv x).toReal x := by
  obtain ⟨R, hR1, hR⟩ := M.exists_ae_hasDerivAt_secondDisplacementMoment_of_source
  refine ⟨R, hR1, ?_⟩
  intro I a b hRI hIR hsubI A hAmono hA S hSmono hS hcorner u hab
  have hpos : 0 < R + 1 := by linarith
  exact hR hRI hIR hsubI A hAmono hA S hSmono hS hcorner
    (cutMoment_ne_top_of_subcritical_first M hβ hsub hpos 1) u
    (M.displacementMoment_one_ne_top_of_subcritical_first hβ hsub hpos u) hab


end PercLib.CriticalLRP.Orchestration.SourceModelData

end

/-! ## Principal-axiom audit -/

