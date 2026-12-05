/- Pointwise ghost weights for higher ordinary cutoff moments. -/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.Basic

/-!
# Higher-moment integrated Russo analysis: Ghosts.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.HigherMomentRusso

open Orchestration

variable (M : SourceModelData)

attribute [local instance] Classical.propDecidable

/-- Evaluation of an excluded edge weight on a representative. -/
theorem paperEdgeWeight_mk (p : ℕ) (r : ℝ) (ω : Config M.V) (x y : M.V) :
    paperEdgeWeight M p r ω s(x, y) =
      PivotFlux.binomWeight M p r ω (0 : M.V) x y +
        PivotFlux.binomWeight M p r ω (0 : M.V) y x := Sym2.lift_mk ..

/-- Evaluation of an unexcluded edge weight on a representative. -/
theorem unexclEdgeWeight_mk (p : ℕ) (r : ℝ) (ω : Config M.V) (x y : M.V) :
    unexclEdgeWeight M p r ω s(x, y) =
      unexclPairWeight M p r ω x y + unexclPairWeight M p r ω y x := Sym2.lift_mk ..

/-- Evaluation of the off-support merge majorant. -/
theorem bigEdge_mk (p : ℕ) (ω : Config M.V) (x y : M.V) :
    bigEdge M p ω s(x, y) = bigPair M p ω x y := Sym2.lift_mk ..

/-- The diagonal unexcluded pair is zero. -/
theorem unexclPairWeight_self (p : ℕ) (r : ℝ) (ω : Config M.V) (x : M.V) :
    unexclPairWeight M p r ω x x = 0 := by
  simp [unexclPairWeight]

/-- The diagonal excluded pair is zero. -/
theorem binomWeight_self (p : ℕ) (r : ℝ) (ω : Config M.V) (x : M.V) :
    PivotFlux.binomWeight M p r ω (0 : M.V) x x = 0 := by
  simp [PivotFlux.binomWeight, configIndicator_eq_ite]

/-- The diagonal excluded edge is zero. -/
theorem paperEdgeWeight_diag (p : ℕ) (r : ℝ) (ω : Config M.V) (x : M.V) :
    paperEdgeWeight M p r ω s(x, x) = 0 := by
  simp only [paperEdgeWeight_mk, binomWeight_self, add_zero]

/-- The diagonal unexcluded edge is zero. -/
theorem unexclEdgeWeight_diag (p : ℕ) (r : ℝ) (ω : Config M.V) (x : M.V) :
    unexclEdgeWeight M p r ω s(x, x) = 0 := by
  simp only [unexclEdgeWeight_mk, unexclPairWeight_self, add_zero]

/-- The two ordered edge/pair sums agree by fibre reindexing. -/
theorem tsum_paperEdgeWeight_eq (p : ℕ) (r : ℝ) (ω : Config M.V) :
    (∑' e : Sym2 M.V, paperEdgeWeight M p r ω e) = PivotFlux.paperSumP M p r ω := by
  rw [← tsum_pairs_eq_tsum_sym2 (φ := fun b c => PivotFlux.binomWeight M p r ω 0 b c)
    (ε := paperEdgeWeight M p r ω) (binomWeight_self M p r ω)
    (paperEdgeWeight_mk M p r ω), ENNReal.tsum_prod]
  rfl

/-- The two unexcluded edge/pair sums agree by fibre reindexing. -/
theorem tsum_unexclEdgeWeight_eq (p : ℕ) (r : ℝ) (ω : Config M.V) :
    (∑' e : Sym2 M.V, unexclEdgeWeight M p r ω e) =
      ∑' b : M.V, ∑' c : M.V, unexclPairWeight M p r ω b c := by
  rw [← tsum_pairs_eq_tsum_sym2 (φ := unexclPairWeight M p r ω)
    (ε := unexclEdgeWeight M p r ω) (unexclPairWeight_self M p r ω)
    (unexclEdgeWeight_mk M p r ω), ENNReal.tsum_prod]

/-- Dropping the exclusion indicator only enlarges an oriented pair. -/
theorem binomWeight_le_unexclPairWeight (p : ℕ) (r : ℝ) (ω : Config M.V) (b c : M.V) :
    PivotFlux.binomWeight M p r ω (0 : M.V) b c ≤ unexclPairWeight M p r ω b c := by
  by_cases hbc : b = c
  · subst hbc
    rw [binomWeight_self, unexclPairWeight_self]
  by_cases hconn : Connects ω b c
  · have hz : PivotFlux.binomWeight M p r ω (0 : M.V) b c = 0 := by
      simp [PivotFlux.binomWeight, configIndicator_eq_ite, hconn]
    rw [hz]
    exact zero_le
  · simp only [PivotFlux.binomWeight, unexclPairWeight, configIndicator_eq_ite,
      Set.mem_ofPred_eq]
    rw [ite_eq_right hbc, ite_eq_left hconn]
    simp only [one_mul, mul_one]
    exact le_rfl

/-- Dropping the exclusion indicator only enlarges an edge. -/
theorem paperEdgeWeight_le_unexclEdgeWeight (p : ℕ) (r : ℝ) (ω : Config M.V) (e : Sym2 M.V) :
    paperEdgeWeight M p r ω e ≤ unexclEdgeWeight M p r ω e := by
  induction e using Sym2.ind with
  | h x y =>
    rw [paperEdgeWeight_mk, unexclEdgeWeight_mk]
    exact add_le_add (binomWeight_le_unexclPairWeight M p r ω x y)
      (binomWeight_le_unexclPairWeight M p r ω y x)

/-- The unexcluded oriented weight is finite when all clusters are finite. -/
theorem unexclPairWeight_ne_top (p : ℕ) (r : ℝ) (ω : Config M.V) (b c : M.V)
    (_hfin : ∀ v : M.V, clusterVol ω v ≠ ⊤) : unexclPairWeight M p r ω b c ≠ ⊤ := by
  simp only [unexclPairWeight]
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by split_ifs <;> simp)
      (by rw [configIndicator_eq_ite]; split_ifs <;> simp)) (by split_ifs <;> simp))
      ENNReal.ofReal_ne_top

/-- The unexcluded edge weight is finite when all clusters are finite. -/
theorem unexclEdgeWeight_ne_top (p : ℕ) (r : ℝ) (ω : Config M.V) (e : Sym2 M.V)
    (hfin : ∀ v : M.V, clusterVol ω v ≠ ⊤) : unexclEdgeWeight M p r ω e ≠ ⊤ := by
  induction e using Sym2.ind with
  | h x y =>
    rw [unexclEdgeWeight_mk]
    exact ENNReal.add_ne_top.mpr
      ⟨unexclPairWeight_ne_top M p r ω x y hfin, unexclPairWeight_ne_top M p r ω y x hfin⟩

/-- The merge majorant is monotone without any real conversion. -/
theorem bigEdge_mono (p : ℕ) {ω ω' : Config M.V} (h : ω ⊆ ω') (e : Sym2 M.V) :
    bigEdge M p ω e ≤ bigEdge M p ω' e := by
  induction e using Sym2.ind with
  | h x y =>
    rw [bigEdge_mk, bigEdge_mk]
    simp only [bigPair]
    gcongr
    · exact clusterVol_mono h 0
    · exact clusterVol_mono h x
    · exact clusterVol_mono h y

/-- The merge majorant is finite at finite clusters. -/
theorem bigEdge_ne_top (p : ℕ) (ω : Config M.V) (e : Sym2 M.V)
    (hfin : ∀ v : M.V, clusterVol ω v ≠ ⊤) : bigEdge M p ω e ≠ ⊤ := by
  induction e using Sym2.ind with
  | h x y =>
    rw [bigEdge_mk]
    simp only [bigPair]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
        (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top (by norm_num), by norm_num⟩))
      (ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top (hfin 0), ENNReal.pow_ne_top (hfin x)⟩,
          ENNReal.pow_ne_top (hfin y)⟩)

/-- Real increment monotonicity, via the binomial expansion. -/
theorem pow_add_sub_pow_mono (p : ℕ) {a a' b b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haa : a ≤ a') (hbb : b ≤ b') :
    (a + b) ^ p - a ^ p ≤ (a' + b') ^ p - a' ^ p := by
  rw [FiniteVolume.RussoHandoff.add_pow_sub_pow,
    FiniteVolume.RussoHandoff.add_pow_sub_pow]
  apply Finset.sum_le_sum
  intro ℓ _
  have ha' : 0 ≤ a' := ha.trans haa
  have hb' : 0 ≤ b' := hb.trans hbb
  gcongr

/-- The unexcluded weight is monotone after deleting edges, provided the larger
configuration has finite clusters. -/
theorem unexclPairWeight_mono (p : ℕ) (r : ℝ) {ω ω' : Config M.V} (h : ω ⊆ ω')
    (hfin : ∀ v : M.V, clusterVol ω' v ≠ ⊤) (b c : M.V) :
    unexclPairWeight M p r ω b c ≤ unexclPairWeight M p r ω' b c := by
  have hc : configIndicator {η : Config M.V | Connects η (0 : M.V) b} ω ≤
      configIndicator {η : Config M.V | Connects η (0 : M.V) b} ω' := by
    rw [configIndicator_eq_ite, configIndicator_eq_ite]
    simp only [Set.mem_ofPred_eq]
    by_cases hb : Connects ω (0 : M.V) b
    · rw [ite_eq_left hb, ite_eq_left (connects_mono h hb)]
    · rw [ite_eq_right hb]
      exact zero_le
  have hb : clusterVolR ω b ≤ clusterVolR ω' b := by
    rw [clusterVolR_eq_toReal, clusterVolR_eq_toReal]
    exact ENNReal.toReal_mono (hfin b) (clusterVol_mono h b)
  have hcv : clusterVolR ω c ≤ clusterVolR ω' c := by
    rw [clusterVolR_eq_toReal, clusterVolR_eq_toReal]
    exact ENNReal.toReal_mono (hfin c) (clusterVol_mono h c)
  have harith : ENNReal.ofReal ((clusterVolR ω b + clusterVolR ω c) ^ p - clusterVolR ω b ^ p) ≤
      ENNReal.ofReal ((clusterVolR ω' b + clusterVolR ω' c) ^ p - clusterVolR ω' b ^ p) :=
    ENNReal.ofReal_le_ofReal (pow_add_sub_pow_mono (p := p)
      (clusterVolR_nonneg ω b) (clusterVolR_nonneg ω c) hb hcv)
  simp only [unexclPairWeight]
  gcongr

/-- Monotonicity of the unexcluded edge weight at finite clusters. -/
theorem unexclEdgeWeight_mono (p : ℕ) (r : ℝ) {ω ω' : Config M.V} (h : ω ⊆ ω')
    (hfin : ∀ v : M.V, clusterVol ω' v ≠ ⊤) (e : Sym2 M.V) :
    unexclEdgeWeight M p r ω e ≤ unexclEdgeWeight M p r ω' e := by
  induction e using Sym2.ind with
  | h x y =>
    rw [unexclEdgeWeight_mk, unexclEdgeWeight_mk]
    exact add_le_add (unexclPairWeight_mono M p r h hfin x y)
      (unexclPairWeight_mono M p r h hfin y x)

/-- Closing one edge only decreases the unexcluded ghost at a finite configuration. -/
theorem unexclEdgeWeight_sdiff_le (p : ℕ) (r : ℝ) (ω : Config M.V) (e : Sym2 M.V)
    (hfin : ∀ v : M.V, clusterVol ω v ≠ ⊤) :
    unexclEdgeWeight M p r (ω \ {e}) e ≤ unexclEdgeWeight M p r ω e :=
  unexclEdgeWeight_mono M p r (fun _ ha => Set.mem_of_mem_sdiff ha) hfin e

/-- Connection indicators are symmetric. -/
theorem connects_indicator_swap_set (a b : M.V) :
    {ω : Config M.V | Connects ω a b} = {ω : Config M.V | Connects ω b a} := by
  ext ω
  exact ⟨fun h => connects_symm h, fun h => connects_symm h⟩

/-- The connection correction sums to `2^p |K_0|^(p+2)`. -/
theorem tsum_tsum_connCorr (p : ℕ) (ω : Config M.V) :
    (∑' b : M.V, ∑' c : M.V, (2 : ℝ≥0∞) ^ p * clusterVol ω (0 : M.V) ^ p *
      configIndicator {η : Config M.V | Connects η (0 : M.V) b} ω *
        configIndicator {η : Config M.V | Connects η b c} ω) =
      (2 : ℝ≥0∞) ^ p * clusterVol ω (0 : M.V) ^ (p + 2) := by
  have hsymm (b : M.V) :
      (∑' c : M.V, configIndicator {η : Config M.V | Connects η b c} ω) = clusterVol ω b := by
    rw [← tsum_connects_indicator ω b]
    exact tsum_congr fun c => by rw [connects_indicator_swap_set M b c]
  calc
    _ = ∑' b : M.V, (2 : ℝ≥0∞) ^ p * clusterVol ω (0 : M.V) ^ p *
        (clusterVol ω b * configIndicator {η : Config M.V | Connects η b (0 : M.V)} ω) := by
      apply tsum_congr
      intro b
      rw [ENNReal.tsum_mul_left, hsymm, connects_indicator_swap_set M (0 : M.V) b]
      ring
    _ = (2 : ℝ≥0∞) ^ p * clusterVol ω (0 : M.V) ^ p *
        (∑' b : M.V, clusterVol ω b * configIndicator {η : Config M.V | Connects η b 0} ω) := by
      rw [ENNReal.tsum_mul_left]
    _ = (2 : ℝ≥0∞) ^ p * clusterVol ω (0 : M.V) ^ (p + 2) := by
      rw [PivotFlux.tsum_clusterVol_mul_connects]
      ring

/-- The unexcluded pair is the excluded pair plus a connected-triple correction. -/
theorem unexclPairWeight_le_binom_add (p : ℕ) (r : ℝ) (ω : Config M.V) (b c : M.V) :
    unexclPairWeight M p r ω b c ≤
      PivotFlux.binomWeight M p r ω (0 : M.V) b c +
        (2 : ℝ≥0∞) ^ p * clusterVol ω (0 : M.V) ^ p *
          configIndicator {η : Config M.V | Connects η (0 : M.V) b} ω *
            configIndicator {η : Config M.V | Connects η b c} ω := by
  by_cases h0b : Connects ω (0 : M.V) b
  swap
  · have hz : unexclPairWeight M p r ω b c = 0 := by
      simp [unexclPairWeight, configIndicator_eq_ite, h0b]
    rw [hz]
    exact zero_le
  by_cases hbc : Connects ω b c
  swap
  · have hne : b ≠ c := fun h => hbc (h ▸ connects_refl ω c)
    have heq : unexclPairWeight M p r ω b c =
        PivotFlux.binomWeight M p r ω (0 : M.V) b c := by
      simp [PivotFlux.binomWeight, unexclPairWeight, configIndicator_eq_ite,
        h0b, hbc, hne]
    rw [heq]
    exact le_add_of_nonneg_right (by positivity)
  have hVb : clusterVol ω b = clusterVol ω (0 : M.V) := (clusterVol_eq_of_connects h0b).symm
  have hVc : clusterVol ω c = clusterVol ω (0 : M.V) :=
    (clusterVol_eq_of_connects (connects_trans h0b hbc)).symm
  have hVbR : clusterVolR ω b = clusterVolR ω (0 : M.V) := by
    rw [clusterVolR_eq_toReal, clusterVolR_eq_toReal, hVb]
  have hVcR : clusterVolR ω c = clusterVolR ω (0 : M.V) := by
    rw [clusterVolR_eq_toReal, clusterVolR_eq_toReal, hVc]
  have hle : unexclPairWeight M p r ω b c ≤
      (2 : ℝ≥0∞) ^ p * clusterVol ω (0 : M.V) ^ p *
        configIndicator {η : Config M.V | Connects η (0 : M.V) b} ω *
          configIndicator {η : Config M.V | Connects η b c} ω := by
    simp only [unexclPairWeight, configIndicator_eq_ite, Set.mem_ofPred_eq,
      h0b, hbc, ite_true, mul_one]
    rw [hVbR, hVcR]
    by_cases htop : clusterVol ω (0 : M.V) = ⊤
    · have hR0 : clusterVolR ω (0 : M.V) = 0 := by
        rw [clusterVolR_eq_toReal, htop]
        rfl
      simp [hR0]
    · have hR : clusterVol ω (0 : M.V) = ENNReal.ofReal (clusterVolR ω (0 : M.V)) :=
        BinomialI41.clusterVol_eq_ofReal_clusterVolR htop
      have hdiff : ENNReal.ofReal
          ((clusterVolR ω (0 : M.V) + clusterVolR ω (0 : M.V)) ^ p - clusterVolR ω 0 ^ p) ≤
          (2 : ℝ≥0∞) ^ p * clusterVol ω (0 : M.V) ^ p := by
        calc
          _ ≤ ENNReal.ofReal ((clusterVolR ω (0 : M.V) + clusterVolR ω (0 : M.V)) ^ p) :=
            ENNReal.ofReal_le_ofReal (sub_le_self _ (pow_nonneg (clusterVolR_nonneg ω 0) p))
          _ = (2 : ℝ≥0∞) ^ p * clusterVol ω (0 : M.V) ^ p := by
            rw [hR, show clusterVolR ω (0 : M.V) + clusterVolR ω (0 : M.V) =
              2 * clusterVolR ω (0 : M.V) by ring, mul_pow,
              ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ p),
              ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2),
              ENNReal.ofReal_pow (clusterVolR_nonneg ω 0)]
            norm_num
      calc
        (if b = c then (0 : ℝ≥0∞) else 1) * (if M.S.dist c b ≤ r then 1 else 0) *
            ENNReal.ofReal ((clusterVolR ω 0 + clusterVolR ω 0) ^ p - clusterVolR ω 0 ^ p)
            ≤ 1 * 1 * ((2 : ℝ≥0∞) ^ p * clusterVol ω (0 : M.V) ^ p) := by
          gcongr
          · split_ifs <;> simp
          · split_ifs <;> simp
        _ = (2 : ℝ≥0∞) ^ p * clusterVol ω (0 : M.V) ^ p := by ring
  exact hle.trans (le_add_of_nonneg_left (by positivity))

/-- The complete unexcluded pair mass is bounded by the paper mass and one higher moment. -/
theorem tsum_tsum_unexclPairWeight_le (p : ℕ) (r : ℝ) (ω : Config M.V) :
    (∑' b : M.V, ∑' c : M.V, unexclPairWeight M p r ω b c) ≤
      PivotFlux.paperSumP M p r ω + (2 : ℝ≥0∞) ^ p * clusterVol ω (0 : M.V) ^ (p + 2) := by
  calc
    _ ≤ ∑' b : M.V, ∑' c : M.V, (PivotFlux.binomWeight M p r ω (0 : M.V) b c +
        (2 : ℝ≥0∞) ^ p * clusterVol ω (0 : M.V) ^ p *
          configIndicator {η : Config M.V | Connects η (0 : M.V) b} ω *
            configIndicator {η : Config M.V | Connects η b c} ω) :=
      by exact ENNReal.tsum_le_tsum fun b => ENNReal.tsum_le_tsum fun c =>
        unexclPairWeight_le_binom_add M p r ω b c
    _ = PivotFlux.paperSumP M p r ω + (2 : ℝ≥0∞) ^ p * clusterVol ω 0 ^ (p + 2) := by
      rw [← tsum_tsum_connCorr]
      simp only [PivotFlux.paperSumP]
      conv_rhs => rw [← ENNReal.tsum_add]
      exact tsum_congr fun b => ENNReal.tsum_add

end PercLib.CriticalLRP.HigherMomentRusso
