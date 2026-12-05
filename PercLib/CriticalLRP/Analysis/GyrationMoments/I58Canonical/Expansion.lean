module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Canonical.Main
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.Algebra
public import PercLib.CriticalLRP.VolumeMoments.I58Collapse
public import PercLib.CriticalLRP.Analysis.Cutoff.SecondMoment.Transport.ToReal

/-!
# Per-site six-term expansion and four-plus-BC identity

All statements in this file are pointwise on finite-cluster configurations.  This is the exact
algebra valid almost everywhere under a finite first cutoff moment; global Bochner integration
is a separate step and is not hidden in these statements.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

open MeasureTheory Measure Filter Finset
open scoped ENNReal NNReal Topology

@[expose] public section

namespace PercLib.CriticalLRP.I58Canonical

open PercLib.CriticalLRP Orchestration I58FluxTransport

attribute [local instance] Classical.propDecidable

variable {d : ℕ}

/-- Additivity of the lattice directional pairing. -/
theorem dotR_add (u : Fin d → ℝ) (x y : Lat d) :
    dotR u (x + y) = dotR u x + dotR u y := by
  simp [dotR, Finset.sum_add_distrib, mul_add]

/-- Subtraction for the lattice directional pairing. -/
theorem dotR_sub (u : Fin d → ℝ) (x y : Lat d) :
    dotR u (x - y) = dotR u x - dotR u y := by
  simp [dotR, Finset.sum_sub_distrib, mul_sub]

/-- A cluster-supported real series is its finite `toFinset` sum when the cluster is finite. -/
theorem tsum_connR_mul_eq_sum {a : Lat d} {ω : Config (Lat d)}
    (hfin : (cluster ω a).Finite) (f : Lat d → ℝ) :
    (∑' x, connR a x ω * f x) = ∑ x ∈ hfin.toFinset, f x := by
  rw [tsum_eq_sum (s := hfin.toFinset) ?_]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hc : Connects ω a x := mem_cluster_iff.mp (hfin.mem_toFinset.mp hx)
    simp [connR, hc]
  · intro x hx
    have hc : ¬ Connects ω a x := fun h =>
      hx (hfin.mem_toFinset.mpr (mem_cluster_iff.mpr h))
    simp [connR, hc]

/-- Finite-cluster formula for the shifted second directional moment. -/
theorem shiftedQuadraticClusterMoment_eq_sum {a y : Lat d} {ω : Config (Lat d)}
    (hfin : (cluster ω a).Finite) (u : Fin d → ℝ) :
    shiftedQuadraticClusterMoment u a y ω =
      ∑ z ∈ hfin.toFinset, dotR u (z - y) ^ 2 :=
  tsum_connR_mul_eq_sum hfin _

/-- Finite-cluster formula for the second directional moment. -/
theorem quadraticClusterMoment_eq_sum {a : Lat d} {ω : Config (Lat d)}
    (hfin : (cluster ω a).Finite) (u : Fin d → ℝ) :
    quadraticClusterMoment u a ω = ∑ z ∈ hfin.toFinset, dotR u z ^ 2 :=
  tsum_connR_mul_eq_sum hfin _

/-- Finite-cluster formula for the shifted first directional moment. -/
theorem shiftedLinearClusterMoment_eq_sum {a y : Lat d} {ω : Config (Lat d)}
    (hfin : (cluster ω a).Finite) (u : Fin d → ℝ) :
    shiftedLinearClusterMoment u a y ω = ∑ z ∈ hfin.toFinset, dotR u (z - y) :=
  tsum_connR_mul_eq_sum hfin _

/-- Finite-cluster formula for the first directional moment. -/
theorem linearClusterMoment_eq_sum {a : Lat d} {ω : Config (Lat d)}
    (hfin : (cluster ω a).Finite) (u : Fin d → ℝ) :
    linearClusterMoment u a ω = ∑ x ∈ hfin.toFinset, dotR u x :=
  tsum_connR_mul_eq_sum hfin _

/-- A finite cluster volume is the cardinality of its finite cluster set. -/
theorem clusterVol_toReal_eq_card {a : Lat d} {ω : Config (Lat d)}
    (hfin : (cluster ω a).Finite) :
    (clusterVol ω a).toReal = (hfin.toFinset.card : ℝ) := by
  rw [clusterVol_eq_encard, encard_coe_eq_ncard_coe hfin]
  simp [Set.ncard_eq_toFinset_card _ hfin]

/-- The raw transported per-site flux is a double finite-cluster sum. -/
theorem rawFluxTermB_double_sum (χ : Lat d → ℝ) (u : Fin d → ℝ) (y : Lat d)
    (ω : Config (Lat d)) (h0fin : (cluster ω 0).Finite) (hyfin : (cluster ω y).Finite) :
    rawFluxTermB χ u y ω = χ y * (discR y 0 ω *
      ∑ x ∈ h0fin.toFinset, ∑ z ∈ hyfin.toFinset, dotR u (z - x) ^ 2) := by
  have hinner : ∀ x : Lat d,
      (∑' z, connR y z ω * dotR u (z - x) ^ 2) =
        ∑ z ∈ hyfin.toFinset, dotR u (z - x) ^ 2 :=
    fun x => tsum_connR_mul_eq_sum hyfin _
  have houter : (∑' x, connR 0 x ω * ∑' z, connR y z ω * dotR u (z - x) ^ 2) =
      ∑ x ∈ h0fin.toFinset, ∑ z ∈ hyfin.toFinset, dotR u (z - x) ^ 2 := by
    calc
      (∑' x, connR 0 x ω * ∑' z, connR y z ω * dotR u (z - x) ^ 2) =
          ∑' x, connR 0 x ω * ∑ z ∈ hyfin.toFinset, dotR u (z - x) ^ 2 :=
        tsum_congr fun x => congrArg (connR 0 x ω * ·) (hinner x)
      _ = ∑ x ∈ h0fin.toFinset, ∑ z ∈ hyfin.toFinset, dotR u (z - x) ^ 2 :=
        tsum_connR_mul_eq_sum h0fin _
  simp only [rawFluxTermB, houter]

/-- The exact six-term expansion on arbitrary finite vertex sets.  The displacement identity is
the accepted `I528` identity; no graph or probability structure is needed here. -/
theorem six_expansion_finset (u : Fin d → ℝ) (A C : Finset (Lat d)) (y : Lat d) :
    (∑ x ∈ A, ∑ z ∈ C, dotR u (z - x) ^ 2) =
      (A.card : ℝ) * (∑ z ∈ C, dotR u (z - y) ^ 2)
        + (A.card : ℝ) * ((C.card : ℝ) * dotR u y ^ 2)
        + (C.card : ℝ) * (∑ x ∈ A, dotR u x ^ 2)
        + (-2) * ((C.card : ℝ) * (dotR u y * (∑ x ∈ A, dotR u x)))
        + 2 * ((A.card : ℝ) * (dotR u y * (∑ z ∈ C, dotR u (z - y))))
        + (-2) * ((∑ z ∈ C, dotR u (z - y)) * (∑ x ∈ A, dotR u x)) := by
  have hpt : ∀ x z : Lat d, dotR u (z - x) ^ 2 =
      dotR u (z - y) ^ 2 + dotR u y ^ 2 + dotR u x ^ 2
        + (-2) * (dotR u y * dotR u x)
        + 2 * (dotR u y * dotR u (z - y))
        + (-2) * (dotR u (z - y) * dotR u x) := by
    intro x z
    have hdisp := I528.displacement_identity z x y
    have hvec : z - x = (z - y) + (y - x) := by abel
    have hdot : dotR u (z - x) = dotR u (z - y) + (dotR u y - dotR u x) := by
      simp only [hvec, dotR_add, dotR_sub]
    rw [hdot]
    ring
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => hpt x z))]
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- **Six-term source expansion at one site, on finite clusters.**  The coefficients are
`1,1,1,+2,-2,-2`; the signed `D,E,F` terms remain distinct. -/
theorem rawFluxTermB_eq_six (χ : Lat d → ℝ) (u : Fin d → ℝ) (y : Lat d)
    (ω : Config (Lat d)) (h0fin : (cluster ω 0).Finite) (hyfin : (cluster ω y).Finite) :
    rawFluxTermB χ u y ω = sixTermA χ u y ω + sixTermB χ u y ω + sixTermC χ u y ω
      + 2 * dfTermD χ u y ω - 2 * sixTermE χ u y ω - 2 * dfTermF χ u y ω := by
  have hraw := rawFluxTermB_double_sum χ u y ω h0fin hyfin
  have hv0 := clusterVol_toReal_eq_card h0fin
  have hvy := clusterVol_toReal_eq_card hyfin
  have hlin0 := linearClusterMoment_eq_sum h0fin u
  have hliny := shiftedLinearClusterMoment_eq_sum hyfin (a := y) (y := y) u
  have hquad0 := quadraticClusterMoment_eq_sum h0fin u
  have hquady := shiftedQuadraticClusterMoment_eq_sum hyfin (a := y) (y := y) u
  have h6 := six_expansion_finset u h0fin.toFinset hyfin.toFinset y
  rw [hraw]
  unfold sixTermA sixTermB sixTermC sixTermE dfTermD dfTermF
  rw [hv0, hvy, hlin0, hliny, hquad0, hquady, h6]
  ring

/-- **Four source terms plus the explicit BC exchange defect, on finite clusters.**
The four coefficients are `1,2,-2,-4`, and the two BC halves are not cancelled here. -/
theorem rawFluxTermB_eq_four_add_exchange (χ : Lat d → ℝ) (u : Fin d → ℝ) (y : Lat d)
    (ω : Config (Lat d)) (h0fin : (cluster ω 0).Finite) (hyfin : (cluster ω y).Finite) :
    rawFluxTermB χ u y ω = sixTermA χ u y ω + 2 * sixTermC χ u y ω
      - 2 * sixTermE χ u y ω - 4 * dfTermF χ u y ω
      + (bcFirst χ u y ω - bcSecond χ u y ω) := by
  have hraw := rawFluxTermB_double_sum χ u y ω h0fin hyfin
  have hv0 := clusterVol_toReal_eq_card h0fin
  have hvy := clusterVol_toReal_eq_card hyfin
  have hlin0 := linearClusterMoment_eq_sum h0fin u
  have hliny := shiftedLinearClusterMoment_eq_sum hyfin (a := y) (y := y) u
  have hquad0 := quadraticClusterMoment_eq_sum h0fin u
  have hquadY := quadraticClusterMoment_eq_sum hyfin u
  have hquad0y := shiftedQuadraticClusterMoment_eq_sum h0fin (a := 0) (y := y) u
  have h6 := six_expansion_finset u h0fin.toFinset hyfin.toFinset y
  have hshift := I58.sum_q_shift u hyfin.toFinset y
  have hsub := I58.sum_q_sub_shift u h0fin.toFinset y
  rw [hraw]
  unfold sixTermA sixTermC sixTermE dfTermF bcFirst bcSecond
  rw [hv0, hvy, hlin0, hliny, hquad0, hquadY, hquad0y, h6]
  simp only [I58.qrel, I58.drel, I58.q, I58.dot] at hshift hsub
  simp only [dotR]
  rw [hshift, hsub]
  ring

/-- Real-to-extended conversion of the real connection indicator. -/
theorem ofReal_connR {a b : Lat d} (ω : Config (Lat d)) :
    ENNReal.ofReal (connR a b ω) = indC a b ω := by
  by_cases h : Connects ω a b <;> simp [connR, indC, configIndicator, h]

/-- Real-to-extended conversion of the real disconnection indicator. -/
theorem ofReal_discR {a b : Lat d} (ω : Config (Lat d)) :
    ENNReal.ofReal (discR a b ω) = indN a b ω := by
  by_cases h : ¬ Connects ω a b <;> simp [discR, indN, configIndicator, h]

/-- Nonnegativity of the real disconnection indicator. -/
theorem discR_nonneg {a b : Lat d} (ω : Config (Lat d)) : 0 ≤ discR a b ω := by
  by_cases h : ¬ Connects ω a b <;> simp [discR, h]

/-- On finite clusters, `rawFluxTermB` is exactly the real shadow of its `termB/qWeight`
source summand. -/
theorem ofReal_rawFluxTermB (χ : Lat d → ℝ) (u : Fin d → ℝ) (y : Lat d)
    (ω : Config (Lat d)) (hχ : 0 ≤ χ y)
    (h0fin : (cluster ω 0).Finite) (hyfin : (cluster ω y).Finite) :
    ENNReal.ofReal (rawFluxTermB χ u y ω) =
      ∑' x, ∑' z, ENNReal.ofReal (χ y) * termB (qWeight u) x y z ω := by
  have hraw := rawFluxTermB_double_sum χ u y ω h0fin hyfin
  have hleft : ENNReal.ofReal (rawFluxTermB χ u y ω) =
      ENNReal.ofReal (χ y) * ENNReal.ofReal (discR y 0 ω) *
        ∑ x ∈ h0fin.toFinset, ∑ z ∈ hyfin.toFinset, qWeight u (z - x) := by
    rw [hraw, ENNReal.ofReal_mul hχ, ENNReal.ofReal_mul (discR_nonneg ω),
      ENNReal.ofReal_sum_of_nonneg (fun x _ => Finset.sum_nonneg fun z _ => sq_nonneg _)]
    simp only [qWeight, ENNReal.ofReal_sum_of_nonneg (fun z _ => sq_nonneg _)]
    ring
  have hright : (∑' x, ∑' z, ENNReal.ofReal (χ y) * termB (qWeight u) x y z ω) =
      ∑ x ∈ h0fin.toFinset, ∑ z ∈ hyfin.toFinset,
        ENNReal.ofReal (χ y) * (indN y 0 ω * qWeight u (z - x)) := by
    rw [tsum_eq_sum (s := h0fin.toFinset) ?_]
    · apply Finset.sum_congr rfl
      intro x hx
      have hxc : Connects ω 0 x := mem_cluster_iff.mp (h0fin.mem_toFinset.mp hx)
      rw [tsum_eq_sum (s := hyfin.toFinset) ?_]
      · apply Finset.sum_congr rfl
        intro z hz
        have hzc : Connects ω y z := mem_cluster_iff.mp (hyfin.mem_toFinset.mp hz)
        simp [termB, indC, configIndicator, hxc, hzc]
      · intro z hz
        have hzc : ¬ Connects ω y z := fun h =>
          hz (hyfin.mem_toFinset.mpr (mem_cluster_iff.mpr h))
        simp [termB, indC, configIndicator, hzc]
    · intro x hx
      have hxc : ¬ Connects ω 0 x := fun h =>
        hx (h0fin.mem_toFinset.mpr (mem_cluster_iff.mpr h))
      simp [termB, indC, configIndicator, hxc]
  rw [hleft, hright, ofReal_discR]
  simp only [← Finset.mul_sum]
  ring

/-- Finiteness of an extended cluster cardinality is finiteness of the cluster set. -/
theorem finite_cluster_of_ne_top {a : Lat d} {ω : Config (Lat d)}
    (h : clusterVol ω a ≠ ⊤) : (cluster ω a).Finite :=
  Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp h)

namespace Orchestration.SourceModelData

variable (M : SourceModelData)

/-- The six-term identity holds almost everywhere at the actual cutoff law. -/
theorem ae_rawFluxTermB_eq_six {r : ℝ} (hvol : M.cutMoment 1 r ≠ ⊤)
    (χ : Lat M.d → ℝ) (u : Fin M.d → ℝ) (y : Lat M.d) :
    ∀ᵐ ω ∂(M.cutLaw r), rawFluxTermB χ u y ω =
      sixTermA χ u y ω + sixTermB χ u y ω + sixTermC χ u y ω
        + 2 * dfTermD χ u y ω - 2 * sixTermE χ u y ω - 2 * dfTermF χ u y ω := by
  filter_upwards [PivotFlux.ae_forall_lt_top_clusterVol M r hvol] with ω hω
  exact rawFluxTermB_eq_six χ u y ω (finite_cluster_of_ne_top (hω 0).ne)
    (finite_cluster_of_ne_top (hω y).ne)

/-- The four-plus-BC identity holds almost everywhere at the actual cutoff law. -/
theorem ae_rawFluxTermB_eq_four_add_exchange {r : ℝ} (hvol : M.cutMoment 1 r ≠ ⊤)
    (χ : Lat M.d → ℝ) (u : Fin M.d → ℝ) (y : Lat M.d) :
    ∀ᵐ ω ∂(M.cutLaw r), rawFluxTermB χ u y ω =
      sixTermA χ u y ω + 2 * sixTermC χ u y ω
        - 2 * sixTermE χ u y ω - 4 * dfTermF χ u y ω
        + (bcFirst χ u y ω - bcSecond χ u y ω) := by
  filter_upwards [PivotFlux.ae_forall_lt_top_clusterVol M r hvol] with ω hω
  exact rawFluxTermB_eq_four_add_exchange χ u y ω (finite_cluster_of_ne_top (hω 0).ne)
    (finite_cluster_of_ne_top (hω y).ne)

/-- Bochner-integral six-term identity on the actual cutoff law.  The six component
integrability assumptions are the precisely needed linearity domain; finite first cutoff moment
is used only to obtain the pointwise identity almost everywhere. -/
theorem integral_rawFluxTermB_eq_six {r : ℝ} (hvol : M.cutMoment 1 r ≠ ⊤)
    (χ : Lat M.d → ℝ) (u : Fin M.d → ℝ) (y : Lat M.d)
    (hA : Integrable (sixTermA χ u y) (M.cutLaw r))
    (hB : Integrable (sixTermB χ u y) (M.cutLaw r))
    (hC : Integrable (sixTermC χ u y) (M.cutLaw r))
    (hD : Integrable (dfTermD χ u y) (M.cutLaw r))
    (hE : Integrable (sixTermE χ u y) (M.cutLaw r))
    (hF : Integrable (dfTermF χ u y) (M.cutLaw r)) :
    (∫ ω, rawFluxTermB χ u y ω ∂(M.cutLaw r)) =
      (∫ ω, sixTermA χ u y ω ∂(M.cutLaw r))
        + (∫ ω, sixTermB χ u y ω ∂(M.cutLaw r))
        + (∫ ω, sixTermC χ u y ω ∂(M.cutLaw r))
        + 2 * (∫ ω, dfTermD χ u y ω ∂(M.cutLaw r))
        - 2 * (∫ ω, sixTermE χ u y ω ∂(M.cutLaw r))
        - 2 * (∫ ω, dfTermF χ u y ω ∂(M.cutLaw r)) := by
  have hAB := hA.add hB
  have hABC := hAB.add hC
  have hD2 := hD.const_mul (2 : ℝ)
  have hE2 := hE.const_mul (2 : ℝ)
  have hF2 := hF.const_mul (2 : ℝ)
  have hpoint := ae_rawFluxTermB_eq_six M hvol χ u y
  calc
    (∫ ω, rawFluxTermB χ u y ω ∂(M.cutLaw r)) =
        ∫ ω, (sixTermA χ u y ω + sixTermB χ u y ω + sixTermC χ u y ω
          + 2 * dfTermD χ u y ω - 2 * sixTermE χ u y ω - 2 * dfTermF χ u y ω)
          ∂(M.cutLaw r) := integral_congr_ae hpoint
    _ = (∫ ω, sixTermA χ u y ω ∂(M.cutLaw r))
        + (∫ ω, sixTermB χ u y ω ∂(M.cutLaw r))
        + (∫ ω, sixTermC χ u y ω ∂(M.cutLaw r))
        + 2 * (∫ ω, dfTermD χ u y ω ∂(M.cutLaw r))
        - 2 * (∫ ω, sixTermE χ u y ω ∂(M.cutLaw r))
        - 2 * (∫ ω, dfTermF χ u y ω ∂(M.cutLaw r)) := by
      have h1 := integral_add hA hB
      have h2 := integral_add hAB hC
      have h3 := integral_add hABC hD2
      have h4 := integral_sub (hABC.add hD2) hE2
      simp only [Pi.add_apply, integral_const_mul] at h1 h2 h3 h4 ⊢
      exact (integral_sub ((hABC.add hD2).sub hE2) hF2).trans (by
        simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul]
        linear_combination h4 + h3 + h2 + h1)

/-- Bochner-integral four-plus-BC identity on the actual cutoff law.  This does not assume that
the exchange defect or either covariance gap vanishes. -/
theorem integral_rawFluxTermB_eq_four_add_exchange {r : ℝ} (hvol : M.cutMoment 1 r ≠ ⊤)
    (χ : Lat M.d → ℝ) (u : Fin M.d → ℝ) (y : Lat M.d)
    (hA : Integrable (sixTermA χ u y) (M.cutLaw r))
    (hC : Integrable (sixTermC χ u y) (M.cutLaw r))
    (hE : Integrable (sixTermE χ u y) (M.cutLaw r))
    (hF : Integrable (dfTermF χ u y) (M.cutLaw r))
    (hbc1 : Integrable (bcFirst χ u y) (M.cutLaw r))
    (hbc2 : Integrable (bcSecond χ u y) (M.cutLaw r)) :
    (∫ ω, rawFluxTermB χ u y ω ∂(M.cutLaw r)) =
      (∫ ω, sixTermA χ u y ω ∂(M.cutLaw r))
        + 2 * (∫ ω, sixTermC χ u y ω ∂(M.cutLaw r))
        - 2 * (∫ ω, sixTermE χ u y ω ∂(M.cutLaw r))
        - 4 * (∫ ω, dfTermF χ u y ω ∂(M.cutLaw r))
        + ((∫ ω, bcFirst χ u y ω ∂(M.cutLaw r))
          - (∫ ω, bcSecond χ u y ω ∂(M.cutLaw r))) := by
  have hC2 := hC.const_mul (2 : ℝ)
  have hE2 := hE.const_mul (2 : ℝ)
  have hF4 := hF.const_mul (4 : ℝ)
  have hbc := hbc1.sub hbc2
  have hfour := ((hA.add hC2).sub hE2).sub hF4
  have hpoint := ae_rawFluxTermB_eq_four_add_exchange M hvol χ u y
  calc
    (∫ ω, rawFluxTermB χ u y ω ∂(M.cutLaw r)) =
        ∫ ω, (sixTermA χ u y ω + 2 * sixTermC χ u y ω
          - 2 * sixTermE χ u y ω - 4 * dfTermF χ u y ω
          + (bcFirst χ u y ω - bcSecond χ u y ω)) ∂(M.cutLaw r) := integral_congr_ae hpoint
    _ = (∫ ω, sixTermA χ u y ω ∂(M.cutLaw r))
        + 2 * (∫ ω, sixTermC χ u y ω ∂(M.cutLaw r))
        - 2 * (∫ ω, sixTermE χ u y ω ∂(M.cutLaw r))
        - 4 * (∫ ω, dfTermF χ u y ω ∂(M.cutLaw r))
        + ((∫ ω, bcFirst χ u y ω ∂(M.cutLaw r))
          - (∫ ω, bcSecond χ u y ω ∂(M.cutLaw r))) := by
      have h1 := integral_add hA hC2
      have h2 := integral_sub (hA.add hC2) hE2
      have h3 := integral_sub (hA.add hC2 |>.sub hE2) hF4
      have h4 := integral_sub hbc1 hbc2
      simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul] at h1 h2 h3 h4 ⊢
      exact (integral_add hfour hbc).trans (by
        simp only [Pi.add_apply, Pi.sub_apply]
        linear_combination h3 + h2 + h1 + h4)

end Orchestration.SourceModelData

end PercLib.CriticalLRP.I58Canonical

end
