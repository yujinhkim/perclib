/-
Source-faithful completion of Lemma I.4.7 at an arbitrary `SourceModelData`.

The only probabilistic external inputs are positivity of `betaCrit` and the named
`SubcriticalFiniteMean` sharpness assertion for the uncut law. Definition I.1.5
transfers finiteness to every positive-radius cutoff law.
-/
module

public import PercLib.CriticalLRP.Analysis.Cutoff.ConnMassRegularity.Main
public import PercLib.CriticalLRP.Analysis.Cutoff.Defect.Triangle
public import PercLib.CriticalLRP.Correlation.I417.General.QZeroRepairAudit.Diagonal.Defs
public import PercLib.CriticalLRP.MomentMonotonicity.ReducedCoefficients.Main

/-!
# Lemma I.4.7 at the critical cutoff model

Strict subcritical domination supplies the finite cutoff moments used by the
source covariance bound; the printed sharpness inputs remain explicit.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace PercLib.CriticalLRP.Orchestration

open PercLib.CriticalLRP

namespace SourceModelData

variable (M : SourceModelData)

/-- Sharpness of the uncut law makes every positive-radius critical cutoff mean finite.

For the strict coefficient supplied by Definition I.1.5, `betaCrit * c_r < betaCrit`.
The uncut mean at that reduced intensity is finite by `SubcriticalFiniteMean`, and
cutoff domination bounds the cutoff mean by it. -/
theorem cutMoment_one_ne_top_of_sharpness (hβc : 0 < M.betaCrit)
    (hsub : M.SubcriticalFiniteMean) {r : ℝ} (hr : 0 < r) : M.cutMoment 1 r ≠ ⊤ := by
  obtain ⟨t0, ht0, hlat⟩ := M.exists_lattice_spacing
  have hlt : M.betaCrit * M.cutCoeffNN t0 r < M.betaCrit := by
    calc
      M.betaCrit * M.cutCoeffNN t0 r < M.betaCrit * 1 :=
        mul_lt_mul_of_pos_left (M.cutCoeffNN_lt_one ht0 hr) hβc
      _ = M.betaCrit := mul_one M.betaCrit
  rw [← M.cutMassAt_zero_eq_cutMoment, ← M.cutMassAtBeta_betaCrit]
  exact ne_top_of_le_ne_top (hsub _ hlt)
    (M.cutMassAtBeta_le_uncutMean_coeff ht0 hlat hr M.betaCrit)

/-- The second critical cutoff moment is finite under the same sharpness input. -/
theorem cutMoment_two_ne_top_of_sharpness (hβc : 0 < M.betaCrit)
    (hsub : M.SubcriticalFiniteMean) {r : ℝ} (hr : 0 < r) : M.cutMoment 2 r ≠ ⊤ :=
  PercLib.CriticalLRP.E1Sign.cutMoment_two_ne_top_of_one M r
    (M.cutMoment_one_ne_top_of_sharpness hβc hsub hr)

end SourceModelData
end PercLib.CriticalLRP.Orchestration

namespace PercLib.CriticalLRP.E1Sign

open PercLib.CriticalLRP Orchestration

variable (M : SourceModelData)

/-- The covariance sandwich in the proof of Lemma I.4.7, at the actual critical
cutoff law and without any infinite subtraction or moment-finiteness premise. -/
theorem lemma_I_4_7_covariance (r : ℝ) :
    ((M.ball r).ncard : ℝ≥0∞) * (M.cutMassAt r 0) ^ 2 ≤ pairMass M r ∧
      pairMass M r ≤
        ((M.ball r).ncard : ℝ≥0∞) * (M.cutMassAt r 0) ^ 2 + connMass M r :=
  ⟨pairMass_ge M r, pairMass_le M r⟩

/-- **Lemma I.4.7 at the source model.** Sharpness is used only for the uncut law;
its conclusion here concerns the distinct positive-radius critical cutoff law. -/
theorem lemma_I_4_7_of_sharpness (hβc : 0 < M.betaCrit)
    (hsub : M.SubcriticalFiniteMean) {r : ℝ} (hr : 0 < r) :
    0 ≤ VolumeMoments.cE1 (M.cutMassAt r 0).toReal (pairMass M r).toReal
          (connMass M r).toReal ((M.ball r).ncard : ℝ) ∧
      VolumeMoments.cE1 (M.cutMassAt r 0).toReal (pairMass M r).toReal
          (connMass M r).toReal ((M.ball r).ncard : ℝ) ≤
        (connMass M r).toReal
          / (((M.ball r).ncard : ℝ) * (M.cutMassAt r 0).toReal ^ 2) :=
  cE1_mem_Icc_of_cutMoment_one M r hr.le
    (M.cutMoment_one_ne_top_of_sharpness hβc hsub hr)

/-- The cubic-moment consequence of Lemma I.4.7, again at the actual cutoff law. -/
theorem cE1_le_three_mul_cube_div_of_sharpness (hβc : 0 < M.betaCrit)
    (hsub : M.SubcriticalFiniteMean) {r : ℝ} (hr : 0 < r) :
    0 ≤ VolumeMoments.cE1 (M.cutMassAt r 0).toReal (pairMass M r).toReal
          (connMass M r).toReal ((M.ball r).ncard : ℝ) ∧
      VolumeMoments.cE1 (M.cutMassAt r 0).toReal (pairMass M r).toReal
          (connMass M r).toReal ((M.ball r).ncard : ℝ) ≤
        3 * (M.cutMassAt r 0).toReal ^ 3 / ((M.ball r).ncard : ℝ) := by
  have h1 : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_sharpness hβc hsub hr
  have hA : M.cutMassAt r 0 ≠ ⊤ := by rwa [M.cutMassAt_zero_eq_cutMoment]
  have hthird : M.cutMoment 3 r ≤ 3 * M.cutMoment 1 r ^ 5 :=
    M.cutMoment_three_le_three_mul_pow_five r
  have h3rhs : (3 : ℝ≥0∞) * M.cutMoment 1 r ^ 5 ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top h1)
  have h3 : M.cutMoment 3 r ≠ ⊤ := ne_top_of_le_ne_top h3rhs hthird
  have hconn : connMass M r ≤ M.cutMoment 3 r := M.connMass_le_cutMoment_three r
  have hnumerator : (connMass M r).toReal ≤ 3 * (M.cutMassAt r 0).toReal ^ 5 := by
    calc
      (connMass M r).toReal ≤ (M.cutMoment 3 r).toReal :=
        ENNReal.toReal_mono h3 hconn
      _ ≤ (3 * M.cutMoment 1 r ^ 5).toReal := ENNReal.toReal_mono h3rhs hthird
      _ = 3 * (M.cutMoment 1 r).toReal ^ 5 := by
        simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
      _ = 3 * (M.cutMassAt r 0).toReal ^ 5 := by rw [M.cutMoment_one_eq_cutMassAt]
  have hA1 : (1 : ℝ) ≤ (M.cutMassAt r 0).toReal := by
    have h := ENNReal.toReal_mono hA (one_le_cutMassAt M r)
    simpa using h
  have hApos : 0 < (M.cutMassAt r 0).toReal := lt_of_lt_of_le zero_lt_one hA1
  have hb : 0 < ((M.ball r).ncard : ℝ) := by exact_mod_cast M.ball_ncard_pos r hr.le
  have hden : 0 < ((M.ball r).ncard : ℝ) * (M.cutMassAt r 0).toReal ^ 2 :=
    mul_pos hb (sq_pos_of_pos hApos)
  have hbase := lemma_I_4_7_of_sharpness M hβc hsub hr
  refine ⟨hbase.1, hbase.2.trans ?_⟩
  calc
    (connMass M r).toReal
        / (((M.ball r).ncard : ℝ) * (M.cutMassAt r 0).toReal ^ 2)
      ≤ (3 * (M.cutMassAt r 0).toReal ^ 5)
          / (((M.ball r).ncard : ℝ) * (M.cutMassAt r 0).toReal ^ 2) :=
        div_le_div_of_nonneg_right hnumerator hden.le
    _ = 3 * (M.cutMassAt r 0).toReal ^ 3 / ((M.ball r).ncard : ℝ) := by
      field_simp [hApos.ne', hb.ne']

end PercLib.CriticalLRP.E1Sign

#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.cutMoment_one_ne_top_of_sharpness
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.cutMoment_two_ne_top_of_sharpness
#print axioms PercLib.CriticalLRP.E1Sign.lemma_I_4_7_covariance
#print axioms PercLib.CriticalLRP.E1Sign.lemma_I_4_7_of_sharpness
#print axioms PercLib.CriticalLRP.E1Sign.cE1_le_three_mul_cube_div_of_sharpness
