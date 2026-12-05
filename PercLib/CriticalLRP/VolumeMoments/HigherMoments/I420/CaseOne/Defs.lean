/-
Case 1 (`d > 3α`) of Proposition I.4.20 (higher-moment asymptotics),
arXiv:2508.18807v1, on the actual source model data.

This file only introduces the notation used by the Case-1 development: the
real cutoff moment family, the source ball as a finite set, and the excluded
mixed marked moment (the paper's `A_ℓ(r)`).  No theorem is asserted here.
-/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.Source
public import PercLib.CriticalLRP.Analysis.Cutoff.Defect.Defs
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420Case1.Main
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420Case3.MomentLogConvex.Defs
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.SourceCutoffAllMoments
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420Case3.RatioInduction.Handoff

/-!
Notation for Case 1 of Proposition I.4.20: the real cutoff moment family
`M.case1Mom`, the source ball `M.case1BallF`, the excluded mixed marked moment
`M.case1Mixed` and the product factor `M.case1Prod`.
-/

set_option linter.hashCommand false

/-!
# Notation for Case 1 of Proposition I.4.20

The paper's `E_{β_c,r}|K|^m` is `M.case1Mom m r`, the source ball `B_r` is
`M.case1BallF r`, the excluded mixed marked expectation `A_ℓ(r)` of (I.4.20) is
`M.case1Mixed p ℓ r`, and the ratio `|B_r| E|K|^{ℓ+1} E|K|^{p-ℓ}` is
`M.case1Prod p ℓ r`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP

namespace Orchestration

namespace SourceModelData

variable (M : SourceModelData)

/-- The source ball `B_r` as a finite set of vertices. -/
noncomputable def case1BallF (r : ℝ) : Finset M.V := E1Sign.ballF M r

/-- `E_{β_c,r}|K|^m` as a real number. -/
noncomputable def case1Mom (m : ℕ) (r : ℝ) : ℝ :=
  I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) m r

/-- The `ℓ`-th excluded mixed marked expectation `A_ℓ(r)` of (I.4.20). -/
noncomputable def case1Mixed (p ℓ : ℕ) (r : ℝ) : ℝ :=
  I420Case1.mixedExclR (M.cutProb r) (0 : M.V) (ℓ + 1) (p - ℓ) (M.case1BallF r)

/-- The product factor `|B_r| E|K|^{ℓ+1} E|K|^{p-ℓ}`. -/
noncomputable def case1Prod (p ℓ : ℕ) (r : ℝ) : ℝ :=
  ((M.case1BallF r).card : ℝ) * (M.case1Mom (ℓ + 1) r * M.case1Mom (p - ℓ) r)

/-- `case1Mom` is definitionally the production `momOf` family. -/
theorem case1Mom_def (m : ℕ) (r : ℝ) : M.case1Mom m r =
    I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) m r := rfl

/-- `case1Mom` is the real shadow of the actual source cutoff moment. -/
theorem case1Mom_eq_toReal_cutMoment (m : ℕ) (r : ℝ) :
    M.case1Mom m r = (M.cutMoment m r).toReal :=
  I420Case3.momOf_cutProb_eq_toReal_cutMoment M r m

/-- The first cutoff moment as `case1Mom 1` is the paper's `E_{β_c,r}|K|`. -/
theorem case1Mom_one_eq_cutMassAt (r : ℝ) : M.case1Mom 1 r = (M.cutMassAt r 0).toReal := by
  rw [case1Mom_eq_toReal_cutMoment, ← M.cutMassAt_zero_eq_cutMoment]

end SourceModelData

end Orchestration

end PercLib.CriticalLRP
