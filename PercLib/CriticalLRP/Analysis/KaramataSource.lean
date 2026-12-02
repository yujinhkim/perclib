/-
Independent source-interface audit for Hutchcroft, Lemma I.2.10.
This overlay adds theorems only; it does not modify production.

SOURCE_COMPARISON. The source uses measurable `f : (0, ∞) → ℝ` that is
eventually nonvanishing and has the usual positive-scale ratio limits. The old
primitive interface additionally required eventual positivity and local
integrability everywhere on `(0, ∞)`; the old tail interface required the
latter as well. Here `exists_common_sign_tail` derives eventual constant sign
from RV alone, and `exists_intervalIntegrable_tail` derives local
integrability above a finite threshold from measurability and RV alone.

`exists_primitive_karamata_limit` and
`exists_integrable_tail_and_karamata_limit` have only the source hypotheses
and the appropriate index inequality. Their integrals start above a derived
finite threshold. `primitive_from_one` has the literal lower limit `1`, but
retains the genuinely independent premise of interval integrability on
`[1, ∞)`. No assertion is made about arbitrary early singularities or about
integrals from every positive lower endpoint. The tail constant is the
corrected `-1 / (α + 1)`, not the paper's incompatible printed coefficient.
-/
module

public import PercLib.CriticalLRP.Analysis.KaramataTail

/-!
# Source-domain Karamata interface audit

Regular variation alone supplies eventual constant sign and tail interval
integrability; local integrability near fixed lower endpoints remains explicit.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace PercLib.CriticalLRP.Analysis.KaramataSourceAudit

set_option autoImplicit false
set_option linter.hashCommand false

/-- Measurable regular variation supplies interval integrability on a positive tail.
Neither an index assumption nor eventual positivity is needed. -/
theorem exists_intervalIntegrable_tail {f : ℝ → ℝ} {α : ℝ}
    (hmeas : Measurable f) (hrv : RegularlyVaryingAtTop f α) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x y : ℝ, X ≤ x → x ≤ y →
      IntervalIntegrable f volume x y := by
  obtain ⟨X, hX1, hpot⟩ :=
    hasPotterBounds_of_regularlyVarying hmeas hrv (1 / 2) (by norm_num)
  refine ⟨X, hX1, ?_⟩
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  intro x y hx hxy
  let C : ℝ := (1 + 1 / 2) * max ((y / X) ^ (α + 1 / 2)) 1 * |f X|
  refine intervalIntegrable_of_bound (C := C) hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIcc] with s hs
  rw [uIcc_of_le hxy] at hs
  have hsX : X ≤ s := le_trans hx hs.1
  have hs0 : 0 < s := lt_of_lt_of_le hX0 hsX
  have hbase : 1 ≤ s / X := by
    rw [le_div_iff₀ hX0]
    simpa using hsX
  have hmono : (s / X) ^ (α + 1 / 2) ≤ max ((y / X) ^ (α + 1 / 2)) 1 := by
    rcases le_total 0 (α + 1 / 2) with he | he
    · apply le_max_of_le_left
      exact Real.rpow_le_rpow (by positivity)
        ((div_le_div_iff_of_pos_right hX0).2 hs.2) he
    · exact le_max_of_le_right (Real.rpow_le_one_of_one_le_of_nonpos hbase he)
  rw [Real.norm_eq_abs]
  calc
    |f s| ≤ (1 + 1 / 2) * (s / X) ^ (α + 1 / 2) * |f X| :=
      (hpot s X le_rfl hsX).2
    _ ≤ C := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmono (by norm_num)) (abs_nonneg _)

/-- Corrected negative-index Karamata theorem on the exact source RV carrier.
Only measurable regular variation is assumed. Above a finite threshold the tails
are genuinely integrable, and their ratio has limit `-1 / (α + 1)`. -/
theorem exists_integrable_tail_and_karamata_limit {f : ℝ → ℝ} {α : ℝ}
    (hα : α < -1) (hmeas : Measurable f) (hrv : RegularlyVaryingAtTop f α) :
    ∃ X : ℝ, 1 ≤ X ∧ (∀ R : ℝ, X ≤ R → IntegrableOn f (Ioi R)) ∧
      Tendsto (fun R => (∫ s in Ioi R, f s) / (R * f R)) atTop
        (𝓝 (-1 / (α + 1))) := by
  obtain ⟨X, hX1, hlocal⟩ := exists_intervalIntegrable_tail hmeas hrv
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  let T : ℝ → ℝ := (Ioi X).indicator f
  have hTm : Measurable T := hmeas.indicator measurableSet_Ioi
  have hTloc : LocallyIntegrableOn T (Ioi 0) :=
    locallyIntegrableOn_indicator_Ioi_of_intervalIntegrable
      (fun x y hx hxy => hlocal x y hx hxy)
  have hTrv : RegularlyVaryingAtTop T α := regularlyVarying_indicator_Ioi hrv
  have hmain : Tendsto (fun R => (∫ s in Ioi R, T s) / (R * T R)) atTop
      (𝓝 (-1 / (α + 1))) := lemma_I_2_10_tail hα hTm hTloc hTrv
  refine ⟨X, hX1, ?_, ?_⟩
  · intro R hXR
    have hR0 : 0 < R := lt_of_lt_of_le hX0 hXR
    have hi := integrableOn_Ioi_of_regularlyVarying hα hTm hTloc hTrv R hR0
    apply hi.congr_fun ?_ measurableSet_Ioi
    intro s hs
    have hXs : X < s := lt_of_le_of_lt hXR hs
    simp [T, Set.indicator_of_mem (Set.mem_Ioi.2 hXs)]
  · apply hmain.congr'
    filter_upwards [eventually_gt_atTop X] with R hXR
    have hTR : T R = f R := by
      simp [T, Set.indicator_of_mem (Set.mem_Ioi.2 hXR)]
    have hInt : (∫ s in Ioi R, T s) = ∫ s in Ioi R, f s := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hXs : X < s := lt_trans hXR hs
      simp [T, Set.indicator_of_mem (Set.mem_Ioi.2 hXs)]
    rw [hInt, hTR]

/-- The ratio at every fixed positive scale is eventually strictly positive. -/
theorem eventually_ratio_pos {f : ℝ → ℝ} {α : ℝ}
    (hrv : RegularlyVaryingAtTop f α) (l : ℝ) (hl : 0 < l) :
    ∀ᶠ x in atTop, 0 < f (l * x) / f x :=
  (hrv.2 l hl).eventually
    (eventually_gt_nhds (Real.rpow_pos_of_pos hl α))

/-- Measurable regular variation forces a common sign on a tail. -/
theorem exists_common_sign_tail {f : ℝ → ℝ} {α : ℝ}
    (hrv : RegularlyVaryingAtTop f α) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x y : ℝ, X ≤ x → X ≤ y → 0 < f y / f x := by
  obtain ⟨Y, hY⟩ := eventually_atTop.1
    (hrv.1.and (eventually_ratio_pos hrv 2 (by norm_num)))
  let X : ℝ := max 1 Y
  have hX1 : 1 ≤ X := le_max_left _ _
  have hX : ∀ z : ℝ, X ≤ z → f z ≠ 0 ∧ 0 < f (2 * z) / f z :=
    fun z hz => hY z (le_trans (le_max_right _ _) hz)
  refine ⟨X, hX1, ?_⟩
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hdyadic : ∀ z : ℝ, X ≤ z → ∀ n : ℕ, 0 < f ((2 : ℝ) ^ n * z) / f z := by
    intro z hz n
    induction n with
    | zero => simp [(hX z hz).1]
    | succ n ih =>
        have hzpow : X ≤ (2 : ℝ) ^ n * z := by
          have hz0 : 0 < z := lt_of_lt_of_le hX0 hz
          have hone : (1 : ℝ) ≤ (2 : ℝ) ^ n :=
            one_le_pow₀ (by norm_num)
          have hmul := mul_le_mul_of_nonneg_right hone hz0.le
          have hzle : z ≤ (2 : ℝ) ^ n * z := by simpa only [one_mul] using hmul
          exact le_trans hz hzle
        have hstep : 0 < f (2 * ((2 : ℝ) ^ n * z)) / f ((2 : ℝ) ^ n * z) :=
          (hX _ hzpow).2
        have heq : f ((2 : ℝ) ^ (n + 1) * z) / f z =
            (f ((2 : ℝ) ^ n * z) / f z) *
              (f (2 * ((2 : ℝ) ^ n * z)) / f ((2 : ℝ) ^ n * z)) := by
          rw [pow_succ]
          field_simp [(hX z hz).1, (hX _ hzpow).1]
        rw [heq]
        exact mul_pos ih hstep
  have hordered : ∀ x y : ℝ, X ≤ x → X ≤ y → x ≤ y → 0 < f y / f x := by
    intro x y hx hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hxy
    · simp [(hX x hx).1]
    · have hx0 : 0 < x := lt_of_lt_of_le hX0 hx
      let l : ℝ := y / x
      have hl : 0 < l := div_pos (lt_of_lt_of_le hX0 hy) hx0
      obtain ⟨Y, hY⟩ := eventually_atTop.1 (eventually_ratio_pos hrv l hl)
      have hpows : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * x) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hx0
      obtain ⟨n, hn⟩ := (hpows.eventually (eventually_ge_atTop Y)).exists
      have hxpow : X ≤ (2 : ℝ) ^ n * x := by
        have hone : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        have hmul := mul_le_mul_of_nonneg_right hone hx0.le
        have hxle : x ≤ (2 : ℝ) ^ n * x := by simpa only [one_mul] using hmul
        exact le_trans hx hxle
      have hypow : X ≤ (2 : ℝ) ^ n * y := by
        have hy0 : 0 < y := lt_of_lt_of_le hX0 hy
        have hone : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        have hmul := mul_le_mul_of_nonneg_right hone hy0.le
        have hyle : y ≤ (2 : ℝ) ^ n * y := by simpa only [one_mul] using hmul
        exact le_trans hy hyle
      have hlink := hY ((2 : ℝ) ^ n * x) hn
      have harg : l * ((2 : ℝ) ^ n * x) = (2 : ℝ) ^ n * y := by
        dsimp [l]
        field_simp [hx0.ne']
      rw [harg] at hlink
      have hleft := mul_pos (hdyadic x hx n) hlink
      have hright := hdyadic y hy n
      have hneX : f ((2 : ℝ) ^ n * x) ≠ 0 := (hX _ hxpow).1
      have hneY : f ((2 : ℝ) ^ n * y) ≠ 0 := (hX _ hypow).1
      have hnex : f x ≠ 0 := (hX x hx).1
      have hney : f y ≠ 0 := (hX y hy).1
      have hprod : 0 < f ((2 : ℝ) ^ n * y) / f x := by
        have heq : (f ((2 : ℝ) ^ n * x) / f x) *
            (f ((2 : ℝ) ^ n * y) / f ((2 : ℝ) ^ n * x)) =
            f ((2 : ℝ) ^ n * y) / f x := by
          field_simp [hnex, hneX]
        rwa [heq] at hleft
      have hquot : 0 < (f ((2 : ℝ) ^ n * y) / f x) /
          (f ((2 : ℝ) ^ n * y) / f y) := div_pos hprod hright
      have heq : (f ((2 : ℝ) ^ n * y) / f x) /
          (f ((2 : ℝ) ^ n * y) / f y) = f y / f x := by
        field_simp [hnex, hney, hneY]
      rwa [heq] at hquot
  intro x y hx hy
  rcases le_total x y with hxy | hyx
  · exact hordered x y hx hy hxy
  · have h := hordered y x hy hx hyx
    have hnex : f x ≠ 0 := (hX x hx).1
    have hney : f y ≠ 0 := (hX y hy).1
    have heq : f y / f x = (f x / f y)⁻¹ := by
      field_simp [hnex, hney]
    rw [heq]
    exact inv_pos.2 h

/-- A source-RV function is eventually positive or eventually negative. -/
theorem eventually_pos_or_neg {f : ℝ → ℝ} {α : ℝ}
    (hrv : RegularlyVaryingAtTop f α) :
    (∀ᶠ x in atTop, 0 < f x) ∨ (∀ᶠ x in atTop, f x < 0) := by
  obtain ⟨X, hX1, hsign⟩ := exists_common_sign_tail hrv
  have hXne : f X ≠ 0 := by
    have h := hsign X X le_rfl le_rfl
    intro hzero
    simp [hzero] at h
  by_cases hpos : 0 < f X
  · left
    filter_upwards [eventually_ge_atTop X] with y hy
    have hp := hsign X y le_rfl hy
    have hprod := mul_pos hp hpos
    have heq : (f y / f X) * f X = f y := by field_simp [hXne]
    rwa [heq] at hprod
  · right
    have hneg : f X < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hXne
    filter_upwards [eventually_ge_atTop X] with y hy
    have hp := hsign X y le_rfl hy
    have hprod := mul_neg_of_pos_of_neg hp hneg
    have heq : (f y / f X) * f X = f y := by field_simp [hXne]
    rwa [heq] at hprod


/-- Positive-index primitive asymptotics from a derived tail threshold. This
avoids global local integrability; positivity is stated explicitly rather than
silently added to the source's RV predicate. -/
theorem exists_primitive_karamata_limit_of_eventually_pos {f : ℝ → ℝ} {α : ℝ}
    (hα : -1 < α) (hmeas : Measurable f) (hpos : ∀ᶠ x in atTop, 0 < f x)
    (hrv : RegularlyVaryingAtTop f α) :
    ∃ X : ℝ, 1 ≤ X ∧
      Tendsto (fun R => (∫ s in X..R, f s) / (R * f R)) atTop
        (𝓝 (1 / (α + 1))) := by
  obtain ⟨X, hX1, hlocal⟩ := exists_intervalIntegrable_tail hmeas hrv
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  let T : ℝ → ℝ := (Ioi X).indicator f
  have hTm : Measurable T := hmeas.indicator measurableSet_Ioi
  have hTloc : LocallyIntegrableOn T (Ioi 0) :=
    locallyIntegrableOn_indicator_Ioi_of_intervalIntegrable
      (fun x y hx hxy => hlocal x y hx hxy)
  have hTrv : RegularlyVaryingAtTop T α := regularlyVarying_indicator_Ioi hrv
  have hTpos : ∀ᶠ x in atTop, 0 < T x := by
    filter_upwards [hpos, eventually_gt_atTop X] with x hx hxX
    simp [T, Set.indicator_of_mem (Set.mem_Ioi.2 hxX), hx]
  have hmain := lemma_I_2_10_of_regularlyVarying hα hTm hTloc hTpos hTrv
  refine ⟨X, hX1, ?_⟩
  have hTint : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable T volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab (by simp)]
    exact (locallyIntegrableOn_iff isLocallyClosed_Ioi).1 hTloc (Icc a b)
      (fun z hz => lt_of_lt_of_le ha hz.1) isCompact_Icc
  apply hmain.congr'
  filter_upwards [eventually_gt_atTop X] with R hXR
  have hzero : (∫ s in 1..X, T s) = 0 := by
    have hz : EqOn T (fun _ => 0) (uIcc 1 X) := by
      intro x hx
      rw [uIcc_of_le hX1] at hx
      have hnot : x ∉ Ioi X := fun hmem => not_lt_of_ge hx.2 hmem
      simp [T, Set.indicator_of_notMem hnot]
    calc
      (∫ s in 1..X, T s) = ∫ _s in 1..X, (0 : ℝ) :=
        intervalIntegral.integral_congr hz
      _ = 0 := intervalIntegral.integral_zero
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hTint 1 X one_pos hX1) (hTint X R hX0 hXR.le)
  have hcongr : (∫ s in X..R, T s) = ∫ s in X..R, f s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x hx
    rw [uIoc_of_le hXR.le] at hx
    simp [T, Set.indicator_of_mem (Set.mem_Ioi.2 hx.1)]
  have hnum : (∫ s in 1..R, T s) = ∫ s in X..R, f s := by
    rw [← hadd, hzero, zero_add, hcongr]
  have hden : T R = f R := by
    simp [T, Set.indicator_of_mem (Set.mem_Ioi.2 hXR)]
  rw [hnum, hden]

/-- Negating an RV function preserves its index. -/
theorem regularlyVarying_neg {f : ℝ → ℝ} {α : ℝ}
    (hrv : RegularlyVaryingAtTop f α) :
    RegularlyVaryingAtTop (fun x => -f x) α := by
  constructor
  · filter_upwards [hrv.1] with x hx
    exact neg_ne_zero.mpr hx
  · intro l hl
    simpa only [neg_div_neg_eq] using hrv.2 l hl

/-- Primitive Karamata asymptotics on a derived tail, with the exact source
premises `Measurable f` and `RegularlyVaryingAtTop f α`. -/
theorem exists_primitive_karamata_limit {f : ℝ → ℝ} {α : ℝ}
    (hα : -1 < α) (hmeas : Measurable f) (hrv : RegularlyVaryingAtTop f α) :
    ∃ X : ℝ, 1 ≤ X ∧
      Tendsto (fun R => (∫ s in X..R, f s) / (R * f R)) atTop
        (𝓝 (1 / (α + 1))) := by
  rcases eventually_pos_or_neg hrv with hpos | hneg
  · exact exists_primitive_karamata_limit_of_eventually_pos hα hmeas hpos hrv
  · have hposneg : ∀ᶠ x in atTop, 0 < -f x := by
      filter_upwards [hneg] with x hx
      exact neg_pos.mpr hx
    obtain ⟨X, hX1, hlim⟩ := exists_primitive_karamata_limit_of_eventually_pos
      (f := fun x => -f x) hα hmeas.neg hposneg (regularlyVarying_neg hrv)
    refine ⟨X, hX1, ?_⟩
    apply hlim.congr'
    filter_upwards with R
    simp only [intervalIntegral.integral_neg, mul_neg, neg_div_neg_eq]

/-- The fixed lower limit `1` needs integrability only on `[1, ∞)`, not on the
whole positive axis. Eventual positivity remains explicit in this helper. -/
theorem primitive_from_one_of_eventually_pos {f : ℝ → ℝ} {α : ℝ}
    (hα : -1 < α) (hmeas : Measurable f) (hpos : ∀ᶠ x in atTop, 0 < f x)
    (hrv : RegularlyVaryingAtTop f α)
    (hloc : ∀ x y : ℝ, 1 ≤ x → x ≤ y → IntervalIntegrable f volume x y) :
    Tendsto (fun R => (∫ s in 1..R, f s) / (R * f R)) atTop
      (𝓝 (1 / (α + 1))) := by
  let T : ℝ → ℝ := (Ioi 1).indicator f
  have hTm : Measurable T := hmeas.indicator measurableSet_Ioi
  have hTloc : LocallyIntegrableOn T (Ioi 0) :=
    locallyIntegrableOn_indicator_Ioi_of_intervalIntegrable hloc
  have hTrv : RegularlyVaryingAtTop T α := regularlyVarying_indicator_Ioi hrv
  have hTpos : ∀ᶠ x in atTop, 0 < T x := by
    filter_upwards [hpos, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    simp [T, Set.indicator_of_mem (Set.mem_Ioi.2 hx1), hx]
  have hmain := lemma_I_2_10_of_regularlyVarying hα hTm hTloc hTpos hTrv
  apply hmain.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  have hTR : T R = f R := by
    simp [T, Set.indicator_of_mem (Set.mem_Ioi.2 hR)]
  have hInt : (∫ s in 1..R, T s) = ∫ s in 1..R, f s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x hx
    rw [uIoc_of_le hR.le] at hx
    simp [T, Set.indicator_of_mem (Set.mem_Ioi.2 hx.1)]
  rw [hInt, hTR]

/-- Fixed-lower-limit corrected primitive theorem. Local integrability on
`[1, ∞)` is a real additional premise omitted by the source's RV definition. -/
theorem primitive_from_one {f : ℝ → ℝ} {α : ℝ}
    (hα : -1 < α) (hmeas : Measurable f) (hrv : RegularlyVaryingAtTop f α)
    (hloc : ∀ x y : ℝ, 1 ≤ x → x ≤ y → IntervalIntegrable f volume x y) :
    Tendsto (fun R => (∫ s in 1..R, f s) / (R * f R)) atTop
      (𝓝 (1 / (α + 1))) := by
  rcases eventually_pos_or_neg hrv with hpos | hneg
  · exact primitive_from_one_of_eventually_pos hα hmeas hpos hrv hloc
  · have hposneg : ∀ᶠ x in atTop, 0 < -f x := by
      filter_upwards [hneg] with x hx
      exact neg_pos.mpr hx
    have hlocneg : ∀ x y : ℝ, 1 ≤ x → x ≤ y →
        IntervalIntegrable (fun s => -f s) volume x y := by
      intro x y hx hxy
      exact (hloc x y hx hxy).neg
    have hlim := primitive_from_one_of_eventually_pos
      (f := fun x => -f x) hα hmeas.neg hposneg (regularlyVarying_neg hrv) hlocneg
    apply hlim.congr'
    filter_upwards with R
    simp only [intervalIntegral.integral_neg, mul_neg, neg_div_neg_eq]

#print axioms exists_intervalIntegrable_tail
#print axioms eventually_ratio_pos
#print axioms exists_common_sign_tail
#print axioms eventually_pos_or_neg
#print axioms exists_integrable_tail_and_karamata_limit
#print axioms exists_primitive_karamata_limit_of_eventually_pos
#print axioms regularlyVarying_neg
#print axioms exists_primitive_karamata_limit
#print axioms primitive_from_one_of_eventually_pos
#print axioms primitive_from_one

end PercLib.CriticalLRP.Analysis.KaramataSourceAudit
