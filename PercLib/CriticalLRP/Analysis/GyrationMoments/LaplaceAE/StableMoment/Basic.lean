
module
public import PercLib.CriticalLRP.Analysis.GyrationMoments.LaplaceAE.DrivenODEAE
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I518.Defs

/-!
# The stable (`α < 2`) even-moment induction, with almost-everywhere derivatives

Source: T. Hutchcroft, *Critical long-range percolation I: High effective dimension*,
arXiv:2508.18807v1, Proposition I.5.14 and its proof on pp. 74--77.

This module supplies the missing scalar `α < 2` companion to `DrivenODEAE`.  The
coefficients are defined by the paper's actual trinomial recurrence, not assumed to
satisfy it.  Compact absolute continuity and an a.e. exact ODE drive the induction;
no differentiability at attained cutoff radii is asserted.

The remaining model inputs are deliberately explicit: the a.e. spatial ODE, compact
absolute continuity, local bounds for its driver, regular variation and positivity
of the first cluster moment, the first-moment normalization, and positivity of the
source-ball moments.  The last of these is proved for a nonzero direction at an
arbitrary normalized `SourceModelData`.  No finite-window or exact-power-law model
is substituted.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators

namespace PercLib.CriticalLRP.EvenMoment

open PercLib.CriticalLRP.Analysis PercLib.CriticalLRP.I518
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.M2

noncomputable section

/-- The scalar trinomial sum in recurrence (I.5.24)'s coefficient formula.  The
indices `(p,0,0)` and `(0,p,0)` are omitted exactly as in Lemma I.5.18. -/
noncomputable def stableTriSum (A B : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
    if a = p ∨ b = p then 0 else
      triCoeff p a b (p - a - b) * A a * A b * B (p - a - b)

/-- The `α < 2` moment coefficients, defined by well-founded recursion.  The
guards on the recursive calls disappear on the actual finite index ranges; see
`stableCoeff_succ`. -/
noncomputable def stableCoeff (α : ℝ) (B : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | p + 1 =>
      α / (2 * ((p + 1 : ℕ) : ℝ) - α) *
        ∑ a ∈ Finset.range (p + 2), ∑ b ∈ Finset.range (p + 2 - a),
          if a = p + 1 ∨ b = p + 1 then 0 else
            triCoeff (p + 1) a b (p + 1 - a - b) *
              (if _ha : a < p + 1 then stableCoeff α B a else 0) *
              (if _hb : b < p + 1 then stableCoeff α B b else 0) * B (p + 1 - a - b)
  termination_by p => p
  decreasing_by
    all_goals simp_wf
    all_goals omega

@[simp] theorem stableCoeff_zero (α : ℝ) (B : ℕ → ℝ) : stableCoeff α B 0 = 1 := by
  rw [stableCoeff]

/-- The defining equation is precisely the source recurrence, with no auxiliary
value or recurrence hypothesis on the coefficient sequence. -/
theorem stableCoeff_succ (α : ℝ) (B : ℕ → ℝ) (p : ℕ) :
    stableCoeff α B (p + 1) =
      α / (2 * ((p + 1 : ℕ) : ℝ) - α) * stableTriSum (stableCoeff α B) B (p + 1) := by
  rw [stableCoeff]
  unfold stableTriSum
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hab : a = p + 1 ∨ b = p + 1
  · simp [hab]
  · have ha' : a < p + 1 := by
      have := Finset.mem_range.mp ha
      omega
    have hb' : b < p + 1 := by
      have := Finset.mem_range.mp hb
      omega
    simp [hab, ha', hb']

theorem stableCoeff_recurrence (α : ℝ) (B : ℕ → ℝ) {p : ℕ} (hp : 1 ≤ p) :
    stableCoeff α B p = α / (2 * (p : ℝ) - α) * stableTriSum (stableCoeff α B) B p := by
  cases p with
  | zero => omega
  | succ p => simpa using stableCoeff_succ α B p

/-- The unnormalized moment trinomial sum at radius `r`. -/
noncomputable def momentTriSum (F : ℕ → ℝ → ℝ) (B : ℕ → ℝ) (p : ℕ) (r : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
    if a = p ∨ b = p then 0 else
      triCoeff p a b (p - a - b) * F a r * F b r *
        r ^ (2 * (p - a - b)) * B (p - a - b)

/-- The driver after moving the source factor `r⁻¹` to the right-hand side of
`f' = (2α f + h) / r`. -/
noncomputable def stableDriver (β α : ℝ) (F : ℕ → ℝ → ℝ) (B : ℕ → ℝ)
    (p : ℕ) (r : ℝ) : ℝ := β * r ^ (-α) * momentTriSum F B p r

/-- `A_p r^(2p) G(r)`, the source's normalized `α < 2` moment scale. -/
noncomputable def stableScale (A : ℕ → ℝ) (G : ℝ → ℝ) (p : ℕ) (r : ℝ) : ℝ :=
  A p * r ^ (2 * p) * G r

theorem stableTriSum_nonneg {A B : ℕ → ℝ} (hA : ∀ a, 0 ≤ A a)
    (hB : ∀ c, 0 ≤ B c) (p : ℕ) : 0 ≤ stableTriSum A B p := by
  unfold stableTriSum
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  by_cases hab : a = p ∨ b = p
  · rw [ite_eq_left hab]
  · rw [ite_eq_right hab]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (triCoeff_nonneg p a b (p - a - b)) (hA a)) (hA b))
      (hB (p - a - b))

/-- Positivity of the scalar sum uses only lower coefficients.  The surviving
`(0,0,p)` term is strictly positive, and every other term is nonnegative. -/
theorem stableTriSum_pos_of_lt {A B : ℕ → ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hA : ∀ a, a < p → 0 < A a) (hB : ∀ c, 0 < B c) :
    0 < stableTriSum A B p := by
  have hterm_nonneg : ∀ (a b : ℕ), a ∈ Finset.range (p + 1) →
      b ∈ Finset.range (p + 1 - a) →
      0 ≤ (if a = p ∨ b = p then (0 : ℝ) else
        triCoeff p a b (p - a - b) * A a * A b * B (p - a - b)) := by
    intro a b ha hb
    by_cases hab : a = p ∨ b = p
    · simp [hab]
    · have ha' : a < p := by
        have h := Finset.mem_range.mp ha
        omega
      have hb' : b < p := by
        have h := Finset.mem_range.mp hb
        omega
      rw [ite_eq_right hab]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (triCoeff_nonneg p a b (p - a - b)) (hA a ha').le)
          (hA b hb').le) (hB (p - a - b)).le
  unfold stableTriSum
  refine Finset.sum_pos' (fun a ha => Finset.sum_nonneg fun b hb => hterm_nonneg a b ha hb)
    ⟨0, by simp only [Finset.mem_range]; omega, ?_⟩
  refine Finset.sum_pos' (fun b hb => hterm_nonneg 0 b (by simp only [Finset.mem_range]; omega) hb)
    ⟨0, by simp only [Finset.mem_range]; omega, ?_⟩
  rw [ite_eq_right (by omega : ¬ ((0 : ℕ) = p ∨ (0 : ℕ) = p))]
  simp only [Nat.sub_zero]
  have htri : triCoeff p 0 0 p = 1 := by
    unfold triCoeff
    simp only [Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    have hfac : ((Nat.factorial (2 * p) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (2 * p)
    rw [one_mul]
    exact div_self hfac
  rw [htri]
  have h0 := hA 0 (by omega)
  simpa using mul_pos (mul_pos (mul_pos one_pos h0) h0) (hB p)

/-- The recurrence produces strictly positive coefficients in the whole stable
regime. -/
theorem stableCoeff_pos {α : ℝ} (hα : 0 < α) (hα2 : α < 2) {B : ℕ → ℝ}
    (hB : ∀ c, 0 < B c) : ∀ p, 0 < stableCoeff α B p := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
      cases p with
      | zero => simp
      | succ p =>
          rw [stableCoeff_succ]
          have hp : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p
          have hden : 0 < 2 * ((p + 1 : ℕ) : ℝ) - α := by nlinarith
          exact mul_pos (div_pos hα hden)
            (stableTriSum_pos_of_lt (Nat.succ_pos p) (fun a ha => ih a ha) hB)

/-- A natural power is regularly varying of the corresponding real index. -/
theorem regularlyVaryingAtTop_natPow (n : ℕ) :
    RegularlyVaryingAtTop (fun r : ℝ => r ^ n) (n : ℝ) := by
  apply (regularlyVaryingAtTop_rpow (n : ℝ)).congr_ae
  exact Eventually.of_forall fun r => Real.rpow_natCast r n

/-- The complete moment scale is regularly varying of index `2p + α`. -/
theorem stableScale_regularlyVarying {A : ℕ → ℝ} {G : ℝ → ℝ} {α : ℝ}
    {p : ℕ} (hA : A p ≠ 0) (hG : RegularlyVaryingAtTop G α) :
    RegularlyVaryingAtTop (stableScale A G p) (2 * (p : ℝ) + α) := by
  have hpow : RegularlyVaryingAtTop (fun r : ℝ => r ^ (2 * p)) (2 * (p : ℝ)) := by
    have h := regularlyVaryingAtTop_natPow (2 * p)
    norm_num [Nat.cast_mul] at h ⊢
    exact h
  have hconst := regularlyVaryingAtTop_const hA
  change RegularlyVaryingAtTop (fun r => A p * r ^ (2 * p) * G r) (2 * (p : ℝ) + α)
  simpa only [mul_assoc, zero_add] using hconst.mul (hpow.mul hG)

/-- Regular variation transfers along a ratio tending to one. -/
theorem RegularlyVaryingAtTop.of_tendsto_div_one {u v : ℝ → ℝ} {ρ : ℝ}
    (hv : RegularlyVaryingAtTop v ρ)
    (hlim : Tendsto (fun r => u r / v r) atTop (𝓝 1)) :
    RegularlyVaryingAtTop u ρ := by
  have hδ : Tendsto (fun r => u r / v r - 1) atTop (𝓝 0) := by
    simpa using hlim.sub_const 1
  have hstep := RegularlyVaryingAtTop.mul_one_add hv hδ
  apply hstep.congr_ae
  filter_upwards [hv.1] with r hr
  field_simp
  ring

/-- Measurability of the finite trinomial driver. -/
theorem momentTriSum_measurable {F : ℕ → ℝ → ℝ} {B : ℕ → ℝ} {p : ℕ}
    (hF : ∀ q, Measurable (F q)) : Measurable (momentTriSum F B p) := by
  unfold momentTriSum
  apply Finset.measurable_sum
  intro a _
  apply Finset.measurable_sum
  intro b _
  by_cases hab : a = p ∨ b = p
  · simpa only [hab, ↓reduceIte] using (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ)))
  · simp only [hab, ↓reduceIte]
    exact (((measurable_const.mul (hF a)).mul (hF b)).mul
      (measurable_id.pow_const (2 * (p - a - b)))).mul measurable_const

/-- Substitute all strictly lower moment asymptotics into the finite trinomial
sum.  The excluded diagonal indices vanish in both the moment expression and its
scalar limit. -/
theorem tendsto_momentTriSum_div {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {A B : ℕ → ℝ} {p : ℕ}
    (hA : ∀ a, 0 < A a) (hGpos : ∀ᶠ r in atTop, 0 < G r)
    (hF : ∀ a, a < p → Tendsto (fun r => F a r / stableScale A G a r) atTop (𝓝 1)) :
    Tendsto (fun r => momentTriSum F B p r / (r ^ (2 * p) * G r ^ 2)) atTop
      (𝓝 (stableTriSum A B p)) := by
  unfold momentTriSum stableTriSum
  simp only [Finset.sum_div]
  apply tendsto_finsetSum
  intro a ha
  apply tendsto_finsetSum
  intro b hb
  by_cases hab : a = p ∨ b = p
  · simp only [hab, ↓reduceIte, zero_div]
    exact tendsto_const_nhds
  · have ha' : a < p := by
      have h := Finset.mem_range.mp ha
      omega
    have hb' : b < p := by
      have h := Finset.mem_range.mp hb
      omega
    have hlim : Tendsto (fun r =>
        (triCoeff p a b (p - a - b) * A a * A b * B (p - a - b)) *
          ((F a r / stableScale A G a r) * (F b r / stableScale A G b r))) atTop
        (𝓝 (triCoeff p a b (p - a - b) * A a * A b * B (p - a - b))) := by
      simpa using tendsto_const_nhds.mul ((hF a ha').mul (hF b hb'))
    rw [ite_eq_right hab]
    refine hlim.congr' ?_
    filter_upwards [hGpos, eventually_gt_atTop (0 : ℝ)] with r hG hr
    have habple : a + b ≤ p := by
      have h := Finset.mem_range.mp hb
      omega
    have hpows : r ^ (2 * p) = r ^ (2 * a) * r ^ (2 * b) * r ^ (2 * (p - a - b)) := by
      calc
        r ^ (2 * p) = r ^ (2 * a + 2 * b + 2 * (p - a - b)) := by congr 1; omega
        _ = r ^ (2 * a) * r ^ (2 * b) * r ^ (2 * (p - a - b)) := by
          rw [pow_add, pow_add]
    unfold stableScale
    rw [hpows]
    simp only [hab, ↓reduceIte]
    field_simp [(hA a).ne', (hA b).ne', hG.ne']

/-- Normalize the actual driver by its leading regularly varying scale. -/
theorem tendsto_stableDriver_div {β α : ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    {B : ℕ → ℝ} {p : ℕ}
    (hα : 0 < α) (hα2 : α < 2) (hp : 1 ≤ p) (hB : ∀ c, 0 < B c)
    (hGpos : ∀ᶠ r in atTop, 0 < G r)
    (hGnorm : Tendsto (fun r => β * r ^ (-α) * G r) atTop (𝓝 α))
    (hT : Tendsto (fun r => momentTriSum F B p r / (r ^ (2 * p) * G r ^ 2)) atTop
      (𝓝 (stableTriSum (stableCoeff α B) B p))) :
    Tendsto (fun r => stableDriver β α F B p r /
      stableScale (fun _ => α * stableTriSum (stableCoeff α B) B p) G p r) atTop (𝓝 1) := by
  have hApos := stableCoeff_pos hα hα2 hB
  have hK : 0 < stableTriSum (stableCoeff α B) B p :=
    stableTriSum_pos_of_lt hp (fun a ha => hApos a) hB
  have hC : 0 < α * stableTriSum (stableCoeff α B) B p := mul_pos hα hK
  have hlim := (hGnorm.mul hT).div_const (α * stableTriSum (stableCoeff α B) B p)
  rw [div_self hC.ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [hGpos, eventually_gt_atTop (0 : ℝ)] with r hG hr
  unfold stableDriver stableScale
  field_simp [hG.ne', hr.ne']

/-- Strict positivity of a scale with positive coefficient. -/
theorem stableScale_pos {A : ℕ → ℝ} {G : ℝ → ℝ} {r : ℝ} {n : ℕ}
    (hA : 0 < A n) (hr : 0 < r) (hG : 0 < G r) : 0 < stableScale A G n r :=
  mul_pos (mul_pos hA (pow_pos hr (2 * n))) hG

/-- **The stable even-moment induction, corner-safe form.**  For every `p`, including
`p = 0`, the moment normalized by `stableCoeff α B p * r^(2p) * G` tends to one.
The only differential assumption is the exact equation almost everywhere, together
with compact absolute continuity. -/
theorem stableMoment_laplace_induction_ae {α β : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {B : ℕ → ℝ} {r₀ : ℝ} (hr₀ : 1 ≤ r₀)
    (hF0 : F 0 = G) (hFmeas : ∀ p, Measurable (F p))
    (hGrv : RegularlyVaryingAtTop G α) (hGpos : ∀ᶠ r in atTop, 0 < G r)
    (hGnorm : Tendsto (fun r => β * r ^ (-α) * G r) atTop (𝓝 α))
    (hB : ∀ c, 0 < B c)
    (hAC : ∀ p, 1 ≤ p → ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval (F p) r₀ R)
    (hODE : ∀ p, 1 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici r₀)),
      HasDerivAt (F p) ((2 * α * F p r + stableDriver β α F B p r) / r) r)
    (hdrv : ∀ p, 1 ≤ p → ∀ R, r₀ ≤ R → ∃ C, ∀ s, r₀ ≤ s → s ≤ R →
      |stableDriver β α F B p s| ≤ C) :
    ∀ p, Tendsto (fun r => F p r / stableScale (stableCoeff α B) G p r) atTop (𝓝 1) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
      cases p with
      | zero =>
          have hEq : (fun r => F 0 r / stableScale (stableCoeff α B) G 0 r)
              =ᶠ[atTop] fun _ => (1 : ℝ) := by
            filter_upwards [hGpos] with r hG
            rw [hF0]
            simp [stableScale, hG.ne']
          exact tendsto_const_nhds.congr' hEq.symm
      | succ p =>
          have hp : 1 ≤ p + 1 := Nat.succ_pos p
          have hApos := stableCoeff_pos hα hα2 hB
          have hT : Tendsto (fun r => momentTriSum F B (p + 1) r /
              (r ^ (2 * (p + 1)) * G r ^ 2)) atTop
              (𝓝 (stableTriSum (stableCoeff α B) B (p + 1))) :=
            tendsto_momentTriSum_div hApos hGpos (fun a ha => ih a ha)
          have hRatio := tendsto_stableDriver_div hα hα2 hp hB hGpos hGnorm hT
          have hK : 0 < stableTriSum (stableCoeff α B) B (p + 1) :=
            stableTriSum_pos_of_lt hp (fun a _ => hApos a) hB
          have hC : 0 < α * stableTriSum (stableCoeff α B) B (p + 1) := mul_pos hα hK
          have hbaseRV : RegularlyVaryingAtTop
              (stableScale (fun _ => α * stableTriSum (stableCoeff α B) B (p + 1)) G (p + 1))
              (2 * ((p + 1 : ℕ) : ℝ) + α) :=
            stableScale_regularlyVarying hC.ne' hGrv
          have hdrvRV : RegularlyVaryingAtTop (stableDriver β α F B (p + 1))
              (2 * ((p + 1 : ℕ) : ℝ) + α) :=
            RegularlyVaryingAtTop.of_tendsto_div_one hbaseRV hRatio
          have hbasepos : ∀ᶠ r in atTop,
              0 < stableScale (fun _ => α * stableTriSum (stableCoeff α B) B (p + 1))
                G (p + 1) r := by
            filter_upwards [hGpos, eventually_gt_atTop (0 : ℝ)] with r hG hr
            exact stableScale_pos hC hr hG
          have hratioPos : ∀ᶠ r in atTop, 0 < stableDriver β α F B (p + 1) r /
              stableScale (fun _ => α * stableTriSum (stableCoeff α B) B (p + 1))
                G (p + 1) r :=
            hRatio.eventually (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num))
          have hdrvpos : ∀ᶠ r in atTop, 0 < stableDriver β α F B (p + 1) r := by
            filter_upwards [hratioPos, hbasepos] with r hr hbase
            by_contra hn
            have hu : stableDriver β α F B (p + 1) r ≤ 0 := le_of_not_gt hn
            have hz : stableDriver β α F B (p + 1) r /
                stableScale (fun _ => α * stableTriSum (stableCoeff α B) B (p + 1))
                  G (p + 1) r ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu hbase.le
            linarith
          have hdrvmeas : Measurable (stableDriver β α F B (p + 1)) :=
            (measurable_const.mul (measurable_rpow_const_real (-α))).mul
              (momentTriSum_measurable hFmeas)
          have hp1 : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast hp
          have hmain := driven_ode_ae (f := F (p + 1)) (h := stableDriver β α F B (p + 1))
            (a := 2 * α) (b := 2 * ((p + 1 : ℕ) : ℝ) + α) (r₀ := r₀)
            (by nlinarith) (by nlinarith) (lt_of_lt_of_le one_pos hr₀)
            (hAC (p + 1) hp) (hODE (p + 1) hp) hdrvmeas (hdrv (p + 1) hp) hdrvRV hdrvpos
          have hlim := hmain.mul hRatio
          rw [mul_one] at hlim
          refine hlim.congr' ?_
          filter_upwards [hdrvpos, hbasepos, hGpos, eventually_gt_atTop (0 : ℝ)]
            with r hd hbase hG hr
          have hrec := stableCoeff_recurrence α B hp
          have hba : 2 * ((p + 1 : ℕ) : ℝ) + α - 2 * α = 2 * ((p + 1 : ℕ) : ℝ) - α := by
            ring
          rw [hba]
          unfold stableScale
          rw [hrec]
          have hden : 2 * ((p + 1 : ℕ) : ℝ) - α ≠ 0 := by nlinarith
          field_simp [hd.ne', hbase.ne', hG.ne', pow_ne_zero (2 * (p + 1)) hr.ne', hden, hK.ne']

/-- The real power identity used to compare the two forms of the source ODE. -/
theorem rpow_neg_sub_one {α r : ℝ} (hr : 0 < r) : r ^ (-α - 1) = r ^ (-α) / r := by
  rw [show -α - 1 = -α + (-1) by ring, Real.rpow_add hr, Real.rpow_neg_one,
    div_eq_mul_inv]

/-- The source's `higherODERhs` is algebraically the driven-ODE right-hand side. -/
theorem driven_stable_eq_higherODERhs (M : SourceModelData) (p : ℕ) {r : ℝ}
    (hr : 0 < r) (u : Fin M.d → ℝ) :
    (2 * M.α * SourceModelData.higherMoment M p r u +
      stableDriver (M.betaCrit : ℝ) M.α
        (fun q s => SourceModelData.higherMoment M q s u)
        (SourceModelData.sourceBallPow M u) p r) / r =
      SourceModelData.higherODERhs M p r u := by
  unfold stableDriver SourceModelData.higherODERhs
  change (2 * M.α * SourceModelData.higherMoment M p r u +
    (M.betaCrit : ℝ) * r ^ (-M.α) * SourceModelData.higherTrinomialSum M p r u) / r = _
  rw [rpow_neg_sub_one hr]
  field_simp

/-- **Arbitrary normalized-source packaging of the stable induction.**  The source
unit ball is not replaced by a Euclidean or finite-window ball.  In particular,
`SourceModelData.sourceBallPow_pos` supplies every driver-weight positivity from
`u ≠ 0`.  The remaining analytic and percolation inputs are exactly those in the
statement, and no spatial-moment finiteness is inferred from `cutMoment`. -/
theorem source_stableMoment_laplace_induction_ae
    (M : SourceModelData) (u : Fin M.d → ℝ) (hu : u ≠ 0)
    (hα : 0 < M.α) (hα2 : M.α < 2) {r₀ : ℝ} (hr₀ : 1 ≤ r₀)
    (hGrv : RegularlyVaryingAtTop (fun r : ℝ => (M.cutMoment 1 r).toReal) M.α)
    (hGpos : ∀ᶠ r in atTop, 0 < (M.cutMoment 1 r).toReal)
    (hGnorm : Tendsto (fun r : ℝ => (M.betaCrit : ℝ) * r ^ (-M.α) *
      (M.cutMoment 1 r).toReal) atTop (𝓝 M.α))
    (hAC : ∀ p, 1 ≤ p → ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval
      (fun s => SourceModelData.higherMoment M p s u) r₀ R)
    (hODE : ∀ p, 1 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici r₀)),
      HasDerivAt (fun s => SourceModelData.higherMoment M p s u)
        (SourceModelData.higherODERhs M p r u) r)
    (hdrv : ∀ p, 1 ≤ p → ∀ R, r₀ ≤ R → ∃ C, ∀ s, r₀ ≤ s → s ≤ R →
      |(M.betaCrit : ℝ) * s ^ (-M.α) * SourceModelData.higherTrinomialSum M p s u| ≤ C) :
    ∀ p, Tendsto (fun r => SourceModelData.higherMoment M p r u /
      stableScale (stableCoeff M.α (SourceModelData.sourceBallPow M u))
        (fun s => (M.cutMoment 1 s).toReal) p r) atTop (𝓝 1) := by
  have hF0 : (fun s => SourceModelData.higherMoment M 0 s u) =
      fun s => (M.cutMoment 1 s).toReal := by
    funext s
    exact SourceModelData.higherMoment_zero M s u
  have hFmeas : ∀ p, Measurable (fun s => SourceModelData.higherMoment M p s u) := by
    intro p
    have hmono : Monotone (fun s : ℝ => displacementMoment M p s u) :=
      fun _ _ h => M2.displacementMoment_mono M p u h
    exact ENNReal.measurable_toReal.comp hmono.measurable
  have hODE' : ∀ p, 1 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici r₀)),
      HasDerivAt (fun s => SourceModelData.higherMoment M p s u)
        ((2 * M.α * SourceModelData.higherMoment M p r u +
          stableDriver (M.betaCrit : ℝ) M.α
            (fun q s => SourceModelData.higherMoment M q s u)
            (SourceModelData.sourceBallPow M u) p r) / r) r := by
    intro p hp
    filter_upwards [hODE p hp, ae_restrict_mem measurableSet_Ici] with r hr hrr
    have hrpos : 0 < r := lt_of_lt_of_le (lt_of_lt_of_le one_pos hr₀) hrr
    rw [driven_stable_eq_higherODERhs M p hrpos u]
    exact hr
  exact stableMoment_laplace_induction_ae (β := (M.betaCrit : ℝ)) hα hα2 hr₀ hF0 hFmeas
    hGrv hGpos hGnorm (fun c => SourceModelData.sourceBallPow_pos M hu c) hAC hODE' hdrv

/-- Finite sums of compactly absolutely continuous functions are absolutely continuous. -/
theorem absolutelyContinuousOnInterval_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun x => ∑ i ∈ s, f i x) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact contDiffOn_const.absolutelyContinuousOnInterval
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Compact absolute continuity of every moment gives it for the complete trinomial driver. -/
theorem stableDriver_absolutelyContinuousOnInterval {β α : ℝ} {F : ℕ → ℝ → ℝ}
    {B : ℕ → ℝ} {p : ℕ} {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : r₀ ≤ R)
    (hAC : ∀ q, AbsolutelyContinuousOnInterval (F q) r₀ R) :
    AbsolutelyContinuousOnInterval (stableDriver β α F B p) r₀ R := by
  have hmem : ∀ x ∈ uIcc r₀ R, x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le hR] at hx
    exact (lt_of_lt_of_le hr₀ hx.1).ne'
  have hrpow : AbsolutelyContinuousOnInterval (fun x : ℝ => x ^ (-α)) r₀ R :=
    ContDiffOn.absolutelyContinuousOnInterval
      (contDiffOn_id.rpow_const_of_ne (fun x hx => hmem x hx))
  have hpow : ∀ n : ℕ, AbsolutelyContinuousOnInterval (fun x : ℝ => x ^ n) r₀ R :=
    fun n => ContDiffOn.absolutelyContinuousOnInterval (contDiffOn_id.pow n)
  have hconst : ∀ c : ℝ, AbsolutelyContinuousOnInterval (fun _ : ℝ => c) r₀ R :=
    fun _ => contDiffOn_const.absolutelyContinuousOnInterval
  have htri : AbsolutelyContinuousOnInterval (momentTriSum F B p) r₀ R := by
    unfold momentTriSum
    apply absolutelyContinuousOnInterval_finset_sum
    intro a _
    apply absolutelyContinuousOnInterval_finset_sum
    intro b _
    by_cases hab : a = p ∨ b = p
    · simp only [hab, ↓reduceIte]
      exact hconst 0
    · simp only [hab, ↓reduceIte]
      exact ((((hconst _).mul (hAC a)).mul (hAC b)).mul (hpow _)).mul (hconst _)
  exact ((hconst β).mul hrpow).mul htri

/-- In particular, no separate local-bound hypothesis is needed when every moment is compactly
absolutely continuous. -/
theorem stableDriver_bound_of_ac {β α : ℝ} {F : ℕ → ℝ → ℝ} {B : ℕ → ℝ}
    {p : ℕ} {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : r₀ ≤ R)
    (hAC : ∀ q, AbsolutelyContinuousOnInterval (F q) r₀ R) :
    ∃ C, ∀ s, r₀ ≤ s → s ≤ R → |stableDriver β α F B p s| ≤ C := by
  obtain ⟨C, hC⟩ := (stableDriver_absolutelyContinuousOnInterval hr₀ hR hAC).exists_bound
  refine ⟨C, fun s hs hsR => ?_⟩
  have hsu : s ∈ uIcc r₀ R := by
    rw [uIcc_of_le hR]
    exact ⟨hs, hsR⟩
  simpa only [Real.norm_eq_abs] using hC s hsu

/-- The stable induction with local driver bounds derived, rather than hypothesized. -/
theorem stableMoment_laplace_induction_ae_of_ac {α β : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {B : ℕ → ℝ} {r₀ : ℝ} (hr₀ : 1 ≤ r₀)
    (hF0 : F 0 = G) (hFmeas : ∀ p, Measurable (F p))
    (hGrv : RegularlyVaryingAtTop G α) (hGpos : ∀ᶠ r in atTop, 0 < G r)
    (hGnorm : Tendsto (fun r => β * r ^ (-α) * G r) atTop (𝓝 α))
    (hB : ∀ c, 0 < B c)
    (hAC : ∀ p, ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval (F p) r₀ R)
    (hODE : ∀ p, 1 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici r₀)),
      HasDerivAt (F p) ((2 * α * F p r + stableDriver β α F B p r) / r) r) :
    ∀ p, Tendsto (fun r => F p r / stableScale (stableCoeff α B) G p r) atTop (𝓝 1) := by
  apply stableMoment_laplace_induction_ae hα hα2 hr₀ hF0 hFmeas hGrv hGpos hGnorm hB
    (fun p _ => hAC p) hODE
  intro p _ R hR
  exact stableDriver_bound_of_ac (lt_of_lt_of_le one_pos hr₀) hR (fun q => hAC q R hR)

/-- Source-form companion with the local driver bound discharged from compact AC.  First-moment
AC is separate because `hAC` ranges over positive spatial-moment orders. -/
theorem source_stableMoment_laplace_induction_ae_of_ac
    (M : SourceModelData) (u : Fin M.d → ℝ) (hu : u ≠ 0)
    (hα : 0 < M.α) (hα2 : M.α < 2) {r₀ : ℝ} (hr₀ : 1 ≤ r₀)
    (hGrv : RegularlyVaryingAtTop (fun r : ℝ => (M.cutMoment 1 r).toReal) M.α)
    (hGpos : ∀ᶠ r in atTop, 0 < (M.cutMoment 1 r).toReal)
    (hGnorm : Tendsto (fun r : ℝ => (M.betaCrit : ℝ) * r ^ (-M.α) *
      (M.cutMoment 1 r).toReal) atTop (𝓝 M.α))
    (hGac : ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval
      (fun s => (M.cutMoment 1 s).toReal) r₀ R)
    (hAC : ∀ p, 1 ≤ p → ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval
      (fun s => SourceModelData.higherMoment M p s u) r₀ R)
    (hODE : ∀ p, 1 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici r₀)),
      HasDerivAt (fun s => SourceModelData.higherMoment M p s u)
        (SourceModelData.higherODERhs M p r u) r) :
    ∀ p, Tendsto (fun r => SourceModelData.higherMoment M p r u /
      stableScale (stableCoeff M.α (SourceModelData.sourceBallPow M u))
        (fun s => (M.cutMoment 1 s).toReal) p r) atTop (𝓝 1) := by
  apply source_stableMoment_laplace_induction_ae M u hu hα hα2 hr₀ hGrv hGpos hGnorm hAC hODE
  intro p _ R hR
  have hpos : 0 < r₀ := lt_of_lt_of_le one_pos hr₀
  have hb := stableDriver_bound_of_ac (β := (M.betaCrit : ℝ)) (α := M.α)
    (F := fun q s => SourceModelData.higherMoment M q s u)
    (B := SourceModelData.sourceBallPow M u) (p := p) hpos hR (fun q => by
      cases q with
      | zero => simpa only [SourceModelData.higherMoment_zero] using hGac R hR
      | succ q => exact hAC (q + 1) (Nat.succ_pos q) R hR)
  exact hb

end

end PercLib.CriticalLRP.EvenMoment
