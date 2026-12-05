/-
# Theorem I.1.6 assembly (swarm smx6qbmks, member m7, direction G)

The arithmetic core of the source's deduction of (I.1.6) from Propositions I.4.2, I.4.15 and
I.4.20: if

* `E_{β_c,r}|K| ∼ (α/β_c) r^α`  (Proposition I.4.2),
* `Ê_{β_c,r}|K| = E|K|²/E|K| ∼ A r^{2α}`  (Proposition I.4.15 in the size-biased normalisation
  used in the proof of (I.1.7), §I.3.2),
* `E|K|^p ∼ (2p-3)!! (E|K|²/E|K|)^{p-1} E|K|` for every `p ≥ 1`  (Proposition I.4.20),

then `E_{β_c,r}|K|^p ∼ (2p-3)!! A^{p-1}(α/β_c) r^{(2p-1)α}`, the moment half of Theorem I.1.6.

`tendsto_meanRatio_of_printed` records the source's constant discrepancy: Proposition I.4.15 as
printed (`E|K|² ∼ A₂ r^{3α}`) gives the *size-biased* scale `A = A₂/(α/β_c)`, while Theorem I.1.6
uses `A` for the size-biased scale.  Both readings are exposed.
-/
module

public import PercLib.CriticalLRP.Analysis.ClusterVolumeTail.I16Assembly.Defs

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.SmxM7

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.I17
open PercLib.CriticalLRP.VolumeMoments.HigherMoments

theorem mom_nonneg (M : SourceModelData) (p : ℕ) (r : ℝ) : 0 ≤ mom M p r :=
  ENNReal.toReal_nonneg

theorem meanRatio_nonneg (M : SourceModelData) (r : ℝ) : 0 ≤ meanRatio M r :=
  div_nonneg (mom_nonneg M 2 r) (mom_nonneg M 1 r)

theorem one_le_mom_one (M : SourceModelData) (r : ℝ) (h : M.cutMoment 1 r ≠ ⊤) :
    1 ≤ mom M 1 r := by
  have h2 := ENNReal.toReal_mono h (M.one_le_cutMoment_one r)
  simpa [mom] using h2

theorem mom_one_pos (M : SourceModelData) (r : ℝ) (h : M.cutMoment 1 r ≠ ⊤) :
    0 < mom M 1 r := lt_of_lt_of_le one_pos (one_le_mom_one M r h)

/-- **Proposition I.4.15 in the size-biased normalisation.**  If `E|K|² ∼ A₂ r^{3α}` (the printed
form) and `E|K| ∼ c r^α` then `E|K|²/E|K| ∼ (A₂/c) r^{2α}`.  This is the renormalisation of the
constant `A` between Proposition I.4.15 and Theorem I.1.6. -/
theorem tendsto_meanRatio_of_printed (M : SourceModelData) {A₂ c α : ℝ}
    (hA₂ : 0 < A₂) (hc : 0 < c) (_hα : 0 < α)
    (h1 : Tendsto (fun r : ℝ => mom M 1 r / (c * r ^ α)) atTop (𝓝 1))
    (h2 : Tendsto (fun r : ℝ => mom M 2 r / (A₂ * r ^ (3 * α))) atTop (𝓝 1)) :
    Tendsto (fun r : ℝ => meanRatio M r / ((A₂ / c) * r ^ (2 * α))) atTop (𝓝 1) := by
  have hA₂c : 0 < A₂ / c := div_pos hA₂ hc
  have hdiv : Tendsto (fun r : ℝ =>
      (mom M 2 r / (A₂ * r ^ (3 * α))) / (mom M 1 r / (c * r ^ α))) atTop (𝓝 (1 / 1)) :=
    h2.div h1 one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), h1.eventually_ne one_ne_zero] with r hr hne
  have hm1 : mom M 1 r ≠ 0 := by
    intro h0
    apply hne
    rw [h0, zero_div]
  have hrpow : r ^ (3 * α) = r ^ (2 * α) * r ^ α := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  simp only [meanRatio]
  rw [hrpow]
  have hr2 : r ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hr1 : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hA2' : A₂ ≠ 0 := hA₂.ne'
  have hAc' : A₂ / c ≠ 0 := hA₂c.ne'
  have hc' : c ≠ 0 := hc.ne'
  field_simp

/-- **The constant identification of Theorem I.1.6.**  From `E|K| ∼ c r^α` and the size-biased
scale `E|K|²/E|K| ∼ A r^{2α}`, the `p`-th moment scales as
`(2p-3)!! A^{p-1} c r^{(2p-1)α}`, exactly the right-hand side `I16rhs` of the source theorem. -/
theorem tendsto_scaled_moment (M : SourceModelData) {A c α : ℝ}
    (hA : 0 < A) (hc : 0 < c)
    (h1 : Tendsto (fun r : ℝ => mom M 1 r / (c * r ^ α)) atTop (𝓝 1))
    (hρ : Tendsto (fun r : ℝ => meanRatio M r / (A * r ^ (2 * α))) atTop (𝓝 1))
    (p : ℕ) (hp : 1 ≤ p) :
    Tendsto (fun r : ℝ => meanRatio M r ^ ((p : ℝ) - 1) * mom M 1 r /
      (A ^ (p - 1) * c * r ^ ((2 * (p : ℝ) - 1) * α))) atTop (𝓝 1) := by
  have he : ((p : ℝ) - 1) = ((p - 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_one, Nat.cast_sub hp]
  have hAe : A ^ ((p : ℝ) - 1) = A ^ (p - 1) := by
    rw [he, Real.rpow_natCast]
  have hpow : Tendsto (fun r : ℝ =>
      (meanRatio M r / (A * r ^ (2 * α))) ^ ((p : ℝ) - 1)) atTop (𝓝 1) := by
    have h := hρ.rpow_const (p := (p : ℝ) - 1) (Or.inl one_ne_zero)
    simpa using h
  have hpow' : Tendsto (fun r : ℝ => meanRatio M r ^ ((p : ℝ) - 1) /
      (A ^ (p - 1) * (r ^ (2 * α)) ^ ((p : ℝ) - 1))) atTop (𝓝 1) := by
    refine hpow.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [Real.div_rpow (meanRatio_nonneg M r) (mul_nonneg hA.le (Real.rpow_nonneg hr.le _)),
      Real.mul_rpow hA.le (Real.rpow_nonneg hr.le _), hAe]
  have hmul : Tendsto (fun r : ℝ => (meanRatio M r ^ ((p : ℝ) - 1) /
      (A ^ (p - 1) * (r ^ (2 * α)) ^ ((p : ℝ) - 1))) *
        (mom M 1 r / (c * r ^ α))) atTop (𝓝 (1 * 1)) :=
    hpow'.mul h1
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hrpow : (r ^ (2 * α)) ^ ((p : ℝ) - 1) = r ^ (2 * α * ((p : ℝ) - 1)) :=
    (Real.rpow_mul hr.le (2 * α) ((p : ℝ) - 1)).symm
  have hexp : 2 * α * ((p : ℝ) - 1) + α = (2 * (p : ℝ) - 1) * α := by ring
  have hsplit : r ^ ((2 * (p : ℝ) - 1) * α) =
      (r ^ (2 * α)) ^ ((p : ℝ) - 1) * r ^ α := by
    rw [hrpow, ← Real.rpow_add hr, hexp]
  rw [hsplit]
  have hr1 : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hr2 : (r ^ (2 * α)) ^ ((p : ℝ) - 1) ≠ 0 := by
    rw [hrpow]
    exact (Real.rpow_pos_of_pos hr _).ne'
  have hA' : A ^ (p - 1) ≠ 0 := (pow_pos hA _).ne'
  have hc' : c ≠ 0 := hc.ne'
  field_simp

/-- Compatibility with the production export of Proposition I.4.20: the output of
`VolumeMoments.HigherMoments.SecondInduction.moment_asymptotic_all` for the canonical cutoff
family is exactly the hypothesis `h420` used below. -/
theorem h420_of_moment_asymptotic_all (M : SourceModelData)
    (h : ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ =>
      I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r /
        mixedMoment p (I420Case3.momOf (fun r => M.cutProb r) (0 : M.V)) r) atTop (𝓝 1)) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r : ℝ => mom M p r / mixedMoment p (mom M) r) atTop (𝓝 1) := by
  intro p hp
  exact (h p hp).congr' (Eventually.of_forall fun r => by
    simp only [mixedMoment, momentRatio, mom_eq_momOf])

/-- **Theorem I.1.6 from the three source propositions.**  With `c = α/β_c`, the printed
asymptotics of Propositions I.4.2, I.4.15 (size-biased form) and I.4.20 give
`E_{β_c,r}|K|^p ∼ (2p-3)!! A^{p-1} c r^{(2p-1)α}`, the moment half of (I.1.6). -/
theorem real_asymptotic_of_source_propositions (M : SourceModelData) {A : ℝ}
    (hA : 0 < A) (hβ : 0 < (M.betaCrit : ℝ))
    (hnePow : SwarmM1.MomentFinite M)
    (h1 : Tendsto (fun r : ℝ => mom M 1 r / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α))
      atTop (𝓝 1))
    (hρ : Tendsto (fun r : ℝ => meanRatio M r / (A * r ^ (2 * M.α))) atTop (𝓝 1))
    (h420 : ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r : ℝ => mom M p r / mixedMoment p (mom M) r) atTop (𝓝 1)) :
    ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => mom M p r /
      (dblFact (p - 1) * A ^ (p - 1) * (M.α / (M.betaCrit : ℝ)) *
        r ^ ((2 * (p : ℝ) - 1) * M.α))) atTop (𝓝 1) := by
  intro p hp
  have hc : 0 < M.α / (M.betaCrit : ℝ) := div_pos M.hα hβ
  have hscaled := tendsto_scaled_moment M (A := A) (c := M.α / (M.betaCrit : ℝ))
    (α := M.α) hA hc h1 hρ p hp
  have hmon1 : ∀ r : ℝ, mom M 1 r ≠ 0 := fun r => (mom_one_pos M r (hnePow r 1)).ne'
  have hmon2pos : ∀ r : ℝ, 0 < mom M 2 r := by
    intro r
    have hle : mom M 1 r ≤ mom M 2 r :=
      ENNReal.toReal_mono (hnePow r 2) (M.cutMoment_one_le_cutMoment_two r)
    linarith [one_le_mom_one M r (hnePow r 1)]
  have hmul := (h420 p hp).mul hscaled
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hρe : (mom M 2 r / mom M 1 r) ^ ((p : ℝ) - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (div_pos (hmon2pos r) (mom_one_pos M r (hnePow r 1))) _).ne'
  have hm1r : mom M 1 r ≠ 0 := hmon1 r
  have hA' : A ^ (p - 1) ≠ 0 := (pow_pos hA _).ne'
  have hc' : M.α / (M.betaCrit : ℝ) ≠ 0 := hc.ne'
  have hrα : r ^ M.α ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hrE : r ^ ((2 * (p : ℝ) - 1) * M.α) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  simp only [mixedMoment, momentRatio, meanRatio, dblFact]
  field_simp

/-- `I16rhs` is positive at every positive radius. -/
theorem I16rhs_pos (M : SourceModelData) {A : ℝ} (hA : 0 < A) (hβ : 0 < (M.betaCrit : ℝ))
    (p : ℕ) (r : ℝ) (hr : 0 < r) : 0 < I16rhs M A p r := by
  have hM : (0 : ℝ) < ((VolumeMoments.M (p - 1) : ℕ) : ℝ) := by
    exact_mod_cast VolumeMoments.M_pos (p - 1)
  have hc : (0 : ℝ) < M.α / (M.betaCrit : ℝ) := div_pos M.hα hβ
  unfold I16rhs
  exact mul_pos (mul_pos (mul_pos hM (pow_pos hA _)) hc) (Real.rpow_pos_of_pos hr _)

/-- The `ℕ`-indexed `I16` schema of (I.1.6) from the real moment asymptotics and the
Bochner-integral bridge between the volume law and the cutoff cluster moment. -/
theorem I16_of_moment_asymptotics (M : SourceModelData) {A c : ℝ}
    (hnePow : SwarmM1.MomentFinite M)
    (hreal : ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => mom M p r /
      (dblFact (p - 1) * A ^ (p - 1) * c * r ^ ((2 * (p : ℝ) - 1) * M.α))) atTop (𝓝 1)) :
    SwarmM1.I16 (fun r : ℝ => volumeLaw (M.cutProb r) (0 : M.V)) A c M.α := by
  intro k
  have h := hreal (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  refine h.congr' ?_
  filter_upwards with r
  rw [integral_pow_volumeLaw_eq (M.cutProb r) (0 : M.V) (k + 1) (hnePow r (k + 1))]
  have hexp : (2 * ((k + 1 : ℕ) : ℝ) - 1) * M.α = (((2 * k + 1 : ℕ)) : ℝ) * M.α := by
    have h2 : ((2 * k + 1 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) - 1 := by
      push_cast
      ring
    rw [h2]
  rw [hexp]
  have hk : k + 1 - 1 = k := by omega
  rw [hk]
  rfl

/-- **Theorem I.1.6 at an arbitrary normalized source model, from the three printed source
propositions.**  The moment statement (I.1.6) is derived in both the real and the frozen
`ENNReal` form, and the tail (I.1.7) is derived through Proposition I.3.2.

The remaining hypotheses are exactly the source inputs that are not themselves proved here:
the sharpness input `SubcriticalFiniteMean` (used only to obtain finiteness of every cutoff
moment), almost-sure finiteness of the critical cluster, the source restoration estimate (I.3.5),
and the three printed asymptotics I.4.2/I.4.15/I.4.20. -/
theorem theorem_I_1_6_of_source_propositions (M : SourceModelData) {A C : ℝ}
    (hA : 0 < A) (hC : 0 < C) (hβ : 0 < (M.betaCrit : ℝ))
    (hsub : M.SubcriticalFiniteMean)
    (hfin : ∀ᵐ ω ∂M.criticalLaw, clusterVol ω (0 : M.V) ≠ ⊤)
    (hI35 : ∀ᶠ r in atTop, ∀ h' > 0,
      Analysis.I32.lapDefect (volumeLaw (M.cutProb r) (0 : M.V)) h'
          ≤ Analysis.I32.lapDefect (volumeLaw (critProb M) (0 : M.V)) h' ∧
      Analysis.I32.lapDefect (volumeLaw (critProb M) (0 : M.V)) h'
          ≤ Analysis.I32.lapDefect (volumeLaw (M.cutProb r) (0 : M.V)) h' +
            C * r ^ (-M.α) *
              (∫ x, x * Real.exp (-(h' * x)) ∂(volumeLaw (M.cutProb r) (0 : M.V))) *
              Analysis.I32.lapDefect (volumeLaw (critProb M) (0 : M.V)) h')
    (h1 : Tendsto (fun r : ℝ => mom M 1 r / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α))
      atTop (𝓝 1))
    (hρ : Tendsto (fun r : ℝ => meanRatio M r / (A * r ^ (2 * M.α))) atTop (𝓝 1))
    (h420 : ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r : ℝ => mom M p r / mixedMoment p (mom M) r) atTop (𝓝 1)) :
    (∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r : ℝ => M.cutMoment p r / ENNReal.ofReal (I16rhs M A p r)) atTop (𝓝 1)) ∧
    Tendsto (fun n : ℕ => M.tailProb n /
      (M.α / (M.betaCrit : ℝ) * Real.sqrt (2 / (Real.pi * A)) *
        (1 / Real.sqrt (n : ℝ)))) atTop (𝓝 1) := by
  have hnePow := momentFinite_of_subcritical M hβ hsub
  have hreal := real_asymptotic_of_source_propositions M hA hβ hnePow h1 hρ h420
  have h16 := I16_of_moment_asymptotics M (c := M.α / (M.betaCrit : ℝ)) hnePow hreal
  constructor
  · intro p hp
    have hbr : ∀ᶠ r in atTop, M.cutMoment p r / ENNReal.ofReal (I16rhs M A p r)
        = ENNReal.ofReal ((M.cutMoment p r).toReal / I16rhs M A p r) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hR : 0 < I16rhs M A p r := I16rhs_pos M hA hβ p r hr
      have hEq : M.cutMoment p r = ENNReal.ofReal ((M.cutMoment p r).toReal) :=
        (ENNReal.ofReal_toReal (hnePow r p)).symm
      conv_lhs => rw [hEq]
      rw [← ENNReal.ofReal_div_of_pos hR]
    have hlim : Tendsto (fun r : ℝ =>
        ENNReal.ofReal ((M.cutMoment p r).toReal / I16rhs M A p r)) atTop (𝓝 1) := by
      have hcont : Tendsto (fun r : ℝ => ENNReal.ofReal (mom M p r /
          (dblFact (p - 1) * A ^ (p - 1) * (M.α / (M.betaCrit : ℝ)) *
            r ^ ((2 * (p : ℝ) - 1) * M.α)))) atTop (𝓝 (ENNReal.ofReal 1)) :=
        (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp (hreal p hp)
      simpa [I16rhs, dblFact, mom] using hcont
    exact hlim.congr' (hbr.mono fun r hr => hr.symm)
  · have htail := SwarmM1.model_tendsto_tail_I17_of_I16 M hA hC hβ hfin hnePow h16 hI35
    refine htail.congr' ?_
    filter_upwards with n
    rfl

/-- **Theorem I.1.6 from Proposition I.4.15 in its printed form.**  The printed form
`E|K|² ∼ A₂ r^{3α}` renormalises to the size-biased scale `A = A₂/(α/β_c)` used by
Theorem I.1.6; the resulting constant is made explicit. -/
theorem theorem_I_1_6_of_printed_I415 (M : SourceModelData) {A₂ C : ℝ}
    (hA₂ : 0 < A₂) (hC : 0 < C) (hβ : 0 < (M.betaCrit : ℝ))
    (hsub : M.SubcriticalFiniteMean)
    (hfin : ∀ᵐ ω ∂M.criticalLaw, clusterVol ω (0 : M.V) ≠ ⊤)
    (hI35 : ∀ᶠ r in atTop, ∀ h' > 0,
      Analysis.I32.lapDefect (volumeLaw (M.cutProb r) (0 : M.V)) h'
          ≤ Analysis.I32.lapDefect (volumeLaw (critProb M) (0 : M.V)) h' ∧
      Analysis.I32.lapDefect (volumeLaw (critProb M) (0 : M.V)) h'
          ≤ Analysis.I32.lapDefect (volumeLaw (M.cutProb r) (0 : M.V)) h' +
            C * r ^ (-M.α) *
              (∫ x, x * Real.exp (-(h' * x)) ∂(volumeLaw (M.cutProb r) (0 : M.V))) *
              Analysis.I32.lapDefect (volumeLaw (critProb M) (0 : M.V)) h')
    (h1 : Tendsto (fun r : ℝ => mom M 1 r / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α))
      atTop (𝓝 1))
    (h2 : Tendsto (fun r : ℝ => mom M 2 r / (A₂ * r ^ (3 * M.α))) atTop (𝓝 1))
    (h420 : ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r : ℝ => mom M p r / mixedMoment p (mom M) r) atTop (𝓝 1)) :
    (∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => M.cutMoment p r /
        ENNReal.ofReal (I16rhs M (A₂ / (M.α / (M.betaCrit : ℝ))) p r)) atTop (𝓝 1)) ∧
    Tendsto (fun n : ℕ => M.tailProb n /
      (M.α / (M.betaCrit : ℝ) *
        Real.sqrt (2 / (Real.pi * (A₂ / (M.α / (M.betaCrit : ℝ))))) *
        (1 / Real.sqrt (n : ℝ)))) atTop (𝓝 1) := by
  have hc : 0 < M.α / (M.betaCrit : ℝ) := div_pos M.hα hβ
  have hρ := tendsto_meanRatio_of_printed M (A₂ := A₂) (c := M.α / (M.betaCrit : ℝ))
    (α := M.α) hA₂ hc M.hα h1 h2
  exact theorem_I_1_6_of_source_propositions M (A := A₂ / (M.α / (M.betaCrit : ℝ)))
    (div_pos hA₂ hc) hC hβ hsub hfin hI35 h1 hρ h420

/-- **The frozen-anchor shape of Theorem I.1.6**: the existential statement of
`Orchestration.theorem_I_1_6`, with the moment and tail halves derived from the source
propositions instead of assumed. -/
theorem theorem_I_1_6_shape (M : SourceModelData) {A C : ℝ}
    (hA : 0 < A) (hC : 0 < C) (hβ : 0 < (M.betaCrit : ℝ))
    (hsub : M.SubcriticalFiniteMean)
    (hfin : ∀ᵐ ω ∂M.criticalLaw, clusterVol ω (0 : M.V) ≠ ⊤)
    (hI35 : ∀ᶠ r in atTop, ∀ h' > 0,
      Analysis.I32.lapDefect (volumeLaw (M.cutProb r) (0 : M.V)) h'
          ≤ Analysis.I32.lapDefect (volumeLaw (critProb M) (0 : M.V)) h' ∧
      Analysis.I32.lapDefect (volumeLaw (critProb M) (0 : M.V)) h'
          ≤ Analysis.I32.lapDefect (volumeLaw (M.cutProb r) (0 : M.V)) h' +
            C * r ^ (-M.α) *
              (∫ x, x * Real.exp (-(h' * x)) ∂(volumeLaw (M.cutProb r) (0 : M.V))) *
              Analysis.I32.lapDefect (volumeLaw (critProb M) (0 : M.V)) h')
    (h1 : Tendsto (fun r : ℝ => mom M 1 r / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α))
      atTop (𝓝 1))
    (hρ : Tendsto (fun r : ℝ => meanRatio M r / (A * r ^ (2 * M.α))) atTop (𝓝 1))
    (h420 : ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r : ℝ => mom M p r / mixedMoment p (mom M) r) atTop (𝓝 1)) :
    ∃ A' : ℝ, 0 < A' ∧
      (∀ p : ℕ, 1 ≤ p →
        Tendsto (fun r : ℝ => M.cutMoment p r / ENNReal.ofReal (I16rhs M A' p r))
          atTop (𝓝 1)) ∧
      Tendsto (fun n : ℕ => M.tailProb n /
        (M.α / (M.betaCrit : ℝ) * Real.sqrt (2 / (Real.pi * A')) *
          (1 / Real.sqrt (n : ℝ)))) atTop (𝓝 1) :=
  ⟨A, hA, theorem_I_1_6_of_source_propositions M hA hC hβ hsub hfin hI35 h1 hρ h420⟩

end PercLib.CriticalLRP.SmxM7

/-! ## Axiom audit -/

#print axioms PercLib.CriticalLRP.SmxM7.integral_pow_volumeLaw_eq
#print axioms PercLib.CriticalLRP.SmxM7.momentFinite_of_subcritical
#print axioms PercLib.CriticalLRP.SmxM7.tendsto_meanRatio_of_printed
#print axioms PercLib.CriticalLRP.SmxM7.tendsto_scaled_moment
#print axioms PercLib.CriticalLRP.SmxM7.real_asymptotic_of_source_propositions
#print axioms PercLib.CriticalLRP.SmxM7.I16rhs_pos
#print axioms PercLib.CriticalLRP.SmxM7.I16_of_moment_asymptotics
#print axioms PercLib.CriticalLRP.SmxM7.theorem_I_1_6_of_source_propositions
#print axioms PercLib.CriticalLRP.SmxM7.theorem_I_1_6_of_printed_I415
#print axioms PercLib.CriticalLRP.SmxM7.theorem_I_1_6_shape
