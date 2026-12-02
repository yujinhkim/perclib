module
public import PercLib.CriticalLRP.MomentMonotonicity
public import PercLib.CriticalLRP.Orchestration.HDRegime.Defs
public import PercLib.CriticalLRP.Analysis.Cutoff.Kernel.StrictDecrease


/-!
Independent API checks for Definitions I.1.3, I.1.5 and I.5.1.
No new definitions and no model-theoretic claims beyond these interfaces.
-/

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

@[expose] public section

namespace PercLib.CriticalLRP.Orchestration

/--
SOURCE_COMPARISON (I.1.5): for `0 < s ≤ r`, the stored cutoff `K s - K r` is
exactly the paper's integral of `|K'|` over `Ioc s r`. The only premise is a
`SourceModelData`; positivity of `K` makes the nonnegative tail integral finite.
No differentiability or integrability premise is added. The source uses `r > 0`,
which follows here from `0 < s ≤ r`.
-/
theorem source_cutoffProfile_eq_integral_api_check (M : SourceModelData)
    {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    FiniteVolume.cutoffProfile M.K r s = ∫ t in Ioc s r, |deriv M.K t| := by
  let f : ℝ → ℝ := fun t => |deriv M.K t|
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioi s)) :=
    (measurable_deriv M.K).abs.aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi s)] f :=
    Eventually.of_forall fun t => abs_nonneg (deriv M.K t)
  have htail : (∫⁻ t in Ioi s, ENNReal.ofReal (f t)) ≠ ∞ := by
    intro htop
    have hK := M.K_eq_lintegral hs
    rw [htop, ENNReal.toReal_top] at hK
    have hpos := M.K_pos hs
    linarith
  have hint : IntegrableOn f (Ioi s) :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas hnn).mp htail
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hintr : IntegrableOn f (Ioi r) := hint.mono_set (Ioi_subset_Ioi hsr)
  have hintm : IntegrableOn f (Ioc s r) := hint.mono_set Ioc_subset_Ioi_self
  have hsplit : (∫ t in Ioi s, f t) =
      (∫ t in Ioc s r, f t) + ∫ t in Ioi r, f t := by
    rw [← Ioc_union_Ioi_eq_Ioi hsr]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hintm hintr
  rw [FiniteVolume.cutoffProfile_of_le hsr]
  change M.K s - M.K r = ∫ t in Ioc s r, f t
  dsimp only [f] at hsplit ⊢
  rw [← M.K_eq_integral s hs, ← M.K_eq_integral r hr] at hsplit
  linarith

/--
SOURCE_COMPARISON (I.1.5): on an unordered pair this is literally loop zero,
zero outside the source-norm ball, and the printed truncated derivative integral
inside it. No finiteness, sharpness, positivity of `β_c`, or cluster assertion is
used. The statement is proved for every real cutoff; the paper only calls `r > 0`.
-/
theorem source_cutKernel_mk_eq_integral_api_check (M : SourceModelData)
    (r : ℝ) (x y : M.V) :
    M.cutKernel r s(x, y) =
      if x = y then 0 else if M.S.dist x y ≤ r then
        ∫ t in Ioc (M.S.dist x y) r, |deriv M.K t| else 0 := by
  rw [SourceModelData.cutKernel, cutRadialSym, radialSym_mk]
  by_cases hxy : x = y
  · simp [hxy]
  · rw [ite_eq_right hxy, ite_eq_right hxy]
    by_cases hdist : M.S.dist x y ≤ r
    · rw [ite_eq_left hdist]
      exact source_cutoffProfile_eq_integral_api_check M (M.S.dist_pos hxy) hdist
    · rw [ite_eq_right hdist]
      exact FiniteVolume.cutoffProfile_of_lt (lt_of_not_ge hdist)

/--
SOURCE_COMPARISON (I.1.5, parenthetical): for every `r > 0`, an actual
`0 < c < 1` gives both the printed pointwise edgewise bound and stochastic
domination on every measurable increasing event. The reduced law is uncut and
has parameter `c * β_c`, with `c = 1 - ε`. No subcritical mean finiteness is
assumed or concluded; even `β_c > 0` is unnecessary for this comparison.
-/
theorem source_cutoff_law_domination_api_check (M : SourceModelData)
    {r : ℝ} (hr : 0 < r) :
    ∃ c : NNReal, 0 < (c : ℝ) ∧ (c : ℝ) < 1 ∧
      (∀ e : Sym2 M.V, M.cutKernel r e ≤ (c : ℝ) * M.kernel e) ∧
      ∀ {A : Set (Config M.V)}, MeasurableSet A → IsIncreasing A →
        M.cutLaw r A ≤ M.law (M.betaCrit * c) A := by
  obtain ⟨c, hc0, hc1, hdom⟩ := M.exists_reduced_coefficient hr
  refine ⟨c, hc0, hc1, hdom, ?_⟩
  intro A hA hinc
  let ε : ℝ := 1 - (c : ℝ)
  have hε0 : 0 ≤ ε := by dsimp [ε]; linarith
  have hε1 : ε ≤ 1 := by dsimp [ε]; linarith
  have hdom' : ∀ e : Sym2 M.V, M.cutKernel r e ≤ (1 - ε) * M.kernel e := by
    simpa only [ε, sub_sub_cancel] using hdom
  have h := M.cutLaw_le_reduced hε0 hε1 hdom' hA hinc
  have hmk : NNReal.mk (1 - ε) (by dsimp [ε]; linarith) = c := by
    ext
    simp only [NNReal.coe_mk, ε, sub_sub_cancel]
  rwa [hmk] at h

/--
SOURCE_COMPARISON (I.5.1): the four alternatives are exactly the source list.
The two `TwoPoint*` predicates unfold to existential positive constants and
off-diagonal upper bounds at the original critical law; alternative four is
`d = 3α < 6` together with `Hydro`. No HD alternative is proved for the witness.
-/
theorem source_hdplus_four_alternatives_api_check (M : SourceModelData) :
    HDplus M ↔
      (3 * M.α < (M.d : ℝ)) ∨
      (6 < M.d ∧ HDRegime.TwoPointPowerBound M) ∨
      (M.d = 6 ∧ M.α = 2 ∧ HDRegime.TwoPointLogBound M) ∨
      ((M.d : ℝ) = 3 * M.α ∧ (M.d : ℝ) < 6 ∧ Hydro M) := by
  simp only [HDplus, HD, HDRegime.TwoPointPowerBound,
    HDRegime.TwoPointLogBound, or_assoc]

/-- SOURCE_COMPARISON (I.1.3): the full normalized interface is inhabited. -/
theorem source_model_witness_nonempty_api_check : Nonempty SourceModelData :=
  ⟨Witness.sourceModelWitness 1 le_rfl 1 zero_lt_one⟩

/--
SOURCE_COMPARISON (I.1.3 normalization): an arbitrary positive-definite,
absolutely homogeneous normlike function has a positive rescaling whose unit
ball has volume one. This is only the norm-rescaling assertion; it does not
claim to implement the separate kernel-constant `C = 1` transformation.
-/
theorem source_arbitrary_norm_normalization_api_check {d : ℕ}
    {ρ : (Fin d → ℝ) → ℝ}
    (h_add : ∀ x y, ρ (x + y) ≤ ρ x + ρ y) (h_cont : Continuous ρ)
    (h_hom : ∀ (c : ℝ) (x : Fin d → ℝ), ρ (c • x) = |c| * ρ x)
    (h_pos : ∀ x, ρ x = 0 → x = 0) (hd : 0 < d) :
    ∃ a : ℝ, 0 < a ∧
      volume (LatticeGeometry.rhoBall (fun x => a * ρ x) 1) = 1 :=
  LatticeGeometry.exists_normalized_unitBall h_add h_cont h_hom h_pos hd

end PercLib.CriticalLRP.Orchestration

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.Orchestration.source_cutoffProfile_eq_integral_api_check
#print axioms PercLib.CriticalLRP.Orchestration.source_cutKernel_mk_eq_integral_api_check
#print axioms PercLib.CriticalLRP.Orchestration.source_cutoff_law_domination_api_check
#print axioms PercLib.CriticalLRP.Orchestration.source_hdplus_four_alternatives_api_check
#print axioms PercLib.CriticalLRP.Orchestration.source_model_witness_nonempty_api_check
#print axioms PercLib.CriticalLRP.Orchestration.source_arbitrary_norm_normalization_api_check
