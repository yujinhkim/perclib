/-
# Lemma I.5.8: signed DF cancellation at the actual infinite cutoff law

This file supplies the real-valued `(DF)` comparison left open by
`I58ReflectionTransport.lean`.  It uses the genuine `M.cutLaw r`, its point-reflection
invariance, and no finite-window substitute.  The analytic inputs are Bochner
integrability of the signed `D` term and almost-everywhere finiteness of the relevant
clusters.  Integrability of its reflected partner `F` is derived, not assumed separately.

The real observations use connection indicators defined directly in `ℝ`.  The cluster
volume conversion is used only on the explicitly finite almost-everywhere domain; no
`toReal ⊤ = 0` cancellation is used.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Transport.I58ReflectionTransport
public import PercLib.CriticalLRP.Analysis.BallAverage

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

open MeasureTheory Measure Finset Filter
open scoped ENNReal NNReal Topology

@[expose] public section

noncomputable section

attribute [local instance] Classical.propDecidable

namespace PercLib.CriticalLRP.I58FluxTransport

open PercLib.CriticalLRP.Orchestration

variable {d : ℕ}

/-- The real-valued indicator of `a ↔ b`. -/
noncomputable def connR (a b : Lat d) (ω : Config (Lat d)) : ℝ :=
  if Connects ω a b then 1 else 0

/-- The real-valued indicator of `a ↮ b`. -/
noncomputable def discR (a b : Lat d) (ω : Config (Lat d)) : ℝ :=
  if ¬Connects ω a b then 1 else 0

/-- The signed first directional moment of the cluster rooted at `a`. -/
noncomputable def linearClusterMoment (u : Fin d → ℝ) (a : Lat d)
    (ω : Config (Lat d)) : ℝ :=
  ∑' x, connR a x ω * dotR u x

/-- The signed first directional moment of `K_a`, recentred at `y`. -/
noncomputable def shiftedLinearClusterMoment (u : Fin d → ℝ) (a y : Lat d)
    (ω : Config (Lat d)) : ℝ :=
  ∑' z, connR a z ω * dotR u (z - y)

/-- The source's `D` integrand in the six-term expansion of Lemma I.5.8, on the finite
cluster-volume domain specified in the source-facing theorems. -/
noncomputable def dfTermD (χ : Lat d → ℝ) (u : Fin d → ℝ) (y : Lat d)
    (ω : Config (Lat d)) : ℝ :=
  χ y * (discR y 0 ω * ((clusterVol ω 0).toReal *
    (dotR u y * shiftedLinearClusterMoment u y y ω)))

/-- The source's `F` integrand in the six-term expansion of Lemma I.5.8, on the same
finite cluster-volume domain. -/
noncomputable def dfTermF (χ : Lat d → ℝ) (u : Fin d → ℝ) (y : Lat d)
    (ω : Config (Lat d)) : ℝ :=
  χ y * (discR y 0 ω * ((clusterVol ω y).toReal *
    (dotR u y * linearClusterMoment u 0 ω)))

/-! ## Measurability and elementary reflection identities -/

theorem measurable_connR (a b : Lat d) : Measurable (connR a b) := by
  exact Measurable.ite (measurableSet_connects a b) measurable_const measurable_const

theorem measurable_discR (a b : Lat d) : Measurable (discR a b) := by
  exact Measurable.ite (measurableSet_connects a b).compl measurable_const measurable_const

theorem measurable_linearClusterMoment (u : Fin d → ℝ) (a : Lat d) :
    Measurable (linearClusterMoment u a) := by
  exact Measurable.tsum fun x => (measurable_connR a x).mul measurable_const

theorem measurable_shiftedLinearClusterMoment (u : Fin d → ℝ) (a y : Lat d) :
    Measurable (shiftedLinearClusterMoment u a y) := by
  exact Measurable.tsum fun z => (measurable_connR a z).mul measurable_const

theorem measurable_dfTermD (χ : Lat d → ℝ) (u : Fin d → ℝ) (y : Lat d) :
    Measurable (dfTermD χ u y) := by
  exact measurable_const.mul (measurable_discR y 0 |>.mul
    ((measurable_clusterVol 0).ennreal_toReal.mul
      (measurable_const.mul (measurable_shiftedLinearClusterMoment u y y))))

theorem measurable_dfTermF (χ : Lat d → ℝ) (u : Fin d → ℝ) (y : Lat d) :
    Measurable (dfTermF χ u y) := by
  exact measurable_const.mul (measurable_discR y 0 |>.mul
    ((measurable_clusterVol y).ennreal_toReal.mul
      (measurable_const.mul (measurable_linearClusterMoment u 0))))

theorem discR_comm_apply (a b : Lat d) (ω : Config (Lat d)) :
    discR a b ω = discR b a ω := by
  by_cases h : Connects ω a b
  · simp [discR, h, connects_symm h]
  · have hba : ¬Connects ω b a := fun hh => h (connects_symm hh)
    simp [discR, h, hba]

/-- Connection of `y` to `z` after reflection is connection of `0` to `y-z`. -/
theorem connR_reflConfig_apply (y z : Lat d) (ω : Config (Lat d)) :
    connR y z (reflConfig y ω) = connR 0 (reflSite y z) ω := by
  by_cases h : Connects (reflConfig y ω) y z
  · have hz : Connects ω 0 (reflSite y z) := by
      have hh : Connects (reflConfig y ω) (reflSite y 0)
          (reflSite y (reflSite y z)) := by simpa using h
      exact (connects_reflConfig_iff y ω 0 (reflSite y z)).mp hh
    unfold connR
    simp only [h, hz]
  · have hz : ¬ Connects ω 0 (reflSite y z) := by
      intro hh
      have hc : Connects (reflConfig y ω) (reflSite y 0)
          (reflSite y (reflSite y z)) :=
        (connects_reflConfig_iff y ω 0 (reflSite y z)).mpr hh
      exact h (by simpa using hc)
    unfold connR
    simp only [h, hz]

/-- The recentred linear moment is odd under reflection.  No summability hypothesis is
needed: `tsum` is reindexed by an equivalence and `tsum_neg` is unconditional. -/
theorem shiftedLinearClusterMoment_reflConfig (u : Fin d → ℝ) (y : Lat d)
    (ω : Config (Lat d)) :
    shiftedLinearClusterMoment u y y (reflConfig y ω) = -linearClusterMoment u 0 ω := by
  unfold shiftedLinearClusterMoment linearClusterMoment
  calc
    (∑' z, connR y z (reflConfig y ω) * dotR u (z - y)) =
        ∑' z, connR 0 (reflSite y z) ω * dotR u (z - y) := by
          exact tsum_congr fun z => by rw [connR_reflConfig_apply]
    _ = ∑' z, -(connR 0 (reflSite y z) ω * dotR u (reflSite y z)) := by
          refine tsum_congr fun z => ?_
          have hz : z - y = -(reflSite y z) := by simp only [reflSite_apply]; abel
          rw [hz, dotR_neg]
          ring
    _ = ∑' x, -(connR 0 x ω * dotR u x) := by
          exact Equiv.tsum_eq (reflLat y) (fun x => -(connR 0 x ω * dotR u x))
    _ = -∑' x, connR 0 x ω * dotR u x := tsum_neg

/-- On the finite-cluster domain, the two signed source terms are exchanged with a minus
sign by `reflConfig y`. -/
theorem dfTermD_reflConfig_of_ne_top (χ : Lat d → ℝ) (u : Fin d → ℝ) (y : Lat d)
    (ω : Config (Lat d)) (_h0 : clusterVol ω 0 ≠ ⊤) (_hy : clusterVol ω y ≠ ⊤) :
    dfTermD χ u y (reflConfig y ω) = -dfTermF χ u y ω := by
  have hN : discR y 0 (reflConfig y ω) = discR y 0 ω := by
    by_cases h : Connects (reflConfig y ω) y 0
    · have h0y : Connects ω 0 y := by
        have hh : Connects (reflConfig y ω) (reflSite y 0) (reflSite y y) := by
          simpa using h
        exact (connects_reflConfig_iff y ω 0 y).mp hh
      simp [discR, h, connects_symm h0y]
    · have h0y : ¬Connects ω 0 y := by
        intro hh
        have hc : Connects (reflConfig y ω) (reflSite y 0) (reflSite y y) :=
          (connects_reflConfig_iff y ω 0 y).mpr hh
        exact h (by simpa using hc)
      have hy0 : ¬Connects ω y 0 := fun hh => h0y (connects_symm hh)
      simp [discR, h, h0y, hy0]
  have hvol : clusterVol (reflConfig y ω) 0 = clusterVol ω y := by
    simpa using clusterVol_reflConfig y ω y
  unfold dfTermD dfTermF
  rw [hN, hvol, shiftedLinearClusterMoment_reflConfig]
  ring

/-! ## Expectation-level DF cancellation -/

/-- Real change of variables under a reflection-invariant law. -/
theorem integral_comp_refl_real (μ : Measure (Config (Lat d)))
    (hμ : ∀ y : Lat d, μ.map (reflConfig y) = μ) (y : Lat d)
    {F : Config (Lat d) → ℝ} (hF : AEStronglyMeasurable F μ) :
    (∫ ω, F ω ∂μ) = ∫ ω, F (reflConfig y ω) ∂μ := by
  conv_lhs => rw [← hμ y]
  exact integral_map (measurable_reflConfig y).aemeasurable (by rwa [hμ y])

/-- Reflection transfers integrability of `D` to its signed partner `F` on the finite
cluster-volume domain. -/
theorem integrable_dfTermF_of_dfTermD (μ : Measure (Config (Lat d)))
    (hμ : ∀ y : Lat d, μ.map (reflConfig y) = μ)
    (χ : Lat d → ℝ) (u : Fin d → ℝ) (y : Lat d)
    (hvol : ∀ᵐ ω ∂μ, clusterVol ω 0 ≠ ⊤ ∧ clusterVol ω y ≠ ⊤)
    (hD : Integrable (dfTermD χ u y) μ) : Integrable (dfTermF χ u y) μ := by
  have hmp : MeasurePreserving (reflConfig y) μ μ := ⟨measurable_reflConfig y, hμ y⟩
  have hcomp : Integrable (dfTermD χ u y ∘ reflConfig y) μ :=
    (hmp.integrable_comp hD.aestronglyMeasurable).2 hD
  have hneg := hcomp.neg
  change Integrable (fun ω => -dfTermD χ u y (reflConfig y ω)) μ at hneg
  refine hneg.congr ?_
  filter_upwards [hvol] with ω hω
  rw [dfTermD_reflConfig_of_ne_top χ u y ω hω.1 hω.2, neg_neg]

/-- **DF at one fixed site**, with finite-cluster and `D`-integrability inputs. -/
theorem integral_dfTermD_eq_neg_integral_dfTermF (μ : Measure (Config (Lat d)))
    (hμ : ∀ y : Lat d, μ.map (reflConfig y) = μ)
    (χ : Lat d → ℝ) (u : Fin d → ℝ) (y : Lat d)
    (hvol : ∀ᵐ ω ∂μ, clusterVol ω 0 ≠ ⊤ ∧ clusterVol ω y ≠ ⊤)
    (hD : Integrable (dfTermD χ u y) μ) :
    (∫ ω, dfTermD χ u y ω ∂μ) = -∫ ω, dfTermF χ u y ω ∂μ := by
  calc
    (∫ ω, dfTermD χ u y ω ∂μ) = ∫ ω, dfTermD χ u y (reflConfig y ω) ∂μ :=
      integral_comp_refl_real μ hμ y hD.aestronglyMeasurable
    _ = ∫ ω, -dfTermF χ u y ω ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hvol] with ω hω
          exact dfTermD_reflConfig_of_ne_top χ u y ω hω.1 hω.2
    _ = -∫ ω, dfTermF χ u y ω ∂μ := integral_neg _

/-- The signed `D + F` integrand has zero mean at each fixed site. -/
theorem integral_dfTermD_add_dfTermF_eq_zero (μ : Measure (Config (Lat d)))
    (hμ : ∀ y : Lat d, μ.map (reflConfig y) = μ)
    (χ : Lat d → ℝ) (u : Fin d → ℝ) (y : Lat d)
    (hvol : ∀ᵐ ω ∂μ, clusterVol ω 0 ≠ ⊤ ∧ clusterVol ω y ≠ ⊤)
    (hD : Integrable (dfTermD χ u y) μ) :
    (∫ ω, (dfTermD χ u y ω + dfTermF χ u y ω) ∂μ) = 0 := by
  rw [integral_add hD (integrable_dfTermF_of_dfTermD μ hμ χ u y hvol hD),
    integral_dfTermD_eq_neg_integral_dfTermF μ hμ χ u y hvol hD]
  ring

/-- Finite-set DF comparison.  The set need not be symmetric: reflection is applied
separately at each site, exactly as in the source argument. -/
theorem integral_sum_dfTermD_eq_neg_integral_sum_dfTermF (μ : Measure (Config (Lat d)))
    (hμ : ∀ y : Lat d, μ.map (reflConfig y) = μ) (B : Finset (Lat d))
    (χ : Lat d → ℝ) (u : Fin d → ℝ)
    (hvol : ∀ y ∈ B, ∀ᵐ ω ∂μ, clusterVol ω 0 ≠ ⊤ ∧ clusterVol ω y ≠ ⊤)
    (hD : ∀ y ∈ B, Integrable (dfTermD χ u y) μ) :
    (∫ ω, (∑ y ∈ B, dfTermD χ u y ω) ∂μ) = -∫ ω, (∑ y ∈ B, dfTermF χ u y ω) ∂μ := by
  have hF : ∀ y ∈ B, Integrable (dfTermF χ u y) μ := fun y hy =>
    integrable_dfTermF_of_dfTermD μ hμ χ u y (hvol y hy) (hD y hy)
  rw [integral_finsetSum B hD, integral_finsetSum B hF]
  have hterm : ∀ y ∈ B, (∫ ω, dfTermD χ u y ω ∂μ) = -∫ ω, dfTermF χ u y ω ∂μ :=
    fun y hy => integral_dfTermD_eq_neg_integral_dfTermF μ hμ χ u y (hvol y hy) (hD y hy)
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]

/-- Finite-set DF cancellation. -/
theorem integral_sum_dfTermD_add_dfTermF_eq_zero (μ : Measure (Config (Lat d)))
    (hμ : ∀ y : Lat d, μ.map (reflConfig y) = μ) (B : Finset (Lat d))
    (χ : Lat d → ℝ) (u : Fin d → ℝ)
    (hvol : ∀ y ∈ B, ∀ᵐ ω ∂μ, clusterVol ω 0 ≠ ⊤ ∧ clusterVol ω y ≠ ⊤)
    (hD : ∀ y ∈ B, Integrable (dfTermD χ u y) μ) :
    (∫ ω, ((∑ y ∈ B, dfTermD χ u y ω) + ∑ y ∈ B, dfTermF χ u y ω) ∂μ) = 0 := by
  have hF : ∀ y ∈ B, Integrable (dfTermF χ u y) μ := fun y hy =>
    integrable_dfTermF_of_dfTermD μ hμ χ u y (hvol y hy) (hD y hy)
  have hDsum : Integrable (fun ω => ∑ y ∈ B, dfTermD χ u y ω) μ :=
    integrable_finsetSum B hD
  have hFsum : Integrable (fun ω => ∑ y ∈ B, dfTermF χ u y ω) μ :=
    integrable_finsetSum B hF
  rw [integral_add hDsum hFsum,
    integral_sum_dfTermD_eq_neg_integral_sum_dfTermF μ hμ B χ u hvol hD]
  ring

/-! ## The genuine source cutoff law and its finite norm ball -/

/-- **DF at `M.cutLaw r`**, one source-ball site at a time. -/
theorem cutLaw_integral_dfTermD_eq_neg_integral_dfTermF (M : SourceModelData) (r : ℝ)
    (χ : Lat M.d → ℝ) (u : Fin M.d → ℝ) (y : Lat M.d)
    (hvol : ∀ᵐ ω ∂(M.cutLaw r), clusterVol ω 0 ≠ ⊤ ∧ clusterVol ω y ≠ ⊤)
    (hD : Integrable (dfTermD χ u y) (M.cutLaw r)) :
    (∫ ω, dfTermD χ u y ω ∂(M.cutLaw r)) = -∫ ω, dfTermF χ u y ω ∂(M.cutLaw r) :=
  integral_dfTermD_eq_neg_integral_dfTermF (M.cutLaw r)
    (fun t => cutLaw_map_reflConfig M r t) χ u y hvol hD

/-- The direct finite-ball **DF comparison** at the actual source law.  Here the ball
sites are summed explicitly and `χ = 1`; thus this is the source's
`E D = -E F`, rather than a statement about an auxiliary weight. -/
theorem cutLaw_integral_sourceBall_dfTermD_eq_neg_dfTermF (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ)
    (hvol : ∀ y ∈ (BallAverage.ball_finite M r).toFinset,
      ∀ᵐ ω ∂(M.cutLaw r), clusterVol ω 0 ≠ ⊤ ∧ clusterVol ω y ≠ ⊤)
    (hD : ∀ y ∈ (BallAverage.ball_finite M r).toFinset,
      Integrable (dfTermD (fun _ => 1) u y) (M.cutLaw r)) :
    (∫ ω, (∑ y ∈ (BallAverage.ball_finite M r).toFinset,
      dfTermD (fun _ => 1) u y ω) ∂(M.cutLaw r)) =
      -∫ ω, (∑ y ∈ (BallAverage.ball_finite M r).toFinset,
        dfTermF (fun _ => 1) u y ω) ∂(M.cutLaw r) :=
  integral_sum_dfTermD_eq_neg_integral_sum_dfTermF (M.cutLaw r)
    (fun t => cutLaw_map_reflConfig M r t) (BallAverage.ball_finite M r).toFinset
    (fun _ => 1) u hvol hD

/-- The same source-ball comparison in zero-defect form. -/
theorem cutLaw_integral_sourceBall_dfTermD_add_dfTermF_eq_zero (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ)
    (hvol : ∀ y ∈ (BallAverage.ball_finite M r).toFinset,
      ∀ᵐ ω ∂(M.cutLaw r), clusterVol ω 0 ≠ ⊤ ∧ clusterVol ω y ≠ ⊤)
    (hD : ∀ y ∈ (BallAverage.ball_finite M r).toFinset,
      Integrable (dfTermD (fun _ => 1) u y) (M.cutLaw r)) :
    (∫ ω, ((∑ y ∈ (BallAverage.ball_finite M r).toFinset,
      dfTermD (fun _ => 1) u y ω) + ∑ y ∈ (BallAverage.ball_finite M r).toFinset,
        dfTermF (fun _ => 1) u y ω) ∂(M.cutLaw r)) = 0 :=
  integral_sum_dfTermD_add_dfTermF_eq_zero (M.cutLaw r)
    (fun t => cutLaw_map_reflConfig M r t) (BallAverage.ball_finite M r).toFinset
    (fun _ => 1) u hvol hD

/-! ## The independent-product parts of the two cross remainders -/

/-- An unconditionally odd `tsum` over the lattice vanishes.  Reindexing is by the
point reflection at the origin, so no summability or finite-cluster premise is needed. -/
theorem tsum_eq_zero_of_odd {f : Lat d → ℝ} (hf : ∀ x, f (-x) = -f x) :
    (∑' x, f x) = 0 := by
  have hre : (∑' x, f (reflSite 0 x)) = ∑' x, f x :=
    Equiv.tsum_eq (reflLat 0) f
  have hodd : (∑' x, f (reflSite 0 x)) = ∑' x, -f x := by
    refine tsum_congr fun x => ?_
    simpa only [reflSite_apply, zero_sub] using hf x
  have hsum : (∑' x, f x) = -∑' x, f x := by
    calc
      (∑' x, f x) = ∑' x, f (reflSite 0 x) := hre.symm
      _ = ∑' x, -f x := hodd
      _ = -∑' x, f x := tsum_neg
  linarith

/-- The actual cutoff two-point function is even in its root-relative displacement. -/
theorem cutTwoPoint_origin_neg (M : SourceModelData) (r : ℝ) (x : Lat M.d) :
    M.cutTwoPoint r 0 (-x) = M.cutTwoPoint r 0 x := by
  calc
    M.cutTwoPoint r 0 (-x) = M.cutTwoPoint r x 0 := by
      symm
      simpa using M.cutTwoPoint_eq_sub r x 0
    _ = M.cutTwoPoint r 0 x := M.cutTwoPoint_comm r x 0

/-- The signed first moment weighted by the actual root-based two-point function is zero. -/
theorem tsum_cutTwoPoint_origin_dot_eq_zero (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) : (∑' x, M.cutTwoPoint r 0 x * dotR u x) = 0 := by
  apply tsum_eq_zero_of_odd
  intro x
  rw [cutTwoPoint_origin_neg, dotR_neg]
  ring

/-- The recentred signed first moment around any root is zero. -/
theorem tsum_cutTwoPoint_rooted_dot_sub_eq_zero (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) (y : Lat M.d) :
    (∑' z, M.cutTwoPoint r y z * dotR u (z - y)) = 0 := by
  calc
    (∑' z, M.cutTwoPoint r y z * dotR u (z - y)) =
        ∑' x, M.cutTwoPoint r y (x + y) * dotR u ((x + y) - y) :=
      (Equiv.tsum_eq (Equiv.addRight y)
        (fun z => M.cutTwoPoint r y z * dotR u (z - y))).symm
    _ = ∑' x, M.cutTwoPoint r 0 x * dotR u x := by
      refine tsum_congr fun x => ?_
      rw [M.cutTwoPoint_eq_sub]
      have hxy : x + y - y = x := by abel
      rw [hxy]
    _ = 0 := tsum_cutTwoPoint_origin_dot_eq_zero M r u

/-- The independent-product part of the source's `T3` cross remainder. -/
noncomputable def independentT3 (M : SourceModelData) (r : ℝ) (u : Fin M.d → ℝ)
    (y : Lat M.d) : ℝ :=
  ∑' x, ∑' z, (M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
    (dotR u x * dotR u (z - y))

/-- The independent-product part of the source's `T4` cross remainder. -/
noncomputable def independentT4 (M : SourceModelData) (r : ℝ) (u : Fin M.d → ℝ)
    (y : Lat M.d) : ℝ :=
  ∑' x, ∑' z, (M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
    (dotR u x * dotR u y)

/-- **The `T3` independent-product term is exactly zero at the genuine cutoff law.** -/
theorem independentT3_eq_zero (M : SourceModelData) (r : ℝ) (u : Fin M.d → ℝ)
    (y : Lat M.d) : independentT3 M r u y = 0 := by
  unfold independentT3
  have hinner : ∀ x : Lat M.d,
      (∑' z, (M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
        (dotR u x * dotR u (z - y))) = 0 := by
    intro x
    calc
      (∑' z, (M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
          (dotR u x * dotR u (z - y))) =
          ∑' z, (M.cutTwoPoint r 0 x * dotR u x) *
            (M.cutTwoPoint r y z * dotR u (z - y)) := by
              exact tsum_congr fun z => by ring
      _ = (M.cutTwoPoint r 0 x * dotR u x) *
          (∑' z, M.cutTwoPoint r y z * dotR u (z - y)) := tsum_mul_left
      _ = 0 := by rw [tsum_cutTwoPoint_rooted_dot_sub_eq_zero, mul_zero]
  simp only [hinner, tsum_zero]

/-- **The `T4` independent-product term is exactly zero at the genuine cutoff law.**
The outer, rather than inner, sum is odd here; no double-sum interchange is needed. -/
theorem independentT4_eq_zero (M : SourceModelData) (r : ℝ) (u : Fin M.d → ℝ)
    (y : Lat M.d) : independentT4 M r u y = 0 := by
  unfold independentT4
  apply tsum_eq_zero_of_odd
  intro x
  calc
    (∑' z, (M.cutTwoPoint r 0 (-x) * M.cutTwoPoint r y z) *
        (dotR u (-x) * dotR u y)) =
        ∑' z, -((M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
          (dotR u x * dotR u y)) := by
            refine tsum_congr fun z => ?_
            rw [cutTwoPoint_origin_neg, dotR_neg]
            ring
    _ = -∑' z, (M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
        (dotR u x * dotR u y) := tsum_neg

end PercLib.CriticalLRP.I58FluxTransport

