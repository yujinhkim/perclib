module

public import PercLib.CriticalLRP.Analysis.I31.Basic
public import PercLib.CriticalLRP.Analysis.VolumeTailAllN
public import PercLib.CriticalLRP.Analysis.Cutoff.Translation
public import PercLib.CriticalLRP.Analysis.Cutoff.Monotone
public import PercLib.CriticalLRP.Orchestration.SourceModelRowSum
public import PercLib.CriticalLRP.Analysis.Polygon.NearBall
public import PercLib.CriticalLRP.Analysis.ClusterVolumeTail.I17
public import PercLib.CriticalLRP.Analysis.VolumeTailLatticePositivity

/-!
# Proposition I.3.1: volume-tail comparisons

This module proves the infinite-lattice restored-degree bound and both printed
conditional tail comparisons at the actual source model, in natural and
real-threshold forms. Infinite clusters remain in the tail events.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology BigOperators ENNReal NNReal

noncomputable section

namespace PercLib.CriticalLRP.Analysis.I31

open PercLib.CriticalLRP

/-- Translation preserves the ghost-avoidance weight of a lattice cluster. -/
theorem ghostMass_shiftConfig {d : ℕ} (h : NNReal) (a : Fin d → ℤ)
    (ω : Config (Fin d → ℤ)) (v : Fin d → ℤ) :
    ghostMass h (shiftConfig a ω) (v + a) = ghostMass h ω v := by
  unfold ghostMass
  rw [cluster_shiftConfig]
  let e : cluster ω v ≃ ((fun u : Fin d → ℤ => u + a) '' cluster ω v) :=
    Equiv.Set.image (fun u : Fin d → ℤ => u + a) (cluster ω v)
      (fun _ _ hxy => add_right_cancel hxy)
  exact (Equiv.tprod_eq e (fun _ => ghostW h)).symm

/-- Ghost-hit probabilities are invariant under a symmetry of the edge law. -/
theorem ghostHits_shift {d : ℕ} (π : Sym2 (Fin d → ℤ) → unitInterval)
    (hπ : ∀ (a : Fin d → ℤ) (e : Sym2 (Fin d → ℤ)),
      π (Sym2.map (fun x => x + a) e) = π e)
    (h : NNReal) (a v : Fin d → ℤ) :
    ghostHits π h (v + a) = ghostHits π h v := by
  rw [ghostHits_eq_lintegral, ghostHits_eq_lintegral]
  have hmeas : Measurable (fun ω : Config (Fin d → ℤ) =>
      1 - ghostMass h ω (v + a)) :=
    measurable_const.sub (measurable_ghostMass h (v + a))
  have hlin := lintegral_map hmeas (measurable_shiftConfig a)
      (μ := edgeMeasure π)
  rw [edgeMeasure_shift_invariant π hπ a] at hlin
  calc
    (∫⁻ ω, (1 - ghostMass h ω (v + a)) ∂edgeMeasure π) =
        ∫⁻ ω, (1 - ghostMass h (shiftConfig a ω) (v + a)) ∂edgeMeasure π := hlin
    _ = ∫⁻ ω, (1 - ghostMass h ω v) ∂edgeMeasure π :=
      lintegral_congr fun ω => by rw [ghostMass_shiftConfig]

/-- Every vertex has the same ghost-hit probability as the origin. -/
theorem ghostHits_eq_origin {d : ℕ} (π : Sym2 (Fin d → ℤ) → unitInterval)
    (hπ : ∀ (a : Fin d → ℤ) (e : Sym2 (Fin d → ℤ)),
      π (Sym2.map (fun x => x + a) e) = π e)
    (h : NNReal) (y : Fin d → ℤ) :
    ghostHits π h y = ghostHits π h 0 := by
  simpa using ghostHits_shift π hπ h y 0

/-- The root-maximality restoration premise is automatic on a transitive
lattice: in fact the two ghost-hit probabilities are equal. -/
theorem ghostHits_le_origin {d : ℕ} (π : Sym2 (Fin d → ℤ) → unitInterval)
    (hπ : ∀ (a : Fin d → ℤ) (e : Sym2 (Fin d → ℤ)),
      π (Sym2.map (fun x => x + a) e) = π e)
    (h : NNReal) (y : Fin d → ℤ) :
    ghostHits π h y ≤ ghostHits π h 0 :=
  le_of_eq (ghostHits_eq_origin π hπ h y)

end PercLib.CriticalLRP.Analysis.I31

#print axioms PercLib.CriticalLRP.Analysis.I31.ghostMass_shiftConfig
#print axioms PercLib.CriticalLRP.Analysis.I31.ghostHits_shift
#print axioms PercLib.CriticalLRP.Analysis.I31.ghostHits_eq_origin
#print axioms PercLib.CriticalLRP.Analysis.I31.ghostHits_le_origin

namespace PercLib.CriticalLRP.Analysis.I31

open PercLib.CriticalLRP

/-- The conditional fresh-edge probability in the exponential long-range
coupling is at most the intensity times the kernel increment. -/
theorem shiftProb_bernoulliEdgeProb_le {V : Type*} [Countable V]
    {J K : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e)
    (β : NNReal) (hJK : ∀ e, K e ≤ J e) (e : Sym2 V) :
    (shiftProb (bernoulliEdgeProb J hJ β) (bernoulliEdgeProb K hK β) e : ℝ) ≤
      (β : ℝ) * (J e - K e) := by
  have hβ : (0 : ℝ) ≤ (β : ℝ) := β.2
  have hmul : (β : ℝ) * K e ≤ (β : ℝ) * J e :=
    mul_le_mul_of_nonneg_left (hJK e) hβ
  have hρπ : bernoulliEdgeProb K hK β e ≤ bernoulliEdgeProb J hJ β e := by
    rw [← Subtype.coe_le_coe, bernoulliEdgeProb_coe, bernoulliEdgeProb_coe]
    have hexp : Real.exp (-((β : ℝ) * J e)) ≤ Real.exp (-((β : ℝ) * K e)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hρlt : ((bernoulliEdgeProb K hK β e : unitInterval) : ℝ) < 1 := by
    rw [bernoulliEdgeProb_coe]
    have hexp : 0 < Real.exp (-((β : ℝ) * K e)) := Real.exp_pos _
    linarith
  have hrealρπ : ((bernoulliEdgeProb K hK β e : unitInterval) : ℝ) ≤
      ((bernoulliEdgeProb J hJ β e : unitInterval) : ℝ) := by
    exact_mod_cast hρπ
  have hq0 : 0 ≤ (((bernoulliEdgeProb J hJ β e : unitInterval) : ℝ) -
      ((bernoulliEdgeProb K hK β e : unitInterval) : ℝ)) /
      (1 - ((bernoulliEdgeProb K hK β e : unitInterval) : ℝ)) :=
    div_nonneg (sub_nonneg.mpr hrealρπ) (by linarith)
  have hq1 : (((bernoulliEdgeProb J hJ β e : unitInterval) : ℝ) -
      ((bernoulliEdgeProb K hK β e : unitInterval) : ℝ)) /
      (1 - ((bernoulliEdgeProb K hK β e : unitInterval) : ℝ)) ≤ 1 := by
    apply (div_le_one (by linarith)).2
    have hπle : ((bernoulliEdgeProb J hJ β e : unitInterval) : ℝ) ≤ 1 :=
      (bernoulliEdgeProb J hJ β e).2.2
    linarith
  rw [shiftProb_val, max_eq_right hq0, min_eq_right hq1,
    bernoulliEdgeProb_coe, bernoulliEdgeProb_coe]
  have hratio : ((1 - Real.exp (-((β : ℝ) * J e))) -
      (1 - Real.exp (-((β : ℝ) * K e)))) /
        (1 - (1 - Real.exp (-((β : ℝ) * K e)))) =
      1 - Real.exp (-((β : ℝ) * (J e - K e))) := by
    rw [show 1 - (1 - Real.exp (-((β : ℝ) * K e))) =
      Real.exp (-((β : ℝ) * K e)) by ring]
    apply (div_eq_iff (Real.exp_ne_zero _)).2
    have hexp : Real.exp (-((β : ℝ) * (J e - K e))) *
        Real.exp (-((β : ℝ) * K e)) = Real.exp (-((β : ℝ) * J e)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    nlinarith
  rw [hratio]
  have hone := Real.add_one_le_exp (-((β : ℝ) * (J e - K e)))
  linarith

end PercLib.CriticalLRP.Analysis.I31

#print axioms PercLib.CriticalLRP.Analysis.I31.shiftProb_bernoulliEdgeProb_le

namespace PercLib.CriticalLRP.Analysis.I31

open PercLib.CriticalLRP PercLib.CriticalLRP.Orchestration
open CriticalLRPConv

/-- The near majorant is nonnegative when its coefficient is. -/
theorem restorationNear_nonneg (M : SourceModelData) {A r : ℝ}
    (hA : 0 ≤ A) (hr : 0 ≤ r) (z : M.V) :
    0 ≤ restorationNear M A r z := by
  classical
  by_cases hz : z ∈ M.ball r
  · simp [restorationNear, hz, mul_nonneg hA (Real.rpow_nonneg hr _)]
  · simp [restorationNear, hz]

/-- The far majorant is nonnegative when its coefficient is. -/
theorem restorationFar_nonneg (M : SourceModelData) {D : ℝ}
    (hD : 0 ≤ D) (r : ℝ) (z : M.V) :
    0 ≤ restorationFar M D r z := by
  classical
  by_cases hz : r < M.S.ρ (toVec z)
  · simp [restorationFar, hz, mul_nonneg hD (Wt_nonneg (src_nonneg M.S _))]
  · simp [restorationFar, hz]

/-- Nonnegativity of the sum of the two majorants. -/
theorem restorationMajorant_nonneg (M : SourceModelData) {A D r : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hr : 0 ≤ r) (z : M.V) :
    0 ≤ restorationMajorant M A D r z :=
  add_nonneg (restorationNear_nonneg M hA hr z) (restorationFar_nonneg M hD r z)

/-- The source-radius weight is summable over the whole lattice. -/
theorem summable_sourceWt (M : SourceModelData) :
    Summable (fun z : M.V => Wt ((M.d : ℝ) + M.α) 0 (M.S.ρ (toVec z))) := by
  have hd : 0 < M.d := Nat.lt_of_lt_of_le Nat.zero_lt_one M.hd
  have hbase : Summable (fun z : M.V =>
      Wt ((M.d : ℝ) + M.α) 0 (FiniteVolume.linfNorm z : ℝ)) :=
    summable_Wt_of_lt hd (by linarith [M.hα]) (le_refl 0)
  apply Summable.of_nonneg_of_le
    (fun z => Wt_nonneg (src_nonneg M.S (toVec z)))
    (fun z => Wt_srcNorm_le M.S M.hd
      (add_nonneg (Nat.cast_nonneg _) M.hα.le) (le_refl 0) z)
  exact hbase.mul_left _

/-- The finite-source-ball majorant is summable. -/
theorem summable_restorationNear (M : SourceModelData) (A r : ℝ) :
    Summable (restorationNear M A r) := by
  rw [restorationNear, ← summable_subtype_iff_indicator]
  exact (M.finite_ball r).summable _

/-- The source-norm tail majorant is summable on the infinite lattice. -/
theorem summable_restorationFar (M : SourceModelData) (D r : ℝ) :
    Summable (restorationFar M D r) := by
  rw [restorationFar, ← summable_subtype_iff_indicator]
  exact ((summable_sourceWt M).mul_left D).subtype _

/-- The combined majorant is summable. -/
theorem summable_restorationMajorant (M : SourceModelData) (A D r : ℝ) :
    Summable (restorationMajorant M A D r) := by
  exact (summable_restorationNear M A r).add (summable_restorationFar M D r)

/-- Evaluate the near majorant as a finite sum. -/
theorem tsum_restorationNear (M : SourceModelData) (A r : ℝ) :
    (∑' z, restorationNear M A r z) =
      (M.ball r).ncard * (A * r ^ (-(M.d : ℝ) - M.α)) := by
  classical
  rw [restorationNear, ← tsum_subtype]
  let _ := (M.finite_ball r).fintype
  simp [tsum_fintype, nsmul_eq_mul]

/-- The near term costs a constant times `r^(-α)`, uniformly for `r ≥ 1`. -/
theorem tsum_restorationNear_le (M : SourceModelData) {A Kn r : ℝ}
    (hA : 0 ≤ A) (hr : 1 ≤ r)
    (hcard : ((M.ball r).ncard : ℝ) ≤ Kn * r ^ (M.d : ℝ)) :
    (∑' z, restorationNear M A r z) ≤ (Kn * A) * r ^ (-M.α) := by
  have hrpos : 0 < r := one_pos.trans_le hr
  rw [tsum_restorationNear]
  have hpow : r ^ (M.d : ℝ) * r ^ (-(M.d : ℝ) - M.α) = r ^ (-M.α) := by
    rw [← Real.rpow_add hrpos]
    congr 1
    ring
  calc
    (M.ball r).ncard * (A * r ^ (-(M.d : ℝ) - M.α)) ≤
        (Kn * r ^ (M.d : ℝ)) * (A * r ^ (-(M.d : ℝ) - M.α)) :=
      mul_le_mul_of_nonneg_right hcard
        (mul_nonneg hA (Real.rpow_nonneg hrpos.le _))
    _ = (Kn * A) * (r ^ (M.d : ℝ) * r ^ (-(M.d : ℝ) - M.α)) := by ring
    _ = (Kn * A) * r ^ (-M.α) := by rw [hpow]

/-- A negative power at radius at least one is dominated by the shifted
weight used in the lattice tail estimate. -/
theorem rpow_neg_le_two_mul_Wt {p s : ℝ} (hp : 0 ≤ p) (hs : 1 ≤ s) :
    s ^ (-p) ≤ (2 : ℝ) ^ p * Wt p 0 s := by
  have hspos : 0 < s := one_pos.trans_le hs
  have hle : 1 + s ≤ 2 * s := by linarith
  have hpow : (2 * s) ^ (-p) ≤ (1 + s) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hle (neg_nonpos.mpr hp)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hspos.le] at hpow
  have htwo : (2 : ℝ) ^ p * (2 : ℝ) ^ (-p) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  calc
    s ^ (-p) = ((2 : ℝ) ^ p * (2 : ℝ) ^ (-p)) * s ^ (-p) := by rw [htwo, one_mul]
    _ = (2 : ℝ) ^ p * ((2 : ℝ) ^ (-p) * s ^ (-p)) := by ring
    _ ≤ (2 : ℝ) ^ p * (1 + s) ^ (-p) :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ p * Wt p 0 s := by simp [Wt]

end PercLib.CriticalLRP.Analysis.I31

#print axioms PercLib.CriticalLRP.Analysis.I31.summable_sourceWt
#print axioms PercLib.CriticalLRP.Analysis.I31.tsum_restorationNear_le
#print axioms PercLib.CriticalLRP.Analysis.I31.rpow_neg_le_two_mul_Wt

namespace PercLib.CriticalLRP.Analysis.I31

open PercLib.CriticalLRP PercLib.CriticalLRP.Orchestration
open CriticalLRPConv

/-- There is a model-dependent constant for which the whole far-tail sum is
bounded by `r^(-α)` at every `r ≥ 1`. -/
theorem exists_restorationFar_bound (M : SourceModelData) {D : ℝ} (hD : 0 ≤ D) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r : ℝ, 1 ≤ r →
      (∑' z, restorationFar M D r z) ≤ (D * L) * r ^ (-M.α) := by
  let L : ℝ := srcLowerUnit M.S ^ (-((M.d : ℝ) + M.α)) *
    tailShellConst M.d M.α * srcUpperConst M.S ^ M.α
  have hlow : 0 ≤ srcLowerUnit M.S ^ (-((M.d : ℝ) + M.α)) :=
    Real.rpow_nonneg (srcLowerUnit_pos M.S M.hd).le _
  have htailpos : 0 < tailShellConst M.d M.α := tailShellConst_pos M.hd M.hα
  have hup : 0 ≤ srcUpperConst M.S ^ M.α :=
    Real.rpow_nonneg (srcUpperConst_pos M.S).le _
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg hlow htailpos.le) hup
  refine ⟨L, hL, fun r hr => ?_⟩
  have hrpos : 0 < r := one_pos.trans_le hr
  have hWr : Wt M.α 0 r ≤ r ^ (-M.α) := by
    simp only [Wt, neg_zero, Real.rpow_zero, mul_one]
    exact Real.rpow_le_rpow_of_nonpos hrpos (by linarith) (neg_nonpos.mpr M.hα.le)
  have hWU : Wt M.α 0 (r / srcUpperConst M.S) ≤
      srcUpperConst M.S ^ M.α * Wt M.α 0 r := by
    have h := Wt_div_srcUpper_le M.S (e := M.α) (c := 0) (S₀ := r)
      M.hα.le (le_refl 0) hrpos.le
    simpa only [Real.rpow_zero, mul_one] using h
  have hTail := tsum_Wt_tail_le_srcNorm M.S M.hd M.hα (le_refl 0) hrpos.le
  simp only [Real.rpow_zero, mul_one] at hTail
  have hmain : (∑' z : {z : M.V // r < M.S.ρ (toVec z)},
        Wt ((M.d : ℝ) + M.α) 0 (M.S.ρ (toVec (z : M.V)))) ≤ L * r ^ (-M.α) := by
    calc
      (∑' z : {z : M.V // r < M.S.ρ (toVec z)},
          Wt ((M.d : ℝ) + M.α) 0 (M.S.ρ (toVec (z : M.V)))) ≤
          srcLowerUnit M.S ^ (-((M.d : ℝ) + M.α)) *
            (tailShellConst M.d M.α * Wt M.α 0 (r / srcUpperConst M.S)) := hTail
      _ ≤ srcLowerUnit M.S ^ (-((M.d : ℝ) + M.α)) *
            (tailShellConst M.d M.α * (srcUpperConst M.S ^ M.α * Wt M.α 0 r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWU htailpos.le) hlow
      _ ≤ srcLowerUnit M.S ^ (-((M.d : ℝ) + M.α)) *
            (tailShellConst M.d M.α * (srcUpperConst M.S ^ M.α * r ^ (-M.α))) := by
        apply mul_le_mul_of_nonneg_left _ hlow
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hWr hup) htailpos.le
      _ = L * r ^ (-M.α) := by dsimp [L]; ring
  calc
    (∑' z, restorationFar M D r z) =
        D * ∑' z : {z : M.V // r < M.S.ρ (toVec z)},
          Wt ((M.d : ℝ) + M.α) 0 (M.S.ρ (toVec (z : M.V))) := by
      rw [restorationFar, ← tsum_subtype, tsum_mul_left]
      rfl
    _ ≤ D * (L * r ^ (-M.α)) := mul_le_mul_of_nonneg_left hmain hD
    _ = (D * L) * r ^ (-M.α) := by ring

end PercLib.CriticalLRP.Analysis.I31

#print axioms PercLib.CriticalLRP.Analysis.I31.exists_restorationFar_bound

namespace PercLib.CriticalLRP.Analysis.I31

open PercLib.CriticalLRP PercLib.CriticalLRP.Orchestration
open CriticalLRPConv

/-- The actual conditional fresh-edge probability is dominated by the split
near/far majorant at the source-model critical intensity. -/
theorem shiftProb_source_le_restorationMajorant (M : SourceModelData)
    {Ck : ℝ} (hCk : 0 ≤ Ck)
    (hK : ∀ s : ℝ, 1 ≤ s → M.K s ≤ Ck * s ^ (-(M.d : ℝ) - M.α))
    (r : ℝ) (hr : 1 ≤ r) (x y : M.V) :
    (shiftProb
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
      (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)
      (s(x, y)) : ℝ) ≤
      restorationMajorant M ((M.betaCrit : ℝ) * Ck)
        ((M.betaCrit : ℝ) * Ck * (2 : ℝ) ^ ((M.d : ℝ) + M.α)) r (x - y) := by
  have hA : 0 ≤ (M.betaCrit : ℝ) * Ck := mul_nonneg M.betaCrit.2 hCk
  have hD : 0 ≤ (M.betaCrit : ℝ) * Ck * (2 : ℝ) ^ ((M.d : ℝ) + M.α) :=
    mul_nonneg hA (Real.rpow_nonneg (by norm_num) _)
  have hq := shiftProb_bernoulliEdgeProb_le M.kernel_nonneg (M.cutKernel_nonneg r)
    M.betaCrit (fun e => M.cutKernel_le_uncut r e) s(x, y)
  change _ ≤ (M.betaCrit : ℝ) *
    ((if x = y then 0 else M.K (M.S.dist x y)) -
      (if x = y then 0 else FiniteVolume.cutoffProfile M.K r (M.S.dist x y))) at hq
  by_cases hxy : x = y
  · subst y
    have hq0 : (shiftProb
        (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
        (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)
        (s(x, x)) : ℝ) ≤ 0 := by simpa using hq
    exact hq0.trans (restorationMajorant_nonneg M hA hD (by linarith) (x - x))
  rw [ite_eq_right hxy, ite_eq_right hxy] at hq
  by_cases hsr : M.S.dist x y ≤ r
  · have hnear : x - y ∈ M.ball r := by
      change M.S.ρ (toVec (x - y)) ≤ r
      exact hsr
    have hnotfar : ¬r < M.S.ρ (toVec (x - y)) := not_lt_of_ge hsr
    calc
      (shiftProb
        (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
        (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)
        (s(x, y)) : ℝ) ≤
          (M.betaCrit : ℝ) *
            (M.K (M.S.dist x y) - FiniteVolume.cutoffProfile M.K r (M.S.dist x y)) := hq
      _ = (M.betaCrit : ℝ) * M.K r := by
        rw [FiniteVolume.cutoffProfile_of_le hsr]
        ring
      _ ≤ (M.betaCrit : ℝ) * (Ck * r ^ (-(M.d : ℝ) - M.α)) :=
        mul_le_mul_of_nonneg_left (hK r hr) M.betaCrit.2
      _ = (M.betaCrit : ℝ) * Ck * r ^ (-(M.d : ℝ) - M.α) := by ring
      _ = restorationMajorant M ((M.betaCrit : ℝ) * Ck)
          ((M.betaCrit : ℝ) * Ck * (2 : ℝ) ^ ((M.d : ℝ) + M.α)) r (x - y) := by
        simp [restorationMajorant, restorationNear, restorationFar, hnear, hnotfar]
  · have hrlt : r < M.S.dist x y := lt_of_not_ge hsr
    have hnotnear : x - y ∉ M.ball r := by
      change ¬M.S.ρ (toVec (x - y)) ≤ r
      exact not_le_of_gt hrlt
    have hfar : r < M.S.ρ (toVec (x - y)) := hrlt
    have hdist1 : 1 ≤ M.S.dist x y := hr.trans hrlt.le
    have hwt := rpow_neg_le_two_mul_Wt
      (p := (M.d : ℝ) + M.α) (s := M.S.dist x y)
      (add_nonneg (Nat.cast_nonneg _) M.hα.le) hdist1
    calc
      (shiftProb
        (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
        (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)
        (s(x, y)) : ℝ) ≤
          (M.betaCrit : ℝ) *
            (M.K (M.S.dist x y) - FiniteVolume.cutoffProfile M.K r (M.S.dist x y)) := hq
      _ = (M.betaCrit : ℝ) * M.K (M.S.dist x y) := by
        rw [FiniteVolume.cutoffProfile_of_lt hrlt, sub_zero]
      _ ≤ (M.betaCrit : ℝ) * (Ck * M.S.dist x y ^ (-(M.d : ℝ) - M.α)) :=
        mul_le_mul_of_nonneg_left (hK _ hdist1) M.betaCrit.2
      _ = ((M.betaCrit : ℝ) * Ck) * M.S.dist x y ^ (-((M.d : ℝ) + M.α)) := by
        rw [show -(M.d : ℝ) - M.α = -((M.d : ℝ) + M.α) by ring]
        ring
      _ ≤ ((M.betaCrit : ℝ) * Ck) *
          ((2 : ℝ) ^ ((M.d : ℝ) + M.α) *
            Wt ((M.d : ℝ) + M.α) 0 (M.S.dist x y)) :=
        mul_le_mul_of_nonneg_left hwt hA
      _ = ((M.betaCrit : ℝ) * Ck * (2 : ℝ) ^ ((M.d : ℝ) + M.α)) *
          Wt ((M.d : ℝ) + M.α) 0 (M.S.dist x y) := by ring
      _ = restorationMajorant M ((M.betaCrit : ℝ) * Ck)
          ((M.betaCrit : ℝ) * Ck * (2 : ℝ) ^ ((M.d : ℝ) + M.α)) r (x - y) := by
        simp [restorationMajorant, restorationNear, restorationFar, hnotnear, hfar,
          SourceNormData.dist]

end PercLib.CriticalLRP.Analysis.I31

#print axioms PercLib.CriticalLRP.Analysis.I31.shiftProb_source_le_restorationMajorant

namespace PercLib.CriticalLRP.Analysis.I31

open PercLib.CriticalLRP PercLib.CriticalLRP.Orchestration
open CriticalLRPConv

/-- The restored degree of the actual source-model cutoff law is uniformly
`O(r^(-α))` at every vertex and every `r ≥ 1`. -/
theorem exists_source_restoredDegree (M : SourceModelData) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ x : M.V,
      (∑' y : M.V, ENNReal.ofReal ((shiftProb
        (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
        (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)
        (s(x, y)) : unitInterval) : ℝ)) ≤ ENNReal.ofReal (C * r ^ (-M.α)) := by
  obtain ⟨Ck, hCk, hK0⟩ := M.exists_rpow_bound
  obtain ⟨Kn, hKn, hcard⟩ := I418C.NearBall.exists_card_const M
  have hK : ∀ s : ℝ, 1 ≤ s → M.K s ≤ Ck * s ^ (-(M.d : ℝ) - M.α) := by
    intro s hs
    have h := hK0 s ((srcLowerUnit_le_one M.S).trans hs)
    simpa only [show -(M.d : ℝ) - M.α = -((M.d : ℝ) + M.α) by ring] using h
  let A : ℝ := (M.betaCrit : ℝ) * Ck
  let D : ℝ := (M.betaCrit : ℝ) * Ck * (2 : ℝ) ^ ((M.d : ℝ) + M.α)
  have hA : 0 ≤ A := mul_nonneg M.betaCrit.2 hCk.le
  have hD : 0 ≤ D := mul_nonneg hA (Real.rpow_nonneg (by norm_num) _)
  obtain ⟨L, hL, hFar⟩ := exists_restorationFar_bound M hD
  let C : ℝ := Kn * A + D * L + 1
  have hC : 0 < C := by
    have hnonneg : 0 ≤ Kn * A + D * L :=
      add_nonneg (mul_nonneg hKn.le hA) (mul_nonneg hD hL)
    dsimp [C]
    linarith
  refine ⟨C, hC, fun r hr x => ?_⟩
  have hrpos : 0 < r := one_pos.trans_le hr
  have hreal : (∑' z, restorationMajorant M A D r z) ≤ C * r ^ (-M.α) := by
    simp only [restorationMajorant]
    rw [Summable.tsum_add (summable_restorationNear M A r)
      (summable_restorationFar M D r)]
    calc
      (∑' z, restorationNear M A r z) + (∑' z, restorationFar M D r z) ≤
          (Kn * A) * r ^ (-M.α) + (D * L) * r ^ (-M.α) :=
        add_le_add (tsum_restorationNear_le M hA hr (hcard r hr)) (hFar r hr)
      _ = (Kn * A + D * L) * r ^ (-M.α) := by ring
      _ ≤ C * r ^ (-M.α) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hrpos.le _)
        dsimp [C]
        linarith
  calc
    (∑' y : M.V, ENNReal.ofReal ((shiftProb
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
      (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)
      (s(x, y)) : unitInterval) : ℝ)) =
        ∑' z : M.V, ENNReal.ofReal ((shiftProb
          (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
          (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)
          (s(x, x - z)) : unitInterval) : ℝ) := by
      exact (Equiv.tsum_eq (Equiv.subLeft x) (fun y : M.V => ENNReal.ofReal
        ((shiftProb (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
          (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)
          (s(x, y)) : unitInterval) : ℝ))).symm
    _ ≤ ∑' z : M.V, ENNReal.ofReal (restorationMajorant M A D r z) := by
      apply ENNReal.tsum_le_tsum
      intro z
      apply ENNReal.ofReal_le_ofReal
      have hp := shiftProb_source_le_restorationMajorant M hCk.le hK r hr x (x - z)
      simpa only [A, D, sub_sub_cancel] using hp
    _ = ENNReal.ofReal (∑' z, restorationMajorant M A D r z) := by
      symm
      exact ENNReal.ofReal_tsum_of_nonneg
        (restorationMajorant_nonneg M hA hD hrpos.le)
        (summable_restorationMajorant M A D r)
    _ ≤ ENNReal.ofReal (C * r ^ (-M.α)) := ENNReal.ofReal_le_ofReal hreal

end PercLib.CriticalLRP.Analysis.I31

#print axioms PercLib.CriticalLRP.Analysis.I31.exists_source_restoredDegree

namespace PercLib.CriticalLRP.Analysis.I31

open PercLib.CriticalLRP

/-- The direct extended-cardinality tail agrees with the real volume-law tail
on an almost-surely finite law. -/
theorem volumeLaw_tail_toReal_eq_configTail {V : Type*} [Countable V]
    (π : Sym2 V → unitInterval) (o : V)
    (hfin : ∀ᵐ ω ∂edgeMeasure π, clusterVol ω o ≠ ⊤) (n : ℝ) :
    (volumeLaw π o (Ici n)).toReal =
      (edgeMeasure π {ω | ENNReal.ofReal n ≤ clusterVol ω o}).toReal := by
  rw [volumeLaw_tail_eq_tailEvent]
  congr 1
  apply measure_congr
  filter_upwards [hfin] with ω hω
  apply propext
  exact (ENNReal.ofReal_le_iff_le_toReal hω).symm

/-- Monotonicity of the direct cluster-volume tail, including every
infinite-cluster configuration. -/
theorem configTail_mono {V : Type*} [Countable V]
    {π ρ : Sym2 V → unitInterval} (hρπ : ∀ e, ρ e ≤ π e) (o : V) (n : ℝ) :
    (edgeMeasure ρ {ω | ENNReal.ofReal n ≤ clusterVol ω o}).toReal ≤
      (edgeMeasure π {ω | ENNReal.ofReal n ≤ clusterVol ω o}).toReal := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply edgeMeasure_mono_of_le hρπ (measurable_clusterVol o measurableSet_Ici)
  intro ω ω' hsub hmem
  exact hmem.trans (clusterVol_mono hsub o)

/-- The real restoration inequality on ghost-hit probabilities.  Unlike the
volume-law wrapper, this needs finiteness only at the cutoff law. -/
theorem ghostHits_le_add_of_degree_real {V : Type*} [Countable V]
    (π ρ : Sym2 V → unitInterval) (hρπ : ∀ e, ρ e ≤ π e) (o : V)
    {h : NNReal} (hh : 0 < h) {r C α : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (_hα : 0 ≤ α)
    (hfinρ : ∀ᵐ ω ∂edgeMeasure ρ, clusterVol ω o ≠ ⊤)
    (hintρ : Integrable (fun ω : Config V =>
      (clusterVol ω o).toReal * Real.exp (-(h : ℝ) * (clusterVol ω o).toReal))
      (edgeMeasure ρ))
    (hD : ∀ x : V, (∑' y : V, ENNReal.ofReal
      ((shiftProb π ρ (s(x, y)) : unitInterval) : ℝ)) ≤
        ENNReal.ofReal (C * r ^ (-α)))
    (hG : ∀ y : V, ghostHits π h y ≤ ghostHits π h o) :
    (ghostHits π h o).toReal ≤ (ghostHits ρ h o).toReal +
      C * r ^ (-α) * (∫ x, x * Real.exp (-(h : ℝ) * x) ∂volumeLaw ρ o) *
        (ghostHits π h o).toReal := by
  have hrest := ghostHits_le_add_weightedGhostMass π ρ h hρπ hh o
    (ENNReal.ofReal (C * r ^ (-α))) (ghostHits π h o) hD hG
  have hwform := weightedGhostMass_eq_ofReal ρ h hh o hfinρ hintρ
  have hwne : weightedGhostMass ρ h o ≠ ⊤ := by
    rw [hwform]
    exact ENNReal.ofReal_ne_top
  have hcutne : ghostHits ρ h o ≠ ⊤ := by
    unfold ghostHits
    exact measure_ne_top _ _
  have hfullne : ghostHits π h o ≠ ⊤ := by
    unfold ghostHits
    exact measure_ne_top _ _
  have hmulne : ENNReal.ofReal (C * r ^ (-α)) * weightedGhostMass ρ h o *
      ghostHits π h o ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwne) hfullne
  have hrhs : ghostHits ρ h o + ENNReal.ofReal (C * r ^ (-α)) *
      weightedGhostMass ρ h o * ghostHits π h o ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hcutne, hmulne⟩
  have hreal : (ghostHits π h o).toReal ≤ (ghostHits ρ h o +
      ENNReal.ofReal (C * r ^ (-α)) * weightedGhostMass ρ h o *
        ghostHits π h o).toReal :=
    (ENNReal.toReal_le_toReal hfullne hrhs).2 hrest
  rw [ENNReal.toReal_add hcutne hmulne] at hreal
  have hdreal : (ENNReal.ofReal (C * r ^ (-α))).toReal = C * r ^ (-α) := by
    apply ENNReal.toReal_ofReal
    positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, hdreal, hwform,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
      mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le))] at hreal
  have hweight := integral_weighted_volumeLaw_eq_weightedGhostMass ρ h hh o hfinρ hintρ
  have hwto : (weightedGhostMass ρ h o).toReal =
      ∫ ω, (clusterVol ω o).toReal * Real.exp (-(h : ℝ) * (clusterVol ω o).toReal)
        ∂edgeMeasure ρ := by
    rw [hwform]
    exact ENNReal.toReal_ofReal (integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
      mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le))
  rw [hweight, hwto]
  exact hreal

end PercLib.CriticalLRP.Analysis.I31

#print axioms PercLib.CriticalLRP.Analysis.I31.volumeLaw_tail_toReal_eq_configTail
#print axioms PercLib.CriticalLRP.Analysis.I31.configTail_mono
#print axioms PercLib.CriticalLRP.Analysis.I31.ghostHits_le_add_of_degree_real

namespace PercLib.CriticalLRP.Analysis.I31

open PercLib.CriticalLRP

/-- The ghost field at rate `1/n` dominates the direct cluster-volume tail,
including configurations with infinite clusters. -/
theorem one_sub_exp_neg_one_mul_configTail_le_ghostHits {V : Type*} [Countable V]
    (π : Sym2 V → unitInterval) (o : V) {n : ℝ} (hn : 1 ≤ n)
    {h : NNReal} (hh : 0 < h) (hhval : (h : ℝ) = 1 / n) :
    (1 - Real.exp (-1)) *
        (edgeMeasure π {ω | ENNReal.ofReal n ≤ clusterVol ω o}).toReal ≤
      (ghostHits π h o).toReal := by
  have hnpos : 0 < n := one_pos.trans_le hn
  have hden : 0 < 1 - Real.exp (-1) := by
    have he : Real.exp (-1) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    linarith
  let c : ℝ≥0∞ := ENNReal.ofReal (1 - Real.exp (-1))
  have hpoint : ∀ ω : Config V, ENNReal.ofReal n ≤ clusterVol ω o →
      c ≤ 1 - ghostMass h ω o := by
    intro ω hω
    have hmg : ghostMass h ω o ≤ ENNReal.ofReal (Real.exp (-1)) := by
      rw [ghostMass_eq_exp h hh]
      split_ifs with htop
      · exact bot_le
      · apply ENNReal.ofReal_le_ofReal
        have hnvol : n ≤ (clusterVol ω o).toReal :=
          (ENNReal.ofReal_le_iff_le_toReal htop).mp hω
        have hprod : 1 ≤ (h : ℝ) * (clusterVol ω o).toReal := by
          rw [hhval]
          calc
            1 = (1 / n) * n := by field_simp
            _ ≤ (1 / n) * (clusterVol ω o).toReal :=
              mul_le_mul_of_nonneg_left hnvol (by positivity)
        exact Real.exp_le_exp.mpr (by linarith)
    apply ENNReal.le_sub_of_add_le_right
      (ne_top_of_le_ne_top ENNReal.one_ne_top (ghostMass_le_one h ω o))
    calc
      c + ghostMass h ω o ≤ c + ENNReal.ofReal (Real.exp (-1)) :=
        add_le_add_right hmg _
      _ = 1 := by
        dsimp [c]
        rw [← ENNReal.ofReal_add hden.le (Real.exp_pos _).le]
        norm_num
  have hmeas : MeasurableSet {ω : Config V | ENNReal.ofReal n ≤ clusterVol ω o} :=
    measurable_clusterVol o measurableSet_Ici
  have hENN : c * edgeMeasure π {ω | ENNReal.ofReal n ≤ clusterVol ω o} ≤
      ghostHits π h o := by
    rw [ghostHits_eq_lintegral, ← setLIntegral_const]
    calc
      (∫⁻ _ω in {ω : Config V |
        ENNReal.ofReal n ≤ clusterVol ω o}, c ∂edgeMeasure π) ≤
          ∫⁻ ω in {ω : Config V | ENNReal.ofReal n ≤ clusterVol ω o},
            (1 - ghostMass h ω o) ∂edgeMeasure π := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hmeas] with ω hω
        exact hpoint ω hω
      _ ≤ ∫⁻ ω, (1 - ghostMass h ω o) ∂edgeMeasure π := by
        simpa only [Measure.restrict_univ] using
          (lintegral_mono_set (Set.subset_univ {ω : Config V |
            ENNReal.ofReal n ≤ clusterVol ω o}))
  have hreal := ENNReal.toReal_mono
    (show ghostHits π h o ≠ ⊤ by unfold ghostHits; exact measure_ne_top _ _) hENN
  rw [ENNReal.toReal_mul, show c.toReal = 1 - Real.exp (-1) by
    exact ENNReal.toReal_ofReal hden.le] at hreal
  exact hreal

end PercLib.CriticalLRP.Analysis.I31

#print axioms PercLib.CriticalLRP.Analysis.I31.one_sub_exp_neg_one_mul_configTail_le_ghostHits

namespace PercLib.CriticalLRP.Analysis.I31

open PercLib.CriticalLRP PercLib.CriticalLRP.Analysis.I32

/-- Restoration controls the full-law ghost probability without any
finiteness premise on the full-law cluster. -/
theorem ghostHits_le_two_mul_mean_of_restoration
    {V : Type*} [Countable V] {π ρ : Sym2 V → unitInterval} {o : V}
    {f : ℝ → ℝ} {r A δ B C α : ℝ} {h : NNReal}
    (hρπ : ∀ e, ρ e ≤ π e)
    (hpos : 0 < mean (volumeLaw ρ o))
    (hfinρ : ∀ᵐ ω ∂edgeMeasure ρ, clusterVol ω o ≠ ⊤)
    (hintWeight : Integrable (fun ω : Config V =>
      (clusterVol ω o).toReal * Real.exp (-(h : ℝ) * (clusterVol ω o).toReal))
      (edgeMeasure ρ))
    (hD : ∀ x : V, (∑' y : V, ENNReal.ofReal
      ((shiftProb π ρ (s(x, y)) : unitInterval) : ℝ)) ≤
        ENNReal.ofReal (C * r ^ (-α)))
    (hG : ∀ y : V, ghostHits π h y ≤ ghostHits π h o)
    (hL1 : Integrable (fun x : ℝ => x) (volumeLaw ρ o))
    (hr : 1 ≤ r) (hB : 0 < B) (hC : 0 < C) (hα : 0 < α)
    (hmean : mean (volumeLaw ρ o) ≤ B * r ^ α) (hfδ : 0 < δ * f r)
    (hA : 0 < A) (hh : 0 < h) (hhrel : A ≤ (h : ℝ) * (δ * f r))
    (hband : (sizeBiasedBaseLaw (volumeLaw ρ o) (Iic (δ * f r))).toReal ≤
      1 / (8 * max 1 (B * C)))
    (hexp : Real.exp (-A) ≤ 1 / (8 * max 1 (B * C))) :
    (ghostHits π h o).toReal ≤ 2 * B * (h : ℝ) * r ^ α := by
  let _ : IsProbabilityMeasure (volumeLaw ρ o) := isProbabilityMeasure_volumeLaw ρ o
  let _ : IsProbabilityMeasure (sizeBiasedBaseLaw (volumeLaw ρ o)) :=
    isProbabilityMeasure_sizeBiasedBaseLaw _ (volumeLaw_Iio_zero ρ o) hL1 hpos
  have herr := I32.restoration_error_le_quarter (μ := volumeLaw ρ o)
    (volumeLaw_Iio_zero ρ o) hpos hr hB hC hα hmean hfδ hA hh hhrel hband hexp
  have hrest := ghostHits_le_add_of_degree_real π ρ hρπ o hh
    (one_pos.trans_le hr) hC.le hα.le hfinρ hintWeight hD hG
  have hnonneg : 0 ≤ (ghostHits π h o).toReal := ENNReal.toReal_nonneg
  have hcutnonneg : 0 ≤ (ghostHits ρ h o).toReal := ENNReal.toReal_nonneg
  have hfrac := mul_le_mul_of_nonneg_right herr hnonneg
  have hrest' := by simpa only [neg_mul] using hrest
  have hrest₂ : (ghostHits π h o).toReal ≤ (ghostHits ρ h o).toReal +
      (1 / 4 : ℝ) * (ghostHits π h o).toReal :=
    hrest'.trans (add_le_add_right hfrac (ghostHits ρ h o).toReal)
  have htwo : (ghostHits π h o).toReal ≤ 2 * (ghostHits ρ h o).toReal := by
    nlinarith only [hrest₂, hcutnonneg, hnonneg]
  have hle1 : (ghostHits ρ h o).toReal ≤ (h : ℝ) * mean (volumeLaw ρ o) := by
    rw [← lapDefect_volumeLaw_eq_ghostHits ρ h hh o hfinρ]
    exact I32.lapDefect_le_mul_mean (volumeLaw_Iio_zero ρ o) hh hL1
  have hle2 : (h : ℝ) * mean (volumeLaw ρ o) ≤ (h : ℝ) * (B * r ^ α) :=
    mul_le_mul_of_nonneg_left hmean hh.le
  have hscaled : 2 * (ghostHits ρ h o).toReal ≤ 2 * B * (h : ℝ) * r ^ α := by
    nlinarith [hle1, hle2]
  exact htwo.trans hscaled

end PercLib.CriticalLRP.Analysis.I31

#print axioms PercLib.CriticalLRP.Analysis.I31.ghostHits_le_two_mul_mean_of_restoration

namespace PercLib.CriticalLRP.Analysis.I31

open PercLib.CriticalLRP PercLib.CriticalLRP.Analysis.I32

/-- Upper-tail estimate on the direct extended-cardinality carrier.  Only the
cutoff laws require finite clusters, and this is an explicit input here. -/
theorem exists_config_tail_upper_of_inverse_doubling
    {V : Type*} [Countable V]
    {π : ℝ → Sym2 V → unitInterval} {πinf : Sym2 V → unitInterval} {o : V}
    {f g : ℝ → ℝ} {B C D α : ℝ}
    (hρπ : ∀ r e, π r e ≤ πinf e) (hB : 0 < B) (hC : 0 < C) (hα : 0 < α)
    (hfin : ∀ r : ℝ, 1 ≤ r → ∀ᵐ ω ∂edgeMeasure (π r), clusterVol ω o ≠ ⊤)
    (hEpos : ∀ r : ℝ, 1 ≤ r → 0 < mean (volumeLaw (π r) o))
    (hL1 : ∀ r : ℝ, 1 ≤ r → Integrable (fun x : ℝ => x) (volumeLaw (π r) o))
    (hmean : ∀ r : ℝ, 1 ≤ r → mean (volumeLaw (π r) o) ≤ B * r ^ α)
    (hD : ∀ r : ℝ, 1 ≤ r → ∀ x : V,
      (∑' y : V, ENNReal.ofReal ((shiftProb πinf (π r) (s(x, y)) : unitInterval) : ℝ))
        ≤ ENNReal.ofReal (C * r ^ (-α)))
    (hG : ∀ h : NNReal, ∀ y : V, ghostHits πinf h y ≤ ghostHits πinf h o)
    (hTail : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 1 ≤ r →
      (sizeBiasedBaseLaw (volumeLaw (π r) o) (Iic (δ * f r))).toReal ≤ η)
    (hf : ∀ r : ℝ, 1 ≤ r → 0 < f r)
    (hgmono : Monotone g) (hgpos : ∀ x : ℝ, 0 < x → 0 < g x)
    (hDbl : 0 < D) (hdouble : ∀ x : ℝ, 1 ≤ x → g (2 * x) ≤ D * g x)
    (hgAtTop : Tendsto g atTop atTop) (hgf : ∀ x : ℝ, 0 < x → f (g x) = x) :
    ∃ N κ : ℝ, 0 < κ ∧
      ∀ n : ℝ, N ≤ n →
        (edgeMeasure πinf {ω | ENNReal.ofReal n ≤ clusterVol ω o}).toReal ≤
          κ * (g n) ^ α / n := by
  obtain ⟨δ, hδ, hTailδ⟩ := hTail (1 / (8 * max 1 (B * C))) (by positivity)
  let A := Real.log (8 * max 1 (B * C))
  have hM : 0 < 8 * max 1 (B * C) := by positivity
  have hMgt : 1 < 8 * max 1 (B * C) := by
    have hm : 1 ≤ max 1 (B * C) := le_max_left _ _
    nlinarith
  have hA : 0 < A := Real.log_pos hMgt
  set c := A / δ with hc
  have hcpos : 0 < c := div_pos hA hδ
  obtain ⟨N, K, hK, hscale⟩ := inverse_doubling_scale_of_le_two hgmono hgpos hDbl hcpos hdouble
  have hscaled : Tendsto (fun n : ℝ => g (c * n)) atTop atTop :=
    hgAtTop.comp ((tendsto_const_mul_atTop_of_pos hcpos).mpr tendsto_id)
  have hMnum : 0 < 8 * max 1 (B * C) := hM
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hscaled.eventually (eventually_ge_atTop 1))
  let N₀ := max (N / c) (max M 1)
  let den : ℝ := 1 - Real.exp (-1)
  have hden : 0 < den := by
    dsimp [den]
    have he : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    linarith
  refine ⟨N₀, 2 * B * K ^ α / (1 - Real.exp (-1)),
    div_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hK _)) hden, ?_⟩
  intro n hn
  have hnN : N / c ≤ n := (max_le_iff.mp hn).1
  have hn1 : 1 ≤ n := (max_le_iff.mp (max_le_iff.mp hn).2).2
  have hnM : M ≤ n := (max_le_iff.mp (max_le_iff.mp hn).2).1
  have hnpos : 0 < n := one_pos.trans_le hn1
  have hr : 1 ≤ g (c * n) := hM n hnM
  have hrpos : 0 < g (c * n) := one_pos.trans_le hr
  have hfr : f (g (c * n)) = c * n := hgf _ (mul_pos hcpos hnpos)
  let hNN : NNReal := ⟨1 / n, by positivity⟩
  have hh : 0 < hNN := by exact div_pos zero_lt_one hnpos
  have hexpA : Real.exp (-A) ≤ 1 / (8 * max 1 (B * C)) := by
    dsimp [A]
    norm_num [Real.exp_neg, Real.exp_log hMnum, one_div]
  have hL : (ghostHits πinf hNN o).toReal ≤
      2 * B * (hNN : ℝ) * (g (c * n)) ^ α :=
    ghostHits_le_two_mul_mean_of_restoration (V := V) (π := πinf) (ρ := π (g (c * n)))
      (o := o) (f := f) (r := g (c * n)) (A := A) (δ := δ) (B := B) (C := C) (α := α)
      (h := hNN) (hρπ _) (hEpos _ hr) (hfin _ hr)
      (I32.integrable_volumeLaw_weighted_config_of_firstMoment _ _ hh (hL1 _ hr))
      (hD _ hr) (hG hNN) (hL1 _ hr) hr hB hC hα (hmean _ hr)
      (mul_pos hδ (hf _ hr)) hA hh
      (by
        rw [hfr, hc, show ((hNN : NNReal) : ℝ) = 1 / n from rfl]
        dsimp [A]
        field_simp [hδ.ne', hnpos.ne']
        rfl)
      (hTailδ _ hr) hexpA
  have htailL := one_sub_exp_neg_one_mul_configTail_le_ghostHits πinf o hn1 hh rfl
  have htail : (edgeMeasure πinf {ω | ENNReal.ofReal n ≤ clusterVol ω o}).toReal ≤
      (ghostHits πinf hNN o).toReal / den := by
    apply (le_div_iff₀ hden).2
    simpa only [den, mul_comm] using htailL
  have heq : (ghostHits πinf hNN o).toReal / den ≤
      (2 * B * (1 / n) * (g (c * n)) ^ α) / den := by
    apply div_le_div_of_nonneg_right _ hden.le
    simpa only [show ((hNN : NNReal) : ℝ) = 1 / n from rfl] using hL
  have hcn : N ≤ c * n := by
    have h' : N ≤ n * c := (div_le_iff₀ hcpos).mp hnN
    simpa only [mul_comm] using h'
  have hsp : g (c * n) ≤ K * g n := by
    simpa only [mul_div_cancel_left₀ n hcpos.ne'] using hscale (c * n) hcn
  have hsppow : g (c * n) ^ α ≤ (K * g n) ^ α :=
    Real.rpow_le_rpow (hgpos _ (mul_pos hcpos hnpos)).le hsp hα.le
  calc
    (edgeMeasure πinf {ω | ENNReal.ofReal n ≤ clusterVol ω o}).toReal ≤
        (ghostHits πinf hNN o).toReal / den := htail
    _ ≤ (2 * B * (1 / n) * (g (c * n)) ^ α) / den := heq
    _ = (2 * B / den) * ((g (c * n)) ^ α / n) := by ring
    _ ≤ (2 * B / den) * ((K * g n) ^ α / n) := by
      have hp : 0 ≤ 2 * B / den := by positivity
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsppow hnpos.le) hp
    _ = 2 * B * K ^ α / den * (g n) ^ α / n := by
      rw [Real.mul_rpow hK.le (hgpos n hnpos).le]
      ring

end PercLib.CriticalLRP.Analysis.I31

#print axioms PercLib.CriticalLRP.Analysis.I31.exists_config_tail_upper_of_inverse_doubling

namespace PercLib.CriticalLRP.Analysis.I31

open PercLib.CriticalLRP PercLib.CriticalLRP.Analysis.I32

/-- The lower inverse-doubling argument with its monotonicity premise at the
radii actually used by the proof, namely `r ≥ 1`. -/
theorem exists_lower_tail_of_inverse_doubling_of_one_le_mono
    {μ : ℝ → Measure ℝ} {f g T : ℝ → ℝ} {c C a q D α : ℝ}
    (hbase : ∀ r : ℝ, 1 ≤ r → IsProbabilityMeasure (sizeBiasedBaseLaw (μ r)))
    (hc : 0 < c) (hcC : c ≤ C) (ha : 0 < a) (hq : 0 < q) (hα : 0 < α)
    (hmean : ∀ r : ℝ, 1 ≤ r → a * r ^ α ≤ mean (μ r))
    (hband : ∀ r : ℝ, 1 ≤ r →
      q ≤ (sizeBiasedBaseLaw (μ r) (Icc (c * f r) (C * f r))).toReal)
    (hmono : ∀ r : ℝ, 1 ≤ r → ∀ n : ℝ, (μ r (Ici n)).toReal ≤ T n)
    (hgmono : Monotone g) (hgpos : ∀ x : ℝ, 0 < x → 0 < g x)
    (hD : 0 < D) (hdouble : ∀ x : ℝ, 1 ≤ x → g (2 * x) ≤ D * g x)
    (hgAtTop : Tendsto g atTop atTop) (hgf : ∀ x : ℝ, 0 < x → f (g x) = x) :
    ∃ N κ : ℝ, 0 < κ ∧ ∀ n : ℝ, N ≤ n → κ * (g n) ^ α / n ≤ T n := by
  have hC : 0 < C := hc.trans_le hcC
  obtain ⟨N, K, hK, hscale⟩ := inverse_doubling_scale_of_le_two hgmono hgpos hD hc hdouble
  have hscaled : Tendsto (fun n : ℝ => g (n / c)) atTop atTop :=
    hgAtTop.comp (tendsto_id.atTop_div_const hc)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hscaled.eventually (eventually_ge_atTop 1))
  let N₀ := max N (max M 1)
  have hN₀ : ∀ n : ℝ, N₀ ≤ n → (1 ≤ n ∧ N ≤ n ∧ M ≤ n) := by
    intro n hn
    have hnn : N ≤ n ∧ M ≤ n ∧ 1 ≤ n := by
      simpa [N₀, max_le_iff] using hn
    exact ⟨hnn.2.2, hnn.1, hnn.2.1⟩
  have hA : 0 < a * q * c / C := by positivity
  refine ⟨N₀, (a * q * c / C) * K ^ (-α), mul_pos hA (Real.rpow_pos_of_pos hK _), ?_⟩
  intro n hn
  obtain ⟨hn1, hnN, hnM⟩ := hN₀ n hn
  have hnpos : 0 < n := one_pos.trans_le hn1
  set r := g (n / c) with hrdef
  have hr : 1 ≤ r := hM n hnM
  have hrpos : 0 < r := one_pos.trans_le hr
  have hfr : f r = n / c := hgf _ (div_pos hnpos hc)
  let _ := hbase r hr
  have hmeanpos : 0 < mean (μ r) :=
    lt_of_lt_of_le (mul_pos ha (Real.rpow_pos_of_pos hrpos α)) (hmean r hr)
  have hper : mean (μ r) * (q / (C * f r)) ≤ T n := by
    apply (mean_mul_probLower_div_le_tail_toReal hmeanpos (hband r hr) ?_ hn1 ?_ ?_).trans
      (hmono r hr n)
    · rw [hfr]
      positivity
    · rw [hfr]
      field_simp
      norm_num
    · rw [hfr]
      exact mul_le_mul_of_nonneg_right hcC (div_nonneg hnpos.le hc.le)
  have hs : g n ≤ K * r := hscale n hnN
  have hsp := Real.rpow_le_rpow (hgpos n hnpos).le hs hα.le
  have hpow : K ^ (-α) * (g n) ^ α ≤ r ^ α := by
    calc
      K ^ (-α) * (g n) ^ α = (g n) ^ α / K ^ α := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hK.le]
        ring
      _ ≤ (K * r) ^ α / K ^ α := by
        exact div_le_div_of_nonneg_right hsp (Real.rpow_pos_of_pos hK α).le
      _ = r ^ α := by
        rw [Real.mul_rpow hK.le hrpos.le]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hK α)]
  calc
    (a * q * c / C) * K ^ (-α) * (g n) ^ α / n =
        (a * q * c / C) * (K ^ (-α) * (g n) ^ α / n) := by ring
    _ ≤ (a * q * c / C) * (r ^ α / n) := by
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow hnpos.le) hA.le
    _ = a * r ^ α * (q / (C * f r)) := by
      rw [hfr]
      field_simp [hc.ne', hC.ne', hnpos.ne']
    _ ≤ mean (μ r) * (q / (C * f r)) := by
      have hnonneg : 0 ≤ q / (C * f r) := by
        rw [hfr]
        positivity
      exact mul_le_mul_of_nonneg_right (hmean r hr) hnonneg
    _ ≤ T n := hper

/-- Lower direct cluster-volume tail bound from a size-biased band. -/
theorem exists_config_tail_lower_of_inverse_doubling
    {V : Type*} [Countable V]
    {π : ℝ → Sym2 V → unitInterval} {πinf : Sym2 V → unitInterval} {o : V}
    {f g : ℝ → ℝ} {c C a q D α : ℝ}
    (hρπ : ∀ r e, π r e ≤ πinf e) (hc : 0 < c) (hcC : c ≤ C)
    (ha : 0 < a) (hq : 0 < q) (hα : 0 < α)
    (hfin : ∀ r : ℝ, 1 ≤ r → ∀ᵐ ω ∂edgeMeasure (π r), clusterVol ω o ≠ ⊤)
    (hL1 : ∀ r : ℝ, 1 ≤ r → Integrable (fun x : ℝ => x) (volumeLaw (π r) o))
    (hmean : ∀ r : ℝ, 1 ≤ r → a * r ^ α ≤ mean (volumeLaw (π r) o))
    (hband : ∀ r : ℝ, 1 ≤ r →
      q ≤ (sizeBiasedBaseLaw (volumeLaw (π r) o) (Icc (c * f r) (C * f r))).toReal)
    (hgmono : Monotone g) (hgpos : ∀ x : ℝ, 0 < x → 0 < g x)
    (hD : 0 < D) (hdouble : ∀ x : ℝ, 1 ≤ x → g (2 * x) ≤ D * g x)
    (hgAtTop : Tendsto g atTop atTop) (hgf : ∀ x : ℝ, 0 < x → f (g x) = x) :
    ∃ N κ : ℝ, 0 < κ ∧
      ∀ n : ℝ, N ≤ n → κ * (g n) ^ α / n ≤
        (edgeMeasure πinf {ω | ENNReal.ofReal n ≤ clusterVol ω o}).toReal := by
  have hpos : ∀ r : ℝ, 1 ≤ r → 0 < mean (volumeLaw (π r) o) := by
    intro r hr
    have hrpos : 0 < r := one_pos.trans_le hr
    exact lt_of_lt_of_le (mul_pos ha (Real.rpow_pos_of_pos hrpos α)) (hmean r hr)
  have hbase : ∀ r : ℝ, 1 ≤ r →
      IsProbabilityMeasure (sizeBiasedBaseLaw (volumeLaw (π r) o)) := by
    intro r hr
    exact isProbabilityMeasure_sizeBiasedBaseLaw _ (volumeLaw_Iio_zero _ _)
      (hL1 r hr) (hpos r hr)
  apply exists_lower_tail_of_inverse_doubling_of_one_le_mono
    (μ := fun r => volumeLaw (π r) o)
    (T := fun n => (edgeMeasure πinf {ω | ENNReal.ofReal n ≤ clusterVol ω o}).toReal)
    hbase hc hcC ha hq hα hmean hband ?_ hgmono hgpos hD hdouble hgAtTop hgf
  intro r hr n
  rw [volumeLaw_tail_toReal_eq_configTail (π r) o (hfin r hr)]
  exact configTail_mono (hρπ r) o n

end PercLib.CriticalLRP.Analysis.I31

#print axioms PercLib.CriticalLRP.Analysis.I31.exists_lower_tail_of_inverse_doubling_of_one_le_mono
#print axioms PercLib.CriticalLRP.Analysis.I31.exists_config_tail_lower_of_inverse_doubling

namespace PercLib.CriticalLRP.Analysis.I31

open PercLib.CriticalLRP PercLib.CriticalLRP.Orchestration

/-- The real tail enlarged by infinite clusters is exactly the direct extended
nonnegative-real tail. -/
theorem tailOrInfinite_eq_configTail {V : Type*} [Countable V] (o : V) (n : ℝ) :
    tailOrInfinite (n := n) o = {ω | ENNReal.ofReal n ≤ clusterVol ω o} := by
  ext ω
  change (n ≤ (clusterVol ω o).toReal ∨ clusterVol ω o = ⊤) ↔
    ENNReal.ofReal n ≤ clusterVol ω o
  by_cases htop : clusterVol ω o = ⊤
  · simp [htop]
  · have hiff := ENNReal.ofReal_le_iff_le_toReal htop (a := n)
    constructor
    · rintro (h | h)
      · exact hiff.mpr h
      · exact (htop h).elim
    · intro h
      exact Or.inl (hiff.mp h)

/-- A positive-probability finite open path forces positivity of the direct
cluster-volume tail, without any finite-cluster premise. -/
theorem configTail_nat_pos_of_path {V : Type*} [Countable V]
    (π : Sym2 V → unitInterval) {o v : V} (p : (⊤ : SimpleGraph V).Walk o v)
    (hp : p.IsPath) {n : ℕ} (hn : n = p.length + 1)
    (hπ : ∀ e ∈ p.edges, 0 < (π e : ℝ)) :
    0 < (edgeMeasure π {ω | (n : ℝ≥0∞) ≤ clusterVol ω o}).toReal := by
  classical
  apply ENNReal.toReal_pos
  · have hopen : 0 < edgeMeasure π {ω : Config V | ∀ e ∈ p.edges.toFinset, e ∈ ω} := by
      rw [edgeMeasure_cylinder]
      apply pos_iff_ne_zero.mpr
      rw [Finset.prod_ne_zero_iff]
      intro e he
      have hπe : 0 < (π e : ℝ) := hπ e (List.mem_toFinset.mp he)
      have hpos : 0 < ((unitInterval.toNNReal (π e)) : ℝ≥0∞) := by
        rw [ENNReal.coe_pos]
        exact_mod_cast hπe
      exact hpos.ne'
    have hsub := allOpen_path_subset_tailOrInfinite p hp hn p.edges.toFinset
      (fun e he => List.mem_toFinset.mpr he)
    rw [tailOrInfinite_eq_configTail, ENNReal.ofReal_natCast] at hsub
    exact (hopen.trans_le (measure_mono hsub)).ne'
  · exact measure_ne_top _ _

/-- A positive first-moment power lower bound at every cutoff implies that the
critical intensity is strictly positive. -/
theorem betaCrit_pos_of_cutMoment_lower (M : SourceModelData) {a : ℝ}
    (ha : 0 < a) (hmean : ∀ r : ℝ, 1 ≤ r →
      a * r ^ M.α ≤ (M.cutMoment 1 r).toReal) : 0 < M.betaCrit := by
  by_contra hβ
  have hβzero : M.betaCrit = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hβ)
  have htend : Tendsto (fun r : ℝ => a * r ^ M.α) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ha).mpr (tendsto_rpow_atTop M.hα)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (htend.eventually (eventually_gt_atTop 1))
  let r := max R 1
  have hlt : 1 < a * r ^ M.α := hR r (le_max_left _ _)
  have hle := hmean r (le_max_right _ _)
  have hlaw : M.cutLaw r = Measure.dirac (∅ : Config M.V) := by
    rw [SourceModelData.cutLaw, hβzero]
    exact longRangeMeasure_zero (M.cutKernel r) (M.cutKernel_nonneg r)
  have hmoment : M.cutMoment 1 r = 1 := by
    rw [SourceModelData.cutMoment, hlaw, lintegral_dirac, clusterVol_empty]
    simp
  rw [hmoment] at hle
  norm_num at hle
  linarith

/-- Every positive natural level of the actual critical tail is positive once
`β_c > 0`; no almost-sure finiteness is needed. -/
theorem tailProb_nat_pos_of_beta (M : SourceModelData) (hβ : 0 < M.betaCrit) :
    ∀ n : ℕ, 1 ≤ n → 0 < M.tailProb n := by
  let v : M.V := fun _ => 1
  have hv : v ≠ 0 := by
    intro h
    have hi := congrFun h ⟨0, M.hd⟩
    norm_num [v] at hi
  have hinj : Function.Injective (fun k : ℕ => (0 : M.V) + k • v) := by
    simpa using lattice_nsmul_injective v hv
  have hpaths : ArbitrarilyLongPositivePaths
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit) 0 := by
    apply PositivePaths.arbitrarilyLongPositivePaths_of_translationInvariant
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit) 0 v hv hinj
    · apply bernoulliEdgeProb_pos M.kernel_nonneg hβ
      rw [SourceModelData.kernel, radialSym_mk, ite_eq_right (Ne.symm hv)]
      exact M.K_pos (M.S.dist_pos (Ne.symm hv))
    · intro a x y
      have hs := bernoulliEdgeProb_shift (fun a e => M.kernel_shift a e)
        M.kernel_nonneg M.betaCrit a s(x, y)
      simpa only [Sym2.map_mk, add_comm] using hs
  intro n hn
  obtain ⟨w, p, hp, hlen, hpos⟩ := hpaths n hn
  have h := configTail_nat_pos_of_path
    (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit) p hp hlen hpos
  exact h

end PercLib.CriticalLRP.Analysis.I31

#print axioms PercLib.CriticalLRP.Analysis.I31.tailOrInfinite_eq_configTail
#print axioms PercLib.CriticalLRP.Analysis.I31.configTail_nat_pos_of_path
#print axioms PercLib.CriticalLRP.Analysis.I31.betaCrit_pos_of_cutMoment_lower
#print axioms PercLib.CriticalLRP.Analysis.I31.tailProb_nat_pos_of_beta

namespace PercLib.CriticalLRP.Analysis.I31

open PercLib.CriticalLRP PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Analysis.I32

/-- Proposition I.3.1(2), at the actual source-model tail and with only the
printed small-lower-tail and first-moment inputs. -/
theorem proposition_I_3_1_upper_nat_sourceModelData (M : SourceModelData)
    {f g : ℝ → ℝ} {B a Dbl : ℝ}
    (hB : 0 < B) (ha : 0 < a) (hDbl : 0 < Dbl)
    (hmeanLower : ∀ r : ℝ, 1 ≤ r → a * r ^ M.α ≤ (M.cutMoment 1 r).toReal)
    (hmeanUpper : ∀ r : ℝ, 1 ≤ r → (M.cutMoment 1 r).toReal ≤ B * r ^ M.α)
    (hTail : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 1 ≤ r →
      (sizeBiasedBaseLaw (volumeLaw (M.cutProb r) 0) (Iic (δ * f r))).toReal ≤ η)
    (hf : ∀ r : ℝ, 1 ≤ r → 0 < f r)
    (hgmono : Monotone g) (hgpos : ∀ x : ℝ, 0 < x → 0 < g x)
    (hdouble : ∀ x : ℝ, 1 ≤ x → g (2 * x) ≤ Dbl * g x)
    (hgAtTop : Tendsto g atTop atTop) (hgf : ∀ x : ℝ, 0 < x → f (g x) = x) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      M.tailProb n ≤ K * (g (n : ℝ)) ^ M.α / n := by
  have hne : ∀ r : ℝ, 1 ≤ r → M.cutMoment 1 r ≠ ⊤ := by
    intro r hr htop
    have hle := hmeanLower r hr
    rw [htop] at hle
    have hp : 0 < a * r ^ M.α :=
      mul_pos ha (Real.rpow_pos_of_pos (one_pos.trans_le hr) _)
    simp at hle
    linarith
  have hneEdge : ∀ r : ℝ, 1 ≤ r →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂edgeMeasure (M.cutProb r)) ≠ ⊤ := by
    intro r hr
    rw [← M.cutLaw_eq_edgeMeasure]
    simpa only [SourceModelData.cutMoment, pow_one] using hne r hr
  have hmeanEq : ∀ r : ℝ, 1 ≤ r →
      mean (volumeLaw (M.cutProb r) 0) = (M.cutMoment 1 r).toReal := by
    intro r hr
    have hm := I17.mean_volumeLaw_eq (M.cutProb r) (0 : M.V) (hneEdge r hr)
    have hmc : M.cutMoment 1 r =
        ∫⁻ ω, clusterVol ω (0 : M.V) ∂edgeMeasure (M.cutProb r) := by
      simp only [SourceModelData.cutMoment, M.cutLaw_eq_edgeMeasure, pow_one]
    rw [hmc]
    exact hm
  have hL1 : ∀ r : ℝ, 1 ≤ r →
      Integrable (fun x : ℝ => x) (volumeLaw (M.cutProb r) 0) := by
    intro r hr
    exact I17.integrable_id_volumeLaw _ _ (hneEdge r hr)
  have hfin : ∀ r : ℝ, 1 ≤ r →
      ∀ᵐ ω ∂edgeMeasure (M.cutProb r), clusterVol ω 0 ≠ ⊤ := by
    intro r hr
    filter_upwards [ae_lt_top (measurable_clusterVol (0 : M.V)) (hneEdge r hr)] with ω hω
    exact ne_of_lt hω
  have hmeanLower' : ∀ r : ℝ, 1 ≤ r →
      a * r ^ M.α ≤ mean (volumeLaw (M.cutProb r) 0) := by
    intro r hr
    rw [hmeanEq r hr]
    exact hmeanLower r hr
  have hmeanUpper' : ∀ r : ℝ, 1 ≤ r →
      mean (volumeLaw (M.cutProb r) 0) ≤ B * r ^ M.α := by
    intro r hr
    rw [hmeanEq r hr]
    exact hmeanUpper r hr
  have hEpos : ∀ r : ℝ, 1 ≤ r → 0 < mean (volumeLaw (M.cutProb r) 0) := by
    intro r hr
    exact lt_of_lt_of_le
      (mul_pos ha (Real.rpow_pos_of_pos (one_pos.trans_le hr) _)) (hmeanLower' r hr)
  have hρπ : ∀ r e, M.cutProb r e ≤
      bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit e := by
    intro r e
    exact M.bernoulliEdgeProb_mono_kernel (M.cutKernel_nonneg r) M.kernel_nonneg
      (fun e => M.cutKernel_le_uncut r e) e
  obtain ⟨C, hC, hD⟩ := exists_source_restoredDegree M
  have hG : ∀ h : NNReal, ∀ y : M.V,
      ghostHits (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit) h y ≤
        ghostHits (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit) h 0 := by
    intro h y
    apply ghostHits_le_origin _ _ h y
    intro a e
    exact bernoulliEdgeProb_shift (fun a e => M.kernel_shift a e)
      M.kernel_nonneg M.betaCrit a e
  obtain ⟨N, κ, hκ, hUpper⟩ := exists_config_tail_upper_of_inverse_doubling
    (π := fun r => M.cutProb r)
    (πinf := bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
    (o := (0 : M.V)) (f := f) (g := g) (B := B) (C := C) (D := Dbl) (α := M.α)
    hρπ hB hC M.hα hfin hEpos hL1 hmeanUpper' hD hG hTail hf hgmono hgpos hDbl
    hdouble hgAtTop hgf
  have hβ := betaCrit_pos_of_cutMoment_lower M ha hmeanLower
  have hpos := tailProb_nat_pos_of_beta M hβ
  have hcrit : M.criticalLaw =
      edgeMeasure (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit) := rfl
  obtain ⟨K, hK, hUpperNat⟩ := upper_tail_nat_of_tendsto_upper hgpos hκ hUpper
    (fun n hn => by
      simpa only [SourceModelData.tailProb, Measure.real, hcrit,
        ENNReal.ofReal_natCast] using hpos n hn)
  exact ⟨K, hK, fun n hn => by
    simpa only [SourceModelData.tailProb, Measure.real, hcrit,
      ENNReal.ofReal_natCast] using hUpperNat n hn⟩

end PercLib.CriticalLRP.Analysis.I31

#print axioms PercLib.CriticalLRP.Analysis.I31.proposition_I_3_1_upper_nat_sourceModelData

namespace PercLib.CriticalLRP.Analysis.I31

open PercLib.CriticalLRP PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Analysis.I32

/-- Proposition I.3.1(1), at the actual source-model tail and with only the
printed size-biased band and first-moment inputs. -/
theorem proposition_I_3_1_lower_nat_sourceModelData (M : SourceModelData)
    {f g : ℝ → ℝ} {c C a q Dbl : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (ha : 0 < a) (hq : 0 < q) (hDbl : 0 < Dbl)
    (hmeanLower : ∀ r : ℝ, 1 ≤ r → a * r ^ M.α ≤ (M.cutMoment 1 r).toReal)
    (hband : ∀ r : ℝ, 1 ≤ r →
      q ≤ (sizeBiasedBaseLaw (volumeLaw (M.cutProb r) 0)
        (Icc (c * f r) (C * f r))).toReal)
    (hgmono : Monotone g) (hgpos : ∀ x : ℝ, 0 < x → 0 < g x)
    (hdouble : ∀ x : ℝ, 1 ≤ x → g (2 * x) ≤ Dbl * g x)
    (hgAtTop : Tendsto g atTop atTop) (hgf : ∀ x : ℝ, 0 < x → f (g x) = x) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      K * (g (n : ℝ)) ^ M.α / n ≤ M.tailProb n := by
  have hne : ∀ r : ℝ, 1 ≤ r → M.cutMoment 1 r ≠ ⊤ := by
    intro r hr htop
    have hle := hmeanLower r hr
    rw [htop] at hle
    have hp : 0 < a * r ^ M.α :=
      mul_pos ha (Real.rpow_pos_of_pos (one_pos.trans_le hr) _)
    simp at hle
    linarith
  have hneEdge : ∀ r : ℝ, 1 ≤ r →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂edgeMeasure (M.cutProb r)) ≠ ⊤ := by
    intro r hr
    rw [← M.cutLaw_eq_edgeMeasure]
    simpa only [SourceModelData.cutMoment, pow_one] using hne r hr
  have hmeanEq : ∀ r : ℝ, 1 ≤ r →
      mean (volumeLaw (M.cutProb r) 0) = (M.cutMoment 1 r).toReal := by
    intro r hr
    have hm := I17.mean_volumeLaw_eq (M.cutProb r) (0 : M.V) (hneEdge r hr)
    have hmc : M.cutMoment 1 r =
        ∫⁻ ω, clusterVol ω (0 : M.V) ∂edgeMeasure (M.cutProb r) := by
      simp only [SourceModelData.cutMoment, M.cutLaw_eq_edgeMeasure, pow_one]
    rw [hmc]
    exact hm
  have hL1 : ∀ r : ℝ, 1 ≤ r →
      Integrable (fun x : ℝ => x) (volumeLaw (M.cutProb r) 0) := by
    intro r hr
    exact I17.integrable_id_volumeLaw _ _ (hneEdge r hr)
  have hfin : ∀ r : ℝ, 1 ≤ r →
      ∀ᵐ ω ∂edgeMeasure (M.cutProb r), clusterVol ω 0 ≠ ⊤ := by
    intro r hr
    filter_upwards [ae_lt_top (measurable_clusterVol (0 : M.V)) (hneEdge r hr)] with ω hω
    exact ne_of_lt hω
  have hmeanLower' : ∀ r : ℝ, 1 ≤ r →
      a * r ^ M.α ≤ mean (volumeLaw (M.cutProb r) 0) := by
    intro r hr
    rw [hmeanEq r hr]
    exact hmeanLower r hr
  have hρπ : ∀ r e, M.cutProb r e ≤
      bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit e := by
    intro r e
    exact M.bernoulliEdgeProb_mono_kernel (M.cutKernel_nonneg r) M.kernel_nonneg
      (fun e => M.cutKernel_le_uncut r e) e
  obtain ⟨N, κ, hκ, hLower⟩ := exists_config_tail_lower_of_inverse_doubling
    (π := fun r => M.cutProb r)
    (πinf := bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
    (o := (0 : M.V)) (f := f) (g := g) (c := c) (C := C) (a := a) (q := q)
    (D := Dbl) (α := M.α) hρπ hc hcC ha hq M.hα hfin hL1 hmeanLower' hband
    hgmono hgpos hDbl hdouble hgAtTop hgf
  have hβ := betaCrit_pos_of_cutMoment_lower M ha hmeanLower
  have hpos := tailProb_nat_pos_of_beta M hβ
  have hcrit : M.criticalLaw =
      edgeMeasure (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit) := rfl
  obtain ⟨K, hK, hLowerNat⟩ := lower_tail_nat_of_tendsto_lower hgpos hκ hLower
    (fun n hn => by
      simpa only [SourceModelData.tailProb, Measure.real, hcrit,
        ENNReal.ofReal_natCast] using hpos n hn)
  exact ⟨K, hK, fun n hn => by
    simpa only [SourceModelData.tailProb, Measure.real, hcrit,
      ENNReal.ofReal_natCast] using hLowerNat n hn⟩

/-- Both items of Proposition I.3.1, separated so that each uses exactly its
own printed probabilistic hypothesis. -/
theorem proposition_I_3_1_nat_sourceModelData (M : SourceModelData)
    {f g : ℝ → ℝ} {B C a c q Dbl : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hcC : c ≤ C)
    (ha : 0 < a) (hq : 0 < q) (hDbl : 0 < Dbl)
    (hmeanLower : ∀ r : ℝ, 1 ≤ r → a * r ^ M.α ≤ (M.cutMoment 1 r).toReal)
    (hmeanUpper : ∀ r : ℝ, 1 ≤ r → (M.cutMoment 1 r).toReal ≤ B * r ^ M.α)
    (hband : ∀ r : ℝ, 1 ≤ r →
      q ≤ (sizeBiasedBaseLaw (volumeLaw (M.cutProb r) 0)
        (Icc (c * f r) (C * f r))).toReal)
    (hTail : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 1 ≤ r →
      (sizeBiasedBaseLaw (volumeLaw (M.cutProb r) 0) (Iic (δ * f r))).toReal ≤ η)
    (hf : ∀ r : ℝ, 1 ≤ r → 0 < f r)
    (hgmono : Monotone g) (hgpos : ∀ x : ℝ, 0 < x → 0 < g x)
    (hdouble : ∀ x : ℝ, 1 ≤ x → g (2 * x) ≤ Dbl * g x)
    (hgAtTop : Tendsto g atTop atTop) (hgf : ∀ x : ℝ, 0 < x → f (g x) = x) :
    ∃ Kl Ku : ℝ, 0 < Kl ∧ 0 < Ku ∧
      ∀ n : ℕ, 1 ≤ n → Kl * (g (n : ℝ)) ^ M.α / n ≤ M.tailProb n ∧
        M.tailProb n ≤ Ku * (g (n : ℝ)) ^ M.α / n := by
  obtain ⟨Kl, hKl, hLower⟩ := proposition_I_3_1_lower_nat_sourceModelData M hc hcC ha hq
    hDbl hmeanLower hband hgmono hgpos hdouble hgAtTop hgf
  obtain ⟨Ku, hKu, hUpper⟩ := proposition_I_3_1_upper_nat_sourceModelData M hB ha hDbl
    hmeanLower hmeanUpper hTail hf hgmono hgpos hdouble hgAtTop hgf
  exact ⟨Kl, Ku, hKl, hKu, fun n hn => ⟨hLower n hn, hUpper n hn⟩⟩

end PercLib.CriticalLRP.Analysis.I31

#print axioms PercLib.CriticalLRP.Analysis.I31.proposition_I_3_1_lower_nat_sourceModelData
#print axioms PercLib.CriticalLRP.Analysis.I31.proposition_I_3_1_nat_sourceModelData

namespace PercLib.CriticalLRP.Analysis.I31

open PercLib.CriticalLRP PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Analysis.I32

/-- The real-threshold form of both items of Proposition I.3.1 at the actual
source model.  The finite initial-range correction is deliberately separate. -/
theorem proposition_I_3_1_real_sourceModelData (M : SourceModelData)
    {f g : ℝ → ℝ} {B C a c q Dbl : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hcC : c ≤ C)
    (ha : 0 < a) (hq : 0 < q) (hDbl : 0 < Dbl)
    (hmeanLower : ∀ r : ℝ, 1 ≤ r → a * r ^ M.α ≤ (M.cutMoment 1 r).toReal)
    (hmeanUpper : ∀ r : ℝ, 1 ≤ r → (M.cutMoment 1 r).toReal ≤ B * r ^ M.α)
    (hband : ∀ r : ℝ, 1 ≤ r →
      q ≤ (sizeBiasedBaseLaw (volumeLaw (M.cutProb r) 0)
        (Icc (c * f r) (C * f r))).toReal)
    (hTail : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 1 ≤ r →
      (sizeBiasedBaseLaw (volumeLaw (M.cutProb r) 0) (Iic (δ * f r))).toReal ≤ η)
    (hf : ∀ r : ℝ, 1 ≤ r → 0 < f r)
    (hgmono : Monotone g) (hgpos : ∀ x : ℝ, 0 < x → 0 < g x)
    (hdouble : ∀ x : ℝ, 1 ≤ x → g (2 * x) ≤ Dbl * g x)
    (hgAtTop : Tendsto g atTop atTop) (hgf : ∀ x : ℝ, 0 < x → f (g x) = x) :
    ∃ Nl Nu Kl Ku : ℝ, 0 < Kl ∧ 0 < Ku ∧
      (∀ n : ℝ, Nl ≤ n → Kl * (g n) ^ M.α / n ≤
        (M.criticalLaw {ω | ENNReal.ofReal n ≤ clusterVol ω 0}).toReal) ∧
      (∀ n : ℝ, Nu ≤ n →
        (M.criticalLaw {ω | ENNReal.ofReal n ≤ clusterVol ω 0}).toReal ≤
          Ku * (g n) ^ M.α / n) := by
  have hne : ∀ r : ℝ, 1 ≤ r → M.cutMoment 1 r ≠ ⊤ := by
    intro r hr htop
    have hle := hmeanLower r hr
    rw [htop] at hle
    have hp : 0 < a * r ^ M.α :=
      mul_pos ha (Real.rpow_pos_of_pos (one_pos.trans_le hr) _)
    simp at hle
    linarith
  have hneEdge : ∀ r : ℝ, 1 ≤ r →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂edgeMeasure (M.cutProb r)) ≠ ⊤ := by
    intro r hr
    rw [← M.cutLaw_eq_edgeMeasure]
    simpa only [SourceModelData.cutMoment, pow_one] using hne r hr
  have hmeanEq : ∀ r : ℝ, 1 ≤ r →
      mean (volumeLaw (M.cutProb r) 0) = (M.cutMoment 1 r).toReal := by
    intro r hr
    have hm := I17.mean_volumeLaw_eq (M.cutProb r) (0 : M.V) (hneEdge r hr)
    have hmc : M.cutMoment 1 r =
        ∫⁻ ω, clusterVol ω (0 : M.V) ∂edgeMeasure (M.cutProb r) := by
      simp only [SourceModelData.cutMoment, M.cutLaw_eq_edgeMeasure, pow_one]
    rw [hmc]
    exact hm
  have hL1 : ∀ r : ℝ, 1 ≤ r →
      Integrable (fun x : ℝ => x) (volumeLaw (M.cutProb r) 0) := by
    intro r hr
    exact I17.integrable_id_volumeLaw _ _ (hneEdge r hr)
  have hfin : ∀ r : ℝ, 1 ≤ r →
      ∀ᵐ ω ∂edgeMeasure (M.cutProb r), clusterVol ω 0 ≠ ⊤ := by
    intro r hr
    filter_upwards [ae_lt_top (measurable_clusterVol (0 : M.V)) (hneEdge r hr)] with ω hω
    exact ne_of_lt hω
  have hmeanLower' : ∀ r : ℝ, 1 ≤ r →
      a * r ^ M.α ≤ mean (volumeLaw (M.cutProb r) 0) := by
    intro r hr
    rw [hmeanEq r hr]
    exact hmeanLower r hr
  have hmeanUpper' : ∀ r : ℝ, 1 ≤ r →
      mean (volumeLaw (M.cutProb r) 0) ≤ B * r ^ M.α := by
    intro r hr
    rw [hmeanEq r hr]
    exact hmeanUpper r hr
  have hEpos : ∀ r : ℝ, 1 ≤ r → 0 < mean (volumeLaw (M.cutProb r) 0) := by
    intro r hr
    exact lt_of_lt_of_le
      (mul_pos ha (Real.rpow_pos_of_pos (one_pos.trans_le hr) _)) (hmeanLower' r hr)
  have hρπ : ∀ r e, M.cutProb r e ≤
      bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit e := by
    intro r e
    exact M.bernoulliEdgeProb_mono_kernel (M.cutKernel_nonneg r) M.kernel_nonneg
      (fun e => M.cutKernel_le_uncut r e) e
  obtain ⟨C₀, hC₀, hD₀⟩ := exists_source_restoredDegree M
  let C' := max C C₀
  have hC' : 0 < C' := lt_of_lt_of_le hC₀ (le_max_right _ _)
  have hcC' : c ≤ C' := hcC.trans (le_max_left _ _)
  have hbase : ∀ r : ℝ, 1 ≤ r →
      IsProbabilityMeasure (sizeBiasedBaseLaw (volumeLaw (M.cutProb r) 0)) := by
    intro r hr
    exact isProbabilityMeasure_sizeBiasedBaseLaw _ (volumeLaw_Iio_zero _ _)
      (hL1 r hr) (hEpos r hr)
  have hband' : ∀ r : ℝ, 1 ≤ r →
      q ≤ (sizeBiasedBaseLaw (volumeLaw (M.cutProb r) 0)
        (Icc (c * f r) (C' * f r))).toReal := by
    intro r hr
    let _ := hbase r hr
    refine (hband r hr).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    exact Icc_subset_Icc_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (hf r hr).le)
  have hD' : ∀ r : ℝ, 1 ≤ r → ∀ x : M.V,
      (∑' y : M.V, ENNReal.ofReal ((shiftProb
        (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit) (M.cutProb r)
        (s(x, y)) : unitInterval) : ℝ)) ≤ ENNReal.ofReal (C' * r ^ (-M.α)) := by
    intro r hr x
    refine (hD₀ r hr x).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (one_pos.trans_le hr).le _)
  have hG : ∀ h : NNReal, ∀ y : M.V,
      ghostHits (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit) h y ≤
        ghostHits (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit) h 0 := by
    intro h y
    apply ghostHits_le_origin _ _ h y
    intro a e
    exact bernoulliEdgeProb_shift (fun a e => M.kernel_shift a e)
      M.kernel_nonneg M.betaCrit a e
  obtain ⟨Nl, Kl, hKl, hLower⟩ := exists_config_tail_lower_of_inverse_doubling
    (π := fun r => M.cutProb r)
    (πinf := bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
    (o := (0 : M.V)) (f := f) (g := g) (c := c) (C := C') (a := a) (q := q)
    (D := Dbl) (α := M.α) hρπ hc hcC' ha hq M.hα hfin hL1 hmeanLower' hband'
    hgmono hgpos hDbl hdouble hgAtTop hgf
  obtain ⟨Nu, Ku, hKu, hUpper⟩ := exists_config_tail_upper_of_inverse_doubling
    (π := fun r => M.cutProb r)
    (πinf := bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
    (o := (0 : M.V)) (f := f) (g := g) (B := B) (C := C') (D := Dbl) (α := M.α)
    hρπ hB hC' M.hα hfin hEpos hL1 hmeanUpper' hD' hG hTail hf hgmono hgpos hDbl
    hdouble hgAtTop hgf
  have hcrit : M.criticalLaw =
      edgeMeasure (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit) := rfl
  exact ⟨Nl, Nu, Kl, Ku, hKl, hKu,
    by simpa only [hcrit] using hLower, by simpa only [hcrit] using hUpper⟩

end PercLib.CriticalLRP.Analysis.I31

#print axioms PercLib.CriticalLRP.Analysis.I31.proposition_I_3_1_real_sourceModelData
