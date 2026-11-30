/-
Ultramath swarm `smx3b3o7d`, member `m3`, direction `d4` (model-side normalisation).

# Positive incident mass, unit normalisation, and the constant of Theorems 3.1 / 1.3

Source: Hutchcroft, arXiv:2106.06400v3, Theorem 3.1 and the proof of Theorem 1.3 (pp. 16-19),
together with arXiv:2508.18807v1, Definition I.1.3 (the normalised radial source model).

## 1. Positive incident mass at every source model

`Orchestration/SourceModelRowSum.lean` (member `m3`, earlier run) proves that at every
`SourceModelData` the one-arm incident total `A = ∑'_x kernel(s(v,x))` exists, is finite and is the
same at every vertex — but only `0 ≤ A`.  Positivity was left open there ("`A > 0` is proved only
at the witness"), and it is exactly what the source's normalisation `∑_{e ∈ E^→_o} J_e = 1` needs:
a rescaling by `1/A` is only legitimate when `0 < A`.  This file proves `0 < A` for *every*
`SourceModelData`, with no extra hypothesis.

From Definition I.1.3, `|K' r| = (1 + δ r) r^{-d-α-1}` with `δ r → 0`.  Hence for all large `r`
the derivative satisfies `|K' r| ≥ (1/2) r^{-d-α-1}`, and the defining identity
`K r = ∫_r^∞ |K' s| ds` gives

`K r ≥ (1/2) ∫_r^∞ s^{-d-α-1} ds = r^{-(d+α)} / (2 (d+α)) > 0`

for all large `r` (`exists_kernel_pos_ge`).  The lattice is unbounded in the profile `ρ` (`ρ` is
absolutely homogeneous and strictly positive off `0`), so some vertex contributes the *positive*
term `K (ρ z)` (`exists_profile_pos`), and one positive term makes the sum positive
(`incidentTotal_pos`, `exists_incidentTotal_pos`).  Nothing about `K` near `0` is used and no
numerical value of `A` is claimed.

## 2. The unit normalisation is attained, and it is an instance, not a hypothesis

`kernel_normalized_incidentTotal` — after dividing the kernel by `A` the incident weight is `1` at
every vertex, which is the source's `∑_{e ∈ E^→_o} J_e = 1`.

`incidentBound_source` — at the canonical edge set `Sym2 V` the source model satisfies
`Sym2Model.IncidentBound` of `CriticalVolumeTail/Entropy/InfiniteRevealment.lean`, whose docstring
keeps it as "an explicit hypothesis here, not constructed".  `querWeight_univ_eq_top_source` then
records the divergence boundary: with `A > 0`, exhaustively revealing an infinite vertex set has
infinite weight, so the source's `∑_e J_e Rev_{β₁}(T,e) ≤ E_{β₁}[|K| ∧ n]` genuinely requires the
truncation at `n` and cannot be upgraded to the untruncated explored cluster.

## 3. The legitimate rescaling `(β, J) ↦ (c β, J / c)`

`lrp_openProb_rescale` and `lrp_confWeight_rescale`: the finite weighted-graph percolation law
depends on `(β, J)` only through the products `β J_e`, so dividing the kernel by `c` and
multiplying the intensity by `c` gives literally the same probability of every configuration.
`twoIntensityConstant_rescale` shows that Theorem 3.1's constant
`|β₂ - β₁|² / min {β₁, β₂}` times the revealed-weight sum is invariant under that rescaling, and
`theorem13Constant_rescale` does the same for the Theorem 1.3 right-hand side
`2/n + 4 A / β₁ (β₂ - β₁)²` with `A = ∑_{e ∈ E^→_o} J_e`.  Consequently the source's normalisation
`∑_{e ∈ E^→_o} J_e = 1` is a choice of units for the constants, not a hypothesis of either
inequality; the unnormalised constant is `4 A / β₁`.

## 4. Two degenerate conventions

`real_comparison_fails_at_zero_intensity` and `real_theorem13_fails_at_zero_n` refute the `β = 0`
and `n = 0` boundary instances of the two estimates *as real-valued statements*: Lean's
`x / 0 = 0` makes the right-hand side too small there.  The source's `β₁, β₂ ≥ 0` and `n ≥ 0` are
therefore honest only with the extended-real convention (`1/0 = ⊤`, trivial cases), and a
real-valued rendering must carry `0 < β₁` and `1 ≤ n`.

## Not claimed

Nothing here touches the infinite comparison: no KL chain over infinite answer streams, no
`k → ∞` lower-semicontinuity, no generalised Pinsker, no Borel-computability, and no Theorem 3.1.
See `NOTES.md` in this directory for the exact remaining interface.
-/
module

public import PercLib.CriticalLRP.Orchestration.SourceModelRowSum
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.InfiniteRevealment
public import PercLib.CriticalLRP.Analysis.DecisionTree.Revealment.IncidentWeight

/-! # Positivity of the source model's incident total -/

set_option autoImplicit false
set_option linter.hashCommand false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

@[expose] public section

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

variable (M : SourceModelData)

/-- **The kernel profile is eventually strictly positive.**  From the derivative asymptotics
`|K' r| = (1 + δ r) r^{-(d+α+1)}` with `δ r → 0`, the derivative is eventually at least half the
power, and `K r = ∫_r^∞ |K'|` is then at least the divergent-tail-free integral
`(1/2) ∫_r^∞ s^{-d-α-1} = r^{-(d+α)}/(2(d+α)) > 0`. -/
theorem exists_kernel_pos_ge :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, R ≤ r → 0 < M.K r := by
  obtain ⟨δ, hδeq, hlog⟩ := M.exists_error
  have htend : Tendsto δ atTop (𝓝 0) := hlog.2
  have hevδ : ∀ᶠ r : ℝ in atTop, δ r < 1 / 2 :=
    (tendsto_order.1 htend).2 (1 / 2) (by norm_num)
  have hevδ' : ∀ᶠ r : ℝ in atTop, -(1 / 2) < δ r :=
    (tendsto_order.1 htend).1 (-(1 / 2)) (by norm_num)
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((hevδ.and hevδ').and M.eventually_deriv_le)
  set a : ℝ := -((M.d : ℝ)) - M.α - 1 with ha
  have ha_lt : a < -1 := by
    have hdpos : (0 : ℝ) < (M.d : ℝ) := by exact_mod_cast M.hd
    rw [ha]; linarith [M.hα]
  refine ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro r hr
  have hRle : R ≤ r := le_trans (le_max_left _ _) hr
  have hrpos : 0 < r := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_right _ _)) hr
  obtain ⟨⟨hδlt, hδgt⟩, hupp⟩ := hR r hRle
  have hpow : 0 < r ^ a := Real.rpow_pos_of_pos hrpos a
  -- pointwise derivative bounds on `Ioi r`
  have hlow_pt : ∀ s ∈ Ioi r, (1 / 2) * s ^ a ≤ |deriv M.K s| := by
    intro s hs
    have hspos : 0 < s := lt_trans hrpos hs
    have hsR : R ≤ s := le_trans hRle (le_of_lt hs)
    obtain ⟨⟨-, hδsgt⟩, -⟩ := hR s hsR
    have hspow : 0 < s ^ a := Real.rpow_pos_of_pos hspos a
    rw [hδeq s hspos]
    nlinarith
  have hupp_pt : ∀ s ∈ Ioi r, |deriv M.K s| ≤ 2 * s ^ a := by
    intro s hs
    have hsR : R ≤ s := le_trans hRle (le_of_lt hs)
    obtain ⟨-, hle⟩ := hR s hsR
    exact hle
  -- integrability of the derivative on `Ioi r`, from the eventual power upper bound
  have hInt : IntegrableOn (fun s : ℝ => |deriv M.K s|) (Ioi r) := by
    refine Integrable.mono' (g := fun s : ℝ => 2 * s ^ a)
      (Integrable.const_mul (integrableOn_Ioi_rpow_of_lt ha_lt hrpos) 2) ?_ ?_
    · exact Measurable.aestronglyMeasurable (measurable_deriv M.K).norm
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall ?_
      intro s hs
      rw [Real.norm_eq_abs, abs_abs]
      exact hupp_pt s hs
  have hIntg : IntegrableOn (fun s : ℝ => (1 / 2) * s ^ a) (Ioi r) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt ha_lt hrpos) (1 / 2)
  have hmono : ∫ s in Ioi r, (1 / 2) * s ^ a ≤ ∫ s in Ioi r, |deriv M.K s| := by
    have hae : ∀ᵐ s ∂(volume.restrict (Ioi r)), (1 / 2) * s ^ a ≤ |deriv M.K s| := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall hlow_pt
    have := integral_mono_ae (μ := volume.restrict (Ioi r)) hIntg hInt hae
    simpa using this
  have hval : 0 < ∫ s in Ioi r, (1 / 2) * s ^ a := by
    have hspos : (0 : ℝ) < (M.d : ℝ) + M.α := by
      have hdpos : (0 : ℝ) < (M.d : ℝ) := by exact_mod_cast M.hd
      linarith [M.hα]
    rw [integral_const_mul, integral_Ioi_rpow_of_lt ha_lt hrpos]
    have ha1 : a + 1 = -((M.d : ℝ) + M.α) := by rw [ha]; ring
    rw [ha1, Real.rpow_neg hrpos.le]
    have h1 : (0 : ℝ) < (r ^ ((M.d : ℝ) + M.α))⁻¹ := by positivity
    have hq : (0 : ℝ) < -(r ^ ((M.d : ℝ) + M.α))⁻¹ / (-((M.d : ℝ) + M.α)) := by
      rw [neg_div_neg_eq]
      exact div_pos h1 hspos
    linarith
  calc 0 < ∫ s in Ioi r, (1 / 2) * s ^ a := hval
    _ ≤ ∫ s in Ioi r, |deriv M.K s| := hmono
    _ = M.K r := (M.K_eq_integral r hrpos).symm

/-- **Some lattice vertex carries a strictly positive kernel weight.**  The profile `ρ` is
absolutely homogeneous and strictly positive off `0`, so multiples of a fixed nonzero lattice
vector reach every radius; at a radius past `exists_kernel_pos_ge` the kernel is positive. -/
theorem exists_profile_pos (M : SourceModelData) :
    ∃ z : M.V, 0 < (if z = 0 then (0 : ℝ) else M.K (M.S.ρ (toVec z))) := by
  obtain ⟨R, hR0, hR⟩ := M.exists_kernel_pos_ge
  set i₀ : Fin M.d := ⟨0, M.hd⟩ with hi₀
  set z₁ : M.V := fun i => if i = i₀ then 1 else 0 with hz₁
  have hz₁i : z₁ i₀ = 1 := by simp [hz₁]
  have hz₁ne : z₁ ≠ 0 := by
    intro h
    have h1 := congrFun h i₀
    rw [hz₁i] at h1
    exact one_ne_zero h1
  have hvne : toVec z₁ ≠ 0 := by
    intro h
    have h1 := congrFun h i₀
    rw [show toVec z₁ i₀ = (1 : ℝ) from by simp [toVec, hz₁i]] at h1
    exact one_ne_zero h1
  have hρpos : 0 < M.S.ρ (toVec z₁) := M.S.ρ_pos _ hvne
  obtain ⟨k, hk⟩ : ∃ k : ℕ, R ≤ (k : ℝ) * M.S.ρ (toVec z₁) := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, R / M.S.ρ (toVec z₁) ≤ (k : ℝ) := exists_nat_ge _
    exact ⟨k, (div_le_iff₀ hρpos).mp hk⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
  have hkne : k ≠ 0 := by
    intro h
    rw [h] at hkpos
    norm_num at hkpos
  refine ⟨k • z₁, ?_⟩
  have htoVec : toVec (k • z₁) = (k : ℝ) • toVec z₁ := by
    funext i
    simp [toVec, smul_eq_mul]
  have hρk : M.S.ρ (toVec (k • z₁)) = (k : ℝ) * M.S.ρ (toVec z₁) := by
    rw [htoVec, M.S.ρ_smul, Nat.abs_cast]
  have hzne : k • z₁ ≠ 0 := by
    intro h
    have h1 := congrFun h i₀
    simp only [Pi.smul_apply, Pi.zero_apply, hz₁i] at h1
    have h1' : (k : ℤ) = 0 := by simpa using h1
    exact hkne (by exact_mod_cast h1')
  rw [ite_eq_right hzne, hρk]
  exact hR _ hk

/-- **The source model's one-arm total is strictly positive**, hence the normalisation
`∑_{e ∈ E^→_o} J_e = 1` is achievable by a legitimate rescaling of the kernel (`A > 0` is what
`SourceModelRowSum.exists_incidentTotal` left open). -/
theorem incidentTotal_pos (M : SourceModelData) {A : ℝ}
    (hA : ∀ v : M.V, (∑' x : M.V, M.kernel s(v, x)) = A) : 0 < A := by
  obtain ⟨z, hz⟩ := M.exists_profile_pos
  have hle : (if z = 0 then (0 : ℝ) else M.K (M.S.ρ (toVec z)))
      ≤ ∑' w : M.V, (if w = 0 then (0 : ℝ) else M.K (M.S.ρ (toVec w))) :=
    M.profile_summable.le_tsum z (fun j _ => M.profile_nonneg j)
  rw [← M.kernel_row_tsum_eq_profile (0 : M.V), hA 0] at hle
  linarith

/-- **Positive incident mass at every source model.** -/
theorem exists_incidentTotal_pos (M : SourceModelData) :
    ∃ A : ℝ, 0 < A ∧ ∀ v : M.V, (∑' x : M.V, M.kernel s(v, x)) = A := by
  obtain ⟨A, -, hA⟩ := M.exists_incidentTotal
  exact ⟨A, M.incidentTotal_pos hA, hA⟩

/-- **The unit-normalised kernel**: after dividing the kernel by its one-arm total the incident
weight at every vertex is exactly `1`.  This is the `∑_{e ∈ E^→_o} J_e = 1` normalisation of the
source, obtained from the model rather than assumed, and it is a rescaling of the kernel only:
`openProb_rescale` below shows that the resulting percolation law is recovered by scaling the
intensity by the same total. -/
theorem kernel_normalized_incidentTotal (M : SourceModelData) {A : ℝ}
    (hA : ∀ v : M.V, (∑' x : M.V, M.kernel s(v, x)) = A) (v : M.V) :
    (∑' x : M.V, M.kernel s(v, x) / A) = 1 := by
  have hA0 : A ≠ 0 := ne_of_gt (M.incidentTotal_pos hA)
  rw [show (fun x : M.V => M.kernel s(v, x) / A)
      = fun x : M.V => A⁻¹ * M.kernel s(v, x) from by
    funext x; rw [div_eq_inv_mul]]
  rw [tsum_mul_left, hA v, inv_mul_cancel₀ hA0]

/-! ## The source model as an instance of the infinite revealment budget's incident normalisation

`CriticalVolumeTail/Entropy/InfiniteRevealment.lean` keeps the source's per-vertex normalisation as
the explicit hypothesis `Sym2Model.IncidentBound J A` ("an explicit hypothesis here, not
constructed").  With the positive one-arm total above it becomes an *instance* at every source
model. -/

/-- The `ℝ≥0∞`-valued incident weight of `InfiniteRevealment` is `ENNReal.ofReal` of the
`ℝ`-valued incident weight of the revealment budget: the two existing formulations of the same
sum agree, so the incident bounds can be transported between them. -/
theorem incWeight_ofReal_eq_weightAtE {V : Type*} (lft rgt : Sym2 V → V) (J : Sym2 V → ℝ)
    (v : V) :
    LRP.Reveal.Inf.incWeight lft rgt (fun e => ENNReal.ofReal (J e)) v
      = LRP.ClusterReplay.RevealmentCharge.Budget.weightAtE lft rgt J v := by
  classical
  rw [LRP.Reveal.Inf.incWeight, LRP.ClusterReplay.RevealmentCharge.Budget.weightAtE]
  refine tsum_congr fun e => ?_
  split_ifs with h
  · rw [Set.indicator_of_mem (by simpa [LRP.Reveal.Incident] using h) (fun _ => (1 : ℝ≥0∞)),
      mul_one]
  · rw [Set.indicator_of_notMem (by simpa [LRP.Reveal.Incident] using h) (fun _ => (1 : ℝ≥0∞)),
      mul_zero]

/-- **The source model satisfies the incident bound of the infinite revealment budget**: for every
`SourceModelData` with common one-arm total `A`, the kernel's total weight at any vertex is exactly
`ENNReal.ofReal A`.  This is the source's `∑_{e ∈ E^→_o} J_e = A` at the canonical edge set
`Sym2 V`, where `e` is incident to `v` exactly when it contains `v` (so a loop counts once). -/
theorem incidentBound_source (M : SourceModelData)
    {A : ℝ} (hA : ∀ v : M.V, (∑' x : M.V, M.kernel s(v, x)) = A) :
    LRP.Reveal.Inf.Sym2Model.IncidentBound (fun e => ENNReal.ofReal (M.kernel e))
      (ENNReal.ofReal A) := by
  refine (LRP.Reveal.Inf.Sym2Model.incidentBound_iff LRP.ClusterReveal.lftSym
    LRP.ClusterReveal.rgtSym ?_).mpr ?_
  · intro e v
    exact (LRP.ClusterReplay.RevealmentCharge.IncidentSum.mem_iff_lft_eq_or_rgt_eq
      (fun e => LRP.ClusterReveal.mk_lftSym_rgtSym e) v e).symm
  · intro v
    rw [incWeight_ofReal_eq_weightAtE]
    exact le_of_eq
      (LRP.ClusterReplay.RevealmentCharge.IncidentSum.Model.weightAtE_kernel_eq_ofReal
        M (fun v => M.kernel_row_summable v) hA v)

/-- **The untruncated revealment weight diverges at every source model.**  Since the one-arm total
is strictly positive, revealing every edge at an infinite vertex set has infinite total weight: the
source's display `∑_e J_e Rev_{β₁}(T,e) ≤ E_{β₁}[|K| ∧ n]` genuinely needs the truncation at `n`,
it is not an artefact of the halting rule. -/
theorem querWeight_univ_eq_top_source (M : SourceModelData)
    {A : ℝ} (hA : ∀ v : M.V, (∑' x : M.V, M.kernel s(v, x)) = A) :
    LRP.Reveal.Inf.querWeight (fun e => ENNReal.ofReal (M.kernel e)) Set.univ = ⊤ := by
  have hApos : 0 < A := M.incidentTotal_pos hA
  have hA0 : ENNReal.ofReal A ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have heq : ∀ v : M.V,
      LRP.Reveal.Inf.incWeight LRP.ClusterReveal.lftSym LRP.ClusterReveal.rgtSym
        (fun e => ENNReal.ofReal (M.kernel e)) v = ENNReal.ofReal A := by
    intro v
    rw [incWeight_ofReal_eq_weightAtE]
    exact LRP.ClusterReplay.RevealmentCharge.IncidentSum.Model.weightAtE_kernel_eq_ofReal
      M (fun v => M.kernel_row_summable v) hA v
  set i₀ : Fin M.d := ⟨0, M.hd⟩ with hi₀
  have hinj : Function.Injective
      (fun k : ℕ => fun i : Fin M.d => if i = i₀ then (k : ℤ) else 0) := by
    intro a b hab
    have h1 := congrFun hab i₀
    simpa using h1
  refine LRP.Reveal.Inf.querWeight_eq_top_of_infinite (A := ENNReal.ofReal A) hA0 heq
    (S := Set.range (fun k : ℕ => fun i : Fin M.d => if i = i₀ then (k : ℤ) else 0))
    (Set.infinite_range_of_injective hinj) ?_
  intro v _ e _
  exact Set.mem_univ e

end PercLib.CriticalLRP.Orchestration.SourceModelData

/-! ## The legitimate rescaling `(β, J) ↦ (c β, J / c)` of the finite weighted graph

The weighted-graph Bernoulli model depends on `(β, J)` only through the products `β J_e`: the
per-edge open probability `1 - exp (-(β J_e))` is unchanged when the kernel is divided by `c` and
the intensity multiplied by `c`.  Hence the source's kernel normalisation is a reparametrisation,
not an extra restriction on the model, and `min {β₁, β₂}` is measured in the same units as the
kernel weight. -/

theorem lrp_openProb_rescale {E : Type*} (J : E → ℝ) (β c : ℝ) (hc : c ≠ 0) (e : E) :
    LRP.openProb (fun e => J e / c) (c * β) e = LRP.openProb J β e := by
  unfold LRP.openProb
  rw [show c * β * (J e / c) = β * J e from by field_simp]

theorem lrp_bem_rescale {E : Type*} (J : E → ℝ) (β c : ℝ) (hc : c ≠ 0) (e : E) (b : Bool) :
    LRP.bem (fun e => J e / c) (c * β) e b = LRP.bem J β e b := by
  unfold LRP.bem
  rw [lrp_openProb_rescale J β c hc e]

theorem lrp_confWeight_rescale {E : Type*} [Fintype E] (J : E → ℝ) (β c : ℝ) (hc : c ≠ 0)
    (ω : E → Bool) :
    LRP.confWeight (fun e => J e / c) (c * β) ω = LRP.confWeight J β ω := by
  unfold LRP.confWeight
  exact Finset.prod_congr rfl fun e _ => lrp_bem_rescale J β c hc e (ω e)

/-- The source's two-intensity constant `|β₂ - β₁|² / min {β₁, β₂}` scales by `c` under
`(β₁, β₂) ↦ (c β₁, c β₂)`, while the revealed-weight sum scales by `1/c`; the product — the
right-hand side of Theorem 3.1 — is invariant. -/
theorem min_rescale {b₁ b₂ c : ℝ} (hc : 0 < c) : min (c * b₁) (c * b₂) = c * min b₁ b₂ := by
  rcases le_total b₁ b₂ with h | h
  · rw [min_eq_left h, min_eq_left (by nlinarith)]
  · rw [min_eq_right h, min_eq_right (by nlinarith)]

theorem twoIntensityConstant_rescale {b₁ b₂ S c : ℝ} (h₁ : 0 < b₁) (h₂ : 0 < b₂) (_hS : 0 ≤ S)
    (hc : 0 < c) :
    (c * b₂ - c * b₁) ^ 2 / min (c * b₁) (c * b₂) * (S / c)
      = (b₂ - b₁) ^ 2 / min b₁ b₂ * S := by
  have hmin : min b₁ b₂ ≠ 0 := ne_of_gt (lt_min h₁ h₂)
  have hminc : min (c * b₁) (c * b₂) ≠ 0 := by
    rw [min_rescale hc]
    exact ne_of_gt (mul_pos hc (lt_min h₁ h₂))
  rw [min_rescale hc]
  field_simp

/-- **The Theorem 1.3 right-hand side is invariant under the legitimate rescaling.**  Writing
`A = ∑_{e ∈ E^→_o} J_e` for the unnormalised one-arm total, the constant `4 A / β₁` is exactly
what the normalised statement `4 / β₁'` becomes after `(J, β) ↦ (J / A, A β)`: the source's
`∑_{e ∈ E^→_o} J_e = 1` is a choice of units, not a hypothesis of the inequality. -/
theorem theorem13Constant_rescale {A b₁ b₂ n c : ℝ} (h₁ : 0 < b₁) (hc : 0 < c) (hn : 0 < n) :
    2 / n + 4 * (A / c) / (c * b₁) * (c * b₂ - c * b₁) ^ 2
      = 2 / n + 4 * A / b₁ * (b₂ - b₁) ^ 2 := by
  field_simp

#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.exists_kernel_pos_ge
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.incWeight_ofReal_eq_weightAtE
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.incidentBound_source
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.querWeight_univ_eq_top_source
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.exists_profile_pos
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.incidentTotal_pos
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.exists_incidentTotal_pos
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.kernel_normalized_incidentTotal
#print axioms lrp_openProb_rescale
#print axioms lrp_confWeight_rescale
#print axioms twoIntensityConstant_rescale
#print axioms theorem13Constant_rescale

/-! ## Two degenerate conventions that a real-valued rendering must record

The source states Theorem 3.1 for `β₁, β₂ ≥ 0` and Theorem 1.3 for `n ≥ 0`.  Both boundaries are
degenerate in an `ℝ`-valued rendering (Lean's `x / 0 = 0`), so a faithful statement needs either
strict positivity or an extended-valued convention.  These two refutations pin the exact boundary;
they are not claims that the source's inequalities are false. -/

/-- At zero intensity the source's coefficient `|β₂ - β₁|² / min {β₁, β₂}` is a division by zero.
With Lean's real division (`x / 0 = 0`) the resulting right-hand side is too small: the comparison
is false at `β₁ = 0` even for probabilities in `[0,1]` and a unit revenue sum.  Hence a real-valued
rendering of Theorem 3.1 must assume `0 < β₁` (or read `1/0` as `⊤`, in which case the case is
trivial). -/
theorem real_comparison_fails_at_zero_intensity :
    ¬ ∀ (b₂ p q S : ℝ), 0 < b₂ → 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → 0 ≤ S →
      (q - p) ^ 2 ≤ (b₂ - 0) ^ 2 / min 0 b₂ * max p q * S := by
  intro h
  have h1 := h 1 0 1 1 one_pos le_rfl zero_le_one zero_le_one le_rfl one_pos.le
  norm_num at h1

/-- The source's Theorem 1.3 is stated for `n ≥ 0`, but its right-hand side contains `2 / n`.  With
Lean's real division the `n = 0` instance degenerates to `(4 A / β₁) (β₂ - β₁)² χ`, which is false
for `A = 0`, `χ = 0` and a positive probability.  So `1 ≤ n` is part of the honest real-valued
interface (the source's `n = 0` case is trivial only in the extended-valued reading, where `2/0` is
infinite). -/
theorem real_theorem13_fails_at_zero_n :
    ¬ ∀ (b₁ b₂ A χ q : ℝ), 0 < b₁ → b₁ ≤ b₂ → 0 ≤ A → 0 ≤ χ → 0 ≤ q → q ≤ 1 →
      q ≤ (2 / ((0 : ℕ) : ℝ) + 4 * A / b₁ * (b₂ - b₁) ^ 2) * χ := by
  intro h
  have h1 := h 1 2 0 0 1 one_pos (by norm_num) le_rfl le_rfl zero_le_one le_rfl
  norm_num at h1

#print axioms real_comparison_fails_at_zero_intensity
#print axioms real_theorem13_fails_at_zero_n

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

/-! ## Support of the source model's kernel: zero-weight edges exist

The source's radial kernel vanishes on loops, and the model's fields constrain `K` only for large
radius (nothing in `SourceModelData` makes `K` positive at small radii).  So a KL chain at the
source model may not assume `0 < J_e` on every edge — `AdaptivePlan/NonnegKL` exists for exactly
this reason.  These three checks pin the support. -/

/-- The loop edge of the source model is open with probability `0` at every intensity.  The
vanishing of the loop weight itself is production's
`IncidentSum.Model.kernel_self_eq_zero`; what follows from it is the support statement used by the
KL layer. -/
theorem openProb_kernel_self_eq_zero (M : SourceModelData) (β : ℝ) (v : M.V) :
    LRP.openProb M.kernel β s(v, v) = 0 := by
  unfold LRP.openProb
  rw [LRP.ClusterReplay.RevealmentCharge.IncidentSum.Model.kernel_self_eq_zero M v]
  simp

/-- A zero-weight edge contributes **no** divergence between any two intensities: its Bernoulli
weight is the same in both laws.  This is the support check the nonnegative-weight KL layer needs,
discharged here at the actual model rather than as a hypothesis. -/
theorem bem_kernel_self_eq (M : SourceModelData) (β₁ β₂ : ℝ) (v : M.V) (b : Bool) :
    LRP.bem M.kernel β₁ s(v, v) b = LRP.bem M.kernel β₂ s(v, v) b := by
  unfold LRP.bem
  rw [openProb_kernel_self_eq_zero, openProb_kernel_self_eq_zero]

/-- **Positive open probability above a radial threshold.**  For every source model there is `R > 0`
such that every non-loop edge of radius at least `R` is open with positive probability at every
positive intensity.  Edges of smaller radius are not controlled: `SourceModelData` constrains `K`
only through its behaviour at infinity, so `J_e = 0` can occur off the loop as well. -/
theorem exists_openProb_pos_radius (M : SourceModelData) :
    ∃ R : ℝ, 0 < R ∧ ∀ (β : ℝ), 0 < β → ∀ v x : M.V, v ≠ x →
      R ≤ M.S.ρ (toVec (v - x)) → 0 < LRP.openProb M.kernel β s(v, x) := by
  obtain ⟨R, hR0, hR⟩ := M.exists_kernel_pos_ge
  refine ⟨R, hR0, fun β hβ v x hne hrad => ?_⟩
  have hsub : v - x ≠ 0 := sub_ne_zero.mpr hne
  have hK : 0 < M.kernel s(v, x) := by
    rw [kernel_row_eq' M v x, ite_eq_right hsub]
    exact hR _ hrad
  have hβJ : 0 < β * M.kernel s(v, x) := mul_pos hβ hK
  unfold LRP.openProb
  have : Real.exp (-(β * M.kernel s(v, x))) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  linarith

#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.openProb_kernel_self_eq_zero
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.bem_kernel_self_eq
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.exists_openProb_pos_radius

end PercLib.CriticalLRP.Orchestration.SourceModelData
