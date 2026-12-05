/-
# Theorem I.1.6 at an arbitrary normalized source model, restoration derived

This is the final capstone of member m7's direction G.  Compared with
`Main.theorem_I_1_6_of_source_propositions`, the restoration estimate (I.3.5) is no longer a
hypothesis: it is proved in `Restoration.exists_restoration_I35` from the completed I.3.1
restoration machinery (`ghostHits_le_add_of_degree_real`, `exists_source_restoredDegree`,
`ghostHits_le_origin`) plus the phase-transition inputs.

What remains assumed is exactly:

* Proposition I.4.2 — `E_{β_c,r}|K| ∼ (α/β_c) r^α`;
* Proposition I.4.15 — the size-biased second-moment scale `Ê_{β_c,r}|K| ∼ A r^{2α}`;
* Proposition I.4.20 — `E|K|^p ∼ (2p-3)!!(E|K|²/E|K|)^{p-1}E|K|` for every `p ≥ 1`;
* `β_c > 0`, the sharpness input `SubcriticalFiniteMean`, and a.s. finiteness of the critical
  cluster (`θ(β_c) = 0`).

Everything else — cutoff-moment finiteness, the constant normalisation, the `I16` schema,
the volume-law/moment bridge, weak convergence of the size-biased laws, and the restoration
estimate — is derived.
-/
module

public import PercLib.CriticalLRP.Analysis.ClusterVolumeTail.I16Assembly.Main
public import PercLib.CriticalLRP.Analysis.ClusterVolumeTail.I16Assembly.Restoration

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

/-- **Theorem I.1.6 from Propositions I.4.2, I.4.15 and I.4.20**, with the restoration estimate
(I.3.5) derived rather than assumed. -/
theorem theorem_I_1_6_of_moment_propositions (M : SourceModelData) {A : ℝ}
    (hA : 0 < A) (hβ : 0 < (M.betaCrit : ℝ))
    (hsub : M.SubcriticalFiniteMean)
    (hfin : ∀ᵐ ω ∂M.criticalLaw, clusterVol ω (0 : M.V) ≠ ⊤)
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
  obtain ⟨C, hC, hI35⟩ := exists_restoration_I35 M (by exact_mod_cast hβ) hsub hfin
  exact theorem_I_1_6_of_source_propositions M hA hC hβ hsub hfin hI35 h1 hρ h420

/-- The existential frozen-anchor shape, with the restoration estimate derived. -/
theorem theorem_I_1_6_shape_of_moment_propositions (M : SourceModelData) {A : ℝ}
    (hA : 0 < A) (hβ : 0 < (M.betaCrit : ℝ))
    (hsub : M.SubcriticalFiniteMean)
    (hfin : ∀ᵐ ω ∂M.criticalLaw, clusterVol ω (0 : M.V) ≠ ⊤)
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
  ⟨A, hA, theorem_I_1_6_of_moment_propositions M hA hβ hsub hfin h1 hρ h420⟩

/-- The same with Proposition I.4.15 in its printed normalisation `E|K|² ∼ A₂ r^{3α}`; the
resulting size-biased constant is `A₂/(α/β_c)`. -/
theorem theorem_I_1_6_of_printed_I415_norestoration (M : SourceModelData) {A₂ : ℝ}
    (hA₂ : 0 < A₂) (hβ : 0 < (M.betaCrit : ℝ))
    (hsub : M.SubcriticalFiniteMean)
    (hfin : ∀ᵐ ω ∂M.criticalLaw, clusterVol ω (0 : M.V) ≠ ⊤)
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
  exact theorem_I_1_6_of_moment_propositions M (A := A₂ / (M.α / (M.betaCrit : ℝ)))
    (div_pos hA₂ hc) hβ hsub hfin h1 hρ h420

end PercLib.CriticalLRP.SmxM7

#print axioms PercLib.CriticalLRP.SmxM7.theorem_I_1_6_of_moment_propositions
#print axioms PercLib.CriticalLRP.SmxM7.theorem_I_1_6_shape_of_moment_propositions
#print axioms PercLib.CriticalLRP.SmxM7.theorem_I_1_6_of_printed_I415_norestoration
