/-
# Canonical positivity handoff for Proposition I.3.1

The general all-natural volume-tail theorem retains positivity of the uncut
full-law tail as an explicit premise. For the positive-intensity power-law
lattice law this premise is proved by `volumeLaw_nat_tail_pos_lrKernel`.
This module supplies the corresponding canonical-law wrapper without changing
any of the other hypotheses or the conclusion.
-/

module

public import PercLib.CriticalLRP.Analysis.VolumeTailAllN
public import PercLib.CriticalLRP.Analysis.VolumeTailLatticePositivity

/-!
# Canonical positivity handoff for Proposition I.3.1

The generic uncut volume-tail theorem retains a positivity premise on the first finitely many
cluster sizes.  This module specializes it to positive-intensity power-law lattice laws and
discharges that premise using a positive simple path, while retaining all other hypotheses.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology BigOperators

noncomputable section

namespace PercLib.CriticalLRP.Analysis.I32

/-- Proposition I.3.1 at a positive-intensity power-law lattice uncut law.
The positivity needed for the finite initial range is derived from a nonzero
lattice direction; all remaining inputs are exactly those of
`proposition_I_3_1_nat_of_restoration`. -/
theorem proposition_I_3_1_nat_of_restoration_lrKernel
    (d : ℕ) (kernelAlpha : ℝ) {β : NNReal} (hβ : 0 < β)
    (v : Fin d → ℤ) (hv : v ≠ 0)
    {π : ℝ → Sym2 (Fin d → ℤ) → unitInterval}
    {f g : ℝ → ℝ} {B C a q c Dbl α : ℝ}
    (hρπ : ∀ r e, π r e ≤
      bernoulliEdgeProb (lrKernel d kernelAlpha) (lrKernel_nonneg d kernelAlpha) β e)
    (hB : 0 < B) (hC : 0 < C) (hc : 0 < c) (hcC : c ≤ C)
    (ha : 0 < a) (hq : 0 < q) (hDbl : 0 < Dbl) (hα : 0 < α)
    (hfin : ∀ᵐ ω ∂edgeMeasure
      (bernoulliEdgeProb (lrKernel d kernelAlpha) (lrKernel_nonneg d kernelAlpha) β),
      clusterVol ω (0 : Fin d → ℤ) ≠ ⊤)
    (hL1 : ∀ r : ℝ, 1 ≤ r → Integrable (fun x : ℝ => x) (volumeLaw (π r) 0))
    (hmeanLower : ∀ r : ℝ, 1 ≤ r → a * r ^ α ≤ mean (volumeLaw (π r) 0))
    (hmeanUpper : ∀ r : ℝ, 1 ≤ r → mean (volumeLaw (π r) 0) ≤ B * r ^ α)
    (hband : ∀ r : ℝ, 1 ≤ r →
      q ≤ (sizeBiasedBaseLaw (volumeLaw (π r) 0)
        (Icc (c * f r) (C * f r))).toReal)
    (hTail : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 1 ≤ r →
      (sizeBiasedBaseLaw (volumeLaw (π r) 0) (Iic (δ * f r))).toReal ≤ η)
    (hD : ∀ r : ℝ, 1 ≤ r → ∀ x : Fin d → ℤ,
      (∑' y : Fin d → ℤ, ENNReal.ofReal
        ((shiftProb
          (bernoulliEdgeProb (lrKernel d kernelAlpha) (lrKernel_nonneg d kernelAlpha) β)
          (π r) (s(x, y)) : unitInterval) : ℝ)) ≤ ENNReal.ofReal (C * r ^ (-α)))
    (hG : ∀ h : NNReal, ∀ y : Fin d → ℤ,
      ghostHits
        (bernoulliEdgeProb (lrKernel d kernelAlpha) (lrKernel_nonneg d kernelAlpha) β) h y ≤
      ghostHits
        (bernoulliEdgeProb (lrKernel d kernelAlpha) (lrKernel_nonneg d kernelAlpha) β) h 0)
    (hf : ∀ r : ℝ, 1 ≤ r → 0 < f r)
    (hgmono : Monotone g) (hgpos : ∀ x : ℝ, 0 < x → 0 < g x)
    (hdouble : ∀ x : ℝ, 1 ≤ x → g (2 * x) ≤ Dbl * g x)
    (hgAtTop : Tendsto g atTop atTop) (hgf : ∀ x : ℝ, 0 < x → f (g x) = x) :
    ∃ Kl Ku : ℝ, 0 < Kl ∧ 0 < Ku ∧
      ∀ n : ℕ, 1 ≤ n → Kl * (g (n : ℝ)) ^ α / n ≤
          (volumeLaw
            (bernoulliEdgeProb (lrKernel d kernelAlpha) (lrKernel_nonneg d kernelAlpha) β)
            (0 : Fin d → ℤ) (Ici (n : ℝ))).toReal ∧
        (volumeLaw
            (bernoulliEdgeProb (lrKernel d kernelAlpha) (lrKernel_nonneg d kernelAlpha) β)
            (0 : Fin d → ℤ) (Ici (n : ℝ))).toReal ≤ Ku * (g (n : ℝ)) ^ α / n := by
  exact proposition_I_3_1_nat_of_restoration
    (πinf := bernoulliEdgeProb (lrKernel d kernelAlpha) (lrKernel_nonneg d kernelAlpha) β)
    (o := (0 : Fin d → ℤ)) (D := 0)
    hρπ hB hC hc hcC ha hq hDbl hα hfin hL1 hmeanLower hmeanUpper hband hTail hD hG
    hf hgmono hgpos hdouble hgAtTop hgf
    (volumeLaw_nat_tail_pos_lrKernel d kernelAlpha hβ v hv hfin)

end PercLib.CriticalLRP.Analysis.I32

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.Analysis.I32.proposition_I_3_1_nat_of_restoration_lrKernel
