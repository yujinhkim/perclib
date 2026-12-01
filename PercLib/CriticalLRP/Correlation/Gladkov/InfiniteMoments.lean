/-
Coordinator integration of the countable native Gladkov input into its
existing I.2.8 consumers. Reviewed at production base
`deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.InfiniteAssembly
public import PercLib.CriticalLRP.Correlation.Gladkov

/-!
# Native mixed-moment consequences of the completed Gladkov input

The original I.2.8 proof assumed `GladkovInput` while keeping root independence
explicit.  That named input is now constructed from proofs for every countable
native bond profile.  This module specializes both the abstract and loop-safe
cutoff mixed-moment estimates; neither supplies moment finiteness.
-/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov

open MeasureTheory Set PercLib.Percolation.Bond PercLib.CriticalLRP
open PercLib.CriticalLRP.CutoffKernel PercLib.CriticalLRP.CutoffLimit
open scoped ENNReal NNReal

/-- I.2.8 with its formerly external Gladkov input discharged. Root independence,
which is still required by the proof, remains an explicit hypothesis. -/
theorem mixed_moment_le_of_gladkov_native {V : Type*} [Countable V]
    (π : Sym2 V → unitInterval) (x : V)
    (hroot : ∀ z, chi π z = chi π x) (W : Finset V) :
    (∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) *
      (((cluster ω x ∩ (W : Set V)).encard) : ℝ≥0∞) ∂(law π)) ≤
      (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * chi π x *
        ((W.card : ℝ≥0∞) *
          (∫⁻ ω, ((cluster ω x ∩ (W : Set V)).encard : ℝ≥0∞) ∂(law π))) ^
            (1 / 2 : ℝ) :=
  mixed_moment_le_of_gladkov π x hroot (gladkovInput_native π x) W

/-- The cutoff I.2.8 specialization no longer requires a Gladkov argument.
The `AntitoneOn` kernel premise and product-law translation invariance are
unchanged. -/
theorem mixed_moment_le_of_gladkov_cutoff_native {d : ℕ} {K : ℝ → ℝ}
    (hK : AntitoneOn K (Set.Ioi 0)) (r : ℝ) (β : NNReal) (x : Fin d → ℤ)
    (W : Finset (Fin d → ℤ)) :
    (∫⁻ ω, ((PercLib.CriticalLRP.cluster ω x).encard : ℝ≥0∞) *
      (((PercLib.CriticalLRP.cluster ω x ∩ (W : Set (Fin d → ℤ))).encard) : ℝ≥0∞)
      ∂(longRangeMeasure (CutoffKernel.cutoffSymKernel K d r)
        (fun e => cutoffSymKernel_nonneg' hK d r e) β)) ≤
      (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, ((PercLib.CriticalLRP.cluster ω x).encard : ℝ≥0∞)
          ∂(longRangeMeasure (CutoffKernel.cutoffSymKernel K d r)
            (fun e => cutoffSymKernel_nonneg' hK d r e) β)) *
        ((W.card : ℝ≥0∞) *
          (∫⁻ ω, (((PercLib.CriticalLRP.cluster ω x ∩ (W : Set (Fin d → ℤ))).encard) : ℝ≥0∞)
            ∂(longRangeMeasure (CutoffKernel.cutoffSymKernel K d r)
              (fun e => cutoffSymKernel_nonneg' hK d r e) β))) ^ (1 / 2 : ℝ) :=
  mixed_moment_le_of_gladkov_cutoff hK r β x
    (gladkovInput_native
      (bernoulliEdgeProb (CutoffKernel.cutoffSymKernel K d r)
        (fun e => cutoffSymKernel_nonneg' hK d r e) β) x) W

end PercLib.CriticalLRP.Correlation.Gladkov

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.Correlation.Gladkov.mixed_moment_le_of_gladkov_native
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.mixed_moment_le_of_gladkov_cutoff_native
