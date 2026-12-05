module

public import PercLib.CriticalLRP.VolumeMoments.I410.Model

/-!
# The first volume-window error of Lemma I.5.7

The definition is the literal real-valued shadow of the first error ratio in the
proof of Lemma I.5.7, Cases 1 and 2.  `E1Sign.connMass` is the genuine critical
cutoff expectation `E_{β_c,r}[|K|² |K ∩ B_r|]`; no finite-window law, replacement
kernel, or truncated moment is introduced.
-/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

open PercLib.CriticalLRP

/-- The first error ratio in Lemma I.5.7:
`r² E_{β_c,r}[|K|² |K ∩ B_r|] / (r^(d+2) (E_{β_c,r}|K|)²)`.

The radius power is `Real.rpow`, so the exponent `d + 2` has its source meaning.
The genuine `connMass` numerator is identified with the explicit cutoff integral
in `i57FirstVolumeWindowError_eq_lintegral` in `Main.lean`. -/
def i57FirstVolumeWindowError (M : SourceModelData) (r : ℝ) : ℝ :=
  r ^ 2 * (E1Sign.connMass M r).toReal /
    (r ^ ((M.d : ℝ) + 2) * (M.cutMoment 1 r).toReal ^ 2)

end PercLib.CriticalLRP.Orchestration.SourceModelData
