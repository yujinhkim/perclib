# Range-supported I.5.8 moment inputs and untruncated derivative package

## The geometric bridge

`Analysis/GyrationMoments/I58MomentInputs/Basic.lean` proves the missing
ordinary-moment to second-displacement-moment implication through bounded
range, not through a definition or an ordinary-moment wrapper.

At the actual loop-safe cutoff `M.cutLaw r`,
`ae_open_edge_dist_le` shows that almost surely every open bond has source
length at most `r`. On a finite cluster, a simple path has distinct support,
so its number of vertices is at most `|K|`; triangle inequalities for the
source norm give

$$\|x\|\le r|K|.$$

Finite-dimensional norm equivalence supplies `C ≥ 0` with
`dot (toVec x) u ^ 2 ≤ C M.S.ρ (toVec x) ^ 2`. For every configuration,
including infinite clusters handled separately in native `ℝ≥0∞`,

$$\sum_{x\in K}\langle x,u\rangle^2
 \le \operatorname{ofReal}(Cr^2+1)|K|^3.$$

The extra `1` keeps the constant strictly positive so the infinite-cluster
case is valid in ENNReal. On finite clusters, conversion to real is guarded by
`clusterVol ≠ ⊤`; no zero infinite-value convention is used.

`displacementMoment_one_le` integrates this pointwise estimate to prove

$$M2.displacementMoment(1,r,u)
 \le \operatorname{ofReal}(Cr^2+1)\,M.cutMoment(3,r).$$

Consequently a finite ordinary third moment gives full second-displacement
finiteness, and the already proved all-order ordinary cutoff inequalities
reduce that to `M.cutMoment 1 r ≠ ⊤`. Alternative inputs are supplied for a
normalized first-moment asymptotic and for strictly subcritical first-moment
finiteness at positive critical intensity. These are actual full spatial
moments at the actual `M.cutLaw`; they are not renamed ordinary moments.

## Integrability of the I.5.8 remainder observables

The cube-window remainder is bounded directly by `M.cutMoment 3 r`. The mixed
window/spatial remainder is bounded by
`ofReal(C*r^2+1) * M.cutMoment 5 r`. Hence
`i58_remainders_ne_top_of_one` discharges both integrability observations
from a finite first cutoff moment. These are nonnegative global majorants,
not claims of the signed cancellation or the final leading-order error
estimates.

## Untruncated FTC/a.e. package

`exists_secondDisplacementMoment_flux_package_of_subcritical_first` proves
interval integrability of the actual `spatialFluxLimitENN` real shadow, the
integrated flux identity, and the almost-everywhere derivative on off-corner
compact windows. `exists_ae_hasDerivAt_secondDisplacementMoment_of_subcritical_first`
records the a.e.-only specialization.

Their only model inputs beyond `M` are positive `β_c` and constructive
strictly subcritical first-moment finiteness. The proved domination facts
about the source's actual `ε(r)` cutoff supply all ordinary moments at the
common right endpoint `R+1`, and the new geometric bridge supplies the full
displacement moment at precisely the same endpoint. All window/exhaustion,
off-corner, `a≤b`, `uIcc` and a.e. quantifiers remain. No differentiability at
every attained radius is asserted, and no finite-window law replaces the
uncut-limit source cutoff.

This does not identify that canonical flux with the expanded (I.5.3) source
expression or supply the remaining signed/covariance estimates. The sharpness
inputs are genuine, not inferred from zero percolation. Progress here removes
previously duplicated full-moment assumptions; it does not complete the
displayed I.5.2 estimate or FULL Lemma I.5.8. No ledger promotion follows.

## Verification

The source was independently rebuilt under Lean 4.35.0 with all required
warning-as-error, no-auto-implicit and Mathlib-standard-set flags. The
production Basic/Audit modules also compile. All seventeen principal reports
use only `propext`, `Classical.choice`, and `Quot.sound`.
