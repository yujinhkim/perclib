# Displacement and gyration moments: exact identities and uniform bounds

`Analysis/GyrationMoments/Defs.lean` starts the §I.5 spatial-moment analysis
with input the paper actually uses: the infinite-volume spatial moment and the
two-point function of the normalized cutoff law.

## Exact identities

For any countable vertex set, any Bernoulli edge profile and any nonnegative
(extended-real) weight, `lintegral_tsum_indicator_cluster` proves by Tonelli's
theorem that
`∫ Σ_{y∈K_o} w(y) = Σ_y w(y) τ(o,y)`.

`displacementMoment_eq_tsum` evaluates the even spatial power
`Σ_{x∈K_0} ‹x,u›^(2p)` as the two-point sum with that weight. There is also a
real-valued form, a definitional identification with production's
`spatialMomentENN`, a first-moment consistency check at `p = 0`, and the exact
gyration numerator and ratio formulas. `xi2sq_eq_tsum_ratio` expresses the
radius of gyration as the weighted two-point sum divided by the cutoff
susceptibility.

`ofReal_pow_mul_tsum_indicator_le_displacementMoment` controls the far part of
the two-point mass by the displacement moment and needs no summability of that
far part.

## Uniform radius bounds and convergent spatial moments

`Analysis/GyrationMoments/Limit.lean`, accepted after independent review from
`smwzt36y2/m4`, adds the missing converse to the one-sided cutoff comparison.
For monotone extended-nonnegative weights it proves the exact sup/`tsum`
interchange without integrability assumptions, using directed suprema and the
finite-cluster exhaustion. In particular `uncutTwoPointE M y = ⨆_r cutTwoPointE M r y`,
and

```text
gyrationMomentUncut M = ⨆_r gyrationMoment M r
```

for every model, with `Tendsto (gyrationMoment M) atTop (𝓝 gyrationMomentUncut M)`.
The new `displacementMomentUncut M p u` has the same supremum and limit statements
for every even displacement moment. The real-valued limits additionally require
finiteness of the uncut numerator. Consequently a radius-uniform finite cutoff
bound on either numerator exists exactly when its uncut numerator is finite;
this does not establish that finiteness for a canonical lattice.


`cutTwoPointE_mono` and `gyrationMoment_mono` record monotonicity in the cutoff
radius. `cutTwoPointE_le_uncut` and `gyrationMoment_le_uncut` bound every cutoff
numerator by the uncut critical one. Even the radius-supremum is controlled by
that uncut moment. Thus *if* the uncut gyration numerator is finite, every
cutoff numerator has one radius-independent bound.

The one-sided bounds alone did not imply convergence or uncut finiteness. The
new exact supremum identity supplies the converse route; it still does not
supply finiteness of the uncut spatial moment for the canonical lattice.

## A useful obstruction

The profile arising from the uncut power law on a unit-volume ball produces a
coefficient different from Proposition I.5.2's `α/(2−α)` unless
`α(d+1) = 2`. The kernel-checked algebra is an obstruction to substituting that
profile into the proof, not a counterexample to the proposition. The cutoff
spatial two-point function or its ODE is what must be estimated.

## What remains open

This package does not prove Lemma I.5.7 (the gyration ODE), its required signed
cancellation, two-point asymptotics, Proposition I.5.2, or any superprocess
limit. All 23 audited exports use the standard three Lean axioms. The integrated
module builds with `--wfail` under its production import.

## Near/far decomposition for I.5.11

`Analysis/GyrationMoments/NearFar` supplements those tools with the near/far step at the actual
cutoff law. It splits the first moment by squared Euclidean radius and proves the inequality
$R^{2p}(\chi/2)\le E\sum_{x\in K}(\sum_i x_i^2)^p$ under the explicit premises that the near mass
is finite and is at most $\chi/2$. The expectation-to-two-point sum conversion is proved, not
assumed, and cancellation in ENNReal is correctly guarded by finiteness.

I.5.11 still needs the HD+ near-mass estimates and first-moment asymptotic needed to choose the
radius with $2N_R\le\chi$, the Case-2 and Case-3 radius/constant calibration, and the logarithmic
final bounds. This is a bounded proof component, not completed spatial-moment asymptotics and not
a generic homogeneous-kernel replacement for the canonical model.

## Actual HD+ near-mass controls for I.5.11

`Analysis/GyrationMoments/NearMass` supplies the source proof's preceding inequalities rather than
just the generic near/far algebra. The first step bounds the genuine cutoff near mass by an uncut
critical source-ball sum. Next, $\dot y(y,y)\le R^2$ gives $\|y\|_\infty\le R$ and
$\rho(y)\le\mathrm{srcUpperConst}\,R$, and $y$ belongs to a source ball of radius
$2\,\mathrm{srcUpperConst}\,R$. These norm factors are not silently normalized away.

For the HD+ Case-2 estimate $P_{\beta_c}(x\leftrightarrow y)\le C\rho(x-y)^{-d+2}$ with $d>6$,
the module obtains $N_R\le K(\mathrm{srcUpperConst}\,R)^2$. Literal Case 3 (`Case3HD`, $d=6$,
$\alpha=2$) gives $N_R\le K(\mathrm{srcUpperConst}\,R)^2/\log(\mathrm{srcUpperConst}\,R)$ for
$2\le\mathrm{srcUpperConst}\,R$, and $N_R\le KR^2/\log R$ for $1<R$, so the logarithm is positive.
The assumptions are the HD+ input estimates, not new theorems at every canonical model.

Because these are real near-mass controls at the intended cutoff law, I.5.11 is now PARTIAL. It
does not yet supply Proposition I.4.2's first-moment comparison or a radius satisfying
$2N_R\le\chi$; the calibration $R=cr^{α/2}$ in Case 2 or $R=cr\sqrt{\log r}$ in Case 3 and the
logarithmic asymptotics all remain open. In particular, the literal Case 3 assumption is not
being claimed instantiated or silently replaced by a large-distance hypothesis.

## Radius calibration for I.5.11

`Analysis/GyrationMoments/Radius` turns the near-mass upper bounds into the source's actual radius
choices. In Case 2, `R=cr^(α/2)` and a sufficiently small `c` make `2N_R≤χ`; in Case 3,
`R=cr√(log r)` with `√r≤R` makes the logarithmic correction cancel at the price of a factor two.
The same calculations yield the exact cutoff-cluster lower moment orders for every natural `p`.
The result proves the required endpoint conditions and finite ENNReal conversions rather than
silently treating `R=1` or `R=0` as admissible. The first-moment lower comparison is reduced to a
global one by shrinking its constant on the bounded initial interval. **Important limitation:**
the spatial-moment conclusions hold only beyond an explicit large-radius threshold. Supplying the
initial interval and instantiating the first-moment/Case3HD hypotheses remain open, so I.5.11 does
not become FULL.

## Small-radius obstruction after the eventual bounds

`Analysis/GyrationMoments/SmallRadius` subsequently proves that the exact
power-law witness with normalized norm `2‖·‖∞` has zero cutoff kernel and zero
positive radial spatial moments at every `r ≤ 2`. It therefore refutes the
literal positive all-radius lower bounds on that witness, including Case 3 at
`r = 3/2` where the logarithm is positive. This does not establish every HD+
premise on the witness, does not contradict the eventual bounds above, and is
not a declaration that Hutchcroft's lemma is false. An edge-derived positive
summand for every radius above two is proved under positive critical intensity.
See [the integration note](CRITICAL_LRP_SMX434DKV.md). The initial interval and
instantiating first-moment/HD inputs remain open, and I.5.11 remains PARTIAL.

## Case-2 decomposition for the weighted triangle

`Analysis/GyrationMoments/WeightedTriangle/Basic` proves a genuine near/far
component of Lemma I.5.12: the literal cutoff squared-Euclidean weighted
triangle is bounded by an explicit near-kernel sum and the exact cutoff first
moment times the far factor. The uncut twofold-convolution estimate is derived
from the stated HD two-point hypothesis. Full near-regime estimates, radius
optimization, Case 3, and the second shifted sum remain open. See
[the I.5.12 scope note](CRITICAL_LRP_I512.md).
