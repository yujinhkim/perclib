# Proposition I.5.30 — independent source-fidelity audit

## Verdict

**PARTIAL, not FULL.** This packet checks the precise quantifier, edge, coefficient,
and kernel conventions and supplies two independently executable counterexamples
to false density intermediates in the TeX. It does **not** prove both all-tree
recurrence displays, does not discharge A's edge-replaced/local-majorant inputs,
and does not promote the source row.

## Sources and artifacts checked

- Hutchcroft, arXiv:2508.18807v1, production TeX lines 2621–2713 for I.5.30,
  lines 2100–2205 for I.5.16–I.5.20, and the supplied PDF with SHA256
  `c6fa1e85ebe807d99d03417030eb6b6b8e153bd4b357b60c4e6538cc921e22a3`.
- Production revision `02feb43807cc159ad3ae2fb37bae8b8dfab7a480` plus accepted
  integrations, Lean 4.35.0, read-only.
- `Analysis/TreeRecurrence/{Basic,Scaling}`, `LevyScaling`,
  `LevyTransition/SourceNorm/*`, `I535/Measure`, and
  `BrownianStoppedDensity/Basic`.
- Accepted `smx6ll0z1/m3/Basic.lean` and its incorporated fixed-time and strong
  time-space derivative packages.

## Confirmed source conventions

For a tree on `{0,...,k}`, `orderedEdges` contains each adjacency once, oriented
by `i < j`; a tree has exactly `k` such edges. After differentiating the scaled
constant diagram, the left coefficient is `p+a*k`, where `a=2` in the Brownian
branch and `a=alpha` in the stable branch. The product rule gives one summand
per ordered edge. The replacement is respectively

- `2 (κ * κ)`, or
- `alpha (κ * 1_B * κ)`.

Thus `c` in `spatial_recurrence_of_scaling` correctly plays both roles: it is the
scaling exponent per edge and the scalar in the derivative kernel. The source's
final references to (I.5.47)/(I.5.48) mean (I.5.38)/(I.5.39). The product in
(I.5.39), and another product later in the scaling proof, must run to `k`, not
the printed `n`.

The raw unit-ball convolution needs the source unit-volume normalization:
integrating I.5.19 over space gives `alpha Vol(B) lambda^(-alpha-1)`, which agrees
with I.5.20 precisely when `Vol(B)=1`. Production `SourceNormData.unitBall_volume`
supplies this fact. For arbitrary Haar `mu`, the accepted `hball` hypothesis is
therefore substantive; conversion between `mu.restrict B` and raw Lebesgue
convolution must retain the Haar-scalar factor.

## New counterexample 1: an intermediate stopped-kernel equality is false

In the proof after the correct transition-density scaling identity, the TeX writes
for every positive `lambda`

```
κ(x) = ∫ exp(-t) lambda^(-d) p_t^1(0,lambda^(-1)x) dt = ...
```

The first equality is false. Take one-dimensional Brownian motion with variance
`t`, `lambda=2`, and `x=0`. Its stopped density is
`κ(x)=exp(-sqrt(2)|x|)/sqrt(2)`; in particular, direct integration gives
`κ(0)=sqrt(2)/2`. The displayed right side is `κ(0)/2=sqrt(2)/4`.

`Basic.lean` does not merely rely on this closed form. It proves
`realBrownianResolventDensity_zero_pos` from the full positive-time heat
integral, then proves `source_intermediate_stoppedKernel_counterexample`: the
alleged identity would equate a strictly positive number with half itself.

The subsequent/final formula is the correct one:

```
κ(x) = lambda^(d-a) ∫_(0,infty) exp(-lambda^(-a)s)
       p_s^lambda(0,lambda*x) ds,   a=min(alpha,2).
```

Production `stoppedKernel_eq_of_transition_scaling` proves precisely this
correct version from the process scaling identity. The false first intermediate
is unnecessary and must not be introduced as a hypothesis.

## New counterexample 2: the earlier Levy-density prefactor is false

The first display after I.5.18 has prefactor `lambda^(d-alpha)` multiplying the
unit-cutoff density at `lambda^(-1)x`. Its own subsequent closed form requires
`lambda^(-d-alpha)`, since substituting `s=lambda*u` yields

```
∫_(||x||)^lambda s^(-d-alpha-1) ds
 = lambda^(-d-alpha) ∫_(||x||/lambda)^1 u^(-d-alpha-1) du.
```

At `d=alpha=1`, `lambda=2`, the printed prefactor is `1` while the closed form
requires `1/4`. `source_levyDensity_prefactor_counterexample` proves this in
Lean, and `audit.py` derives the general ratio `lambda^(2d)`. The production
`LevyScaling.lean` header already records this earlier slip, and
`PiLam_eq_smul_map_PiOne` uses the correct density scaling.

## Exact small-tree analytic checks

`audit.py` uses exact symbolic arithmetic and verifies:

- the Brownian one-edge recurrence for even degrees `0,2,4,6,8`, using Gamma(1)
  and Gamma(2) time moments;
- the three-vertex path with weights `x1^2*x2^2`: the original Gaussian-clock
  moment is `7`, edge replacements are `20` and `8`, and `8*7=2*(20+8)`;
- the stable/CFC quadratic one-edge identity with a unit-volume ball. Direct
  layer-cake integration gives variance rate `alpha/(12*(2-alpha))` against ball
  second moment `1/12`, hence
  `(2+alpha)*rate = alpha*(2*rate + 1/12)`.

These checks support the coefficient and normalization reading; they are not
substitutes for the general proof.

## Canonical percolation-limit kernel: remaining identification gap

Definition I.5.16's actual objects are
`sourceStableDisplacementLaw`/`sourceGaussianDisplacementLaw`, with RN representative
`sourceDisplacementDensity`. The source stable measure is
`sourceModelPiOne = sourceNormPiOne sourceModelRadius alpha volume`.
The older `PiOne alpha mu` package uses a literal norm carrier;
`sourceNormPiOne_norm_eq` applies after expressing the source radius as the norm
on a compatible carrier (for example the production `SourceSpace` construction),
but this is not definitional equality on the displayed Euclidean carrier. A final
FULL proof must connect the chosen canonical kernel to the actual source regime
and normalized source norm, rather than silently substituting an arbitrary stable
law. The Brownian branch must likewise retain the covariance identified by
`SourceGaussianRegime`.

## Remaining typed analytic inputs (unchanged)

At the actual parametric stopped kernel `K`, derivative `D`, monomial weights `P`,
and `piLebesgue d k`, the consumer still needs:

```lean
hF_int : Integrable (parametricIntegrand G K P 1) (piLebesgue d k)
hR_int : ∀ e ∈ orderedEdges G,
  Integrable (parametricReplacedIntegrand G K D P e 1) (piLebesgue d k)
h_lipsch : ∀ᵐ x ∂piLebesgue d k,
  LipschitzOnWith (Real.nnabs (bound x))
    (fun t => parametricIntegrand G K P t x) s
h_bound_int : Integrable bound (piLebesgue d k)
```

with a genuine set `s ∈ 𝓝 1`, plus pointwise kernel derivatives away from zero
edge hyperplanes. A strong spatial `L¹` derivative alone does not supply those
pointwise/product domination inputs. No majorant should be added as a final
source premise, and joint MGF cannot be inferred from marginal moments.

## Verification

`build.sh` runs the required focused strict command on `Basic.lean`:

```
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true Basic.lean
```

and executes `audit.py`. `build.log` records only `propext`, `Classical.choice`,
and `Quot.sound` in all three `#print axioms` reports. There is no `sorry`,
`admit`, `native_decide`, custom axiom, finite-window substitute,
`cutoffPiFamily`, `disjSet`-for-`apartSet`, or `toReal`-top shortcut. No git,
workflow, dependency, mirror, toolchain, or production file was modified, and no
package-wide/concurrent full build was run.


## Production integration

The source-side counterexamples are at `LevyAnalysis/I530SourceIntermediateCounterexamples.lean`. This keeps them visible as errata rather than weakening the final recurrence-proving obligations or claiming FULL I.5.30. The independent build repeats the strict command and the standard-axiom audit.
