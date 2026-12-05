# Source comparison: Lemma I.4.10 (paper p. 38)

## Verdict

**FULL for Lemma I.4.10.** The final theorem is
`PercLib.CriticalLRP.LemmaI410.tendsto_cutE1_of_hydro`. At an arbitrary normalized
`Orchestration.SourceModelData M`, it takes exactly

```
hsub : M.SubcriticalFiniteMean
hd   : (M.d : ℝ) = 3 * M.α
hH   : Hydro M
```

and concludes

```
Tendsto (PivotFlux.cutE1 M) atTop (𝓝 0).
```

This is the complete printed statement: `d = 3α` and the hydrodynamic condition
imply `𝓔₁,r → 0`. The conclusion uses the actual infinite-lattice critical
cutoff law and the source's covariance defect, not a finite-window or substitute
carrier. Only the named phase-transition input `SubcriticalFiniteMean` is
retained; it is not proved here.

There is no positivity premise on `β_c`, no uncut critical-mean divergence
`htop`, no finite critical mean, no I.4.9 bound or first-moment asymptotic, and
no AC, a.e.-ODE, error-majorant, measurability, HD, hierarchical, process, or
ODE-solution premise. In particular, no `hac`, `hae`, `herr`, arbitrary `η`, or
`hSm` survives in the final theorem.

Production is revision `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0.
The source is arXiv:2508.18807v1, Lemma I.4.10 and displays (I.4.9)--(I.4.10).
No source conclusion, cutoff measure, or error carrier was changed.

## Proof of the variable-intensity analytic input

`Basic.lean` and `Defs.lean` contain the validated arbitrary-intensity integrated
Russo development from direction A, with the required covariance identities and
the I.4.10 data appended. Its theorem
`I49AllSubcritical.ac_ae_cutMassRealAt_ode_of_moments` proves, at the actual law
for every arbitrary `β` and every positive tail:

* compact absolute continuity of `cutMassRealAt M β`, using the integrated
  primitive identity and corner-radius gluing;
* almost-everywhere standardized differentiation with derivative
  `(1-cutErrorAt) β r^(-α-1) M₁²`.

The proof uses finite-edge Russo increments, countable mass transport, summed
infinite-lattice flux, interval integrability, and closed-interval continuity.
Attained-radius two-sided differentiability is not asserted. The primitive is
glued across the finite corner set. This discharges every analytic `hac`/`hae`
input of the I.4.10 assembly. Moment finiteness is obtained from `hsub`, up to
and including `β_c`; it is not supplied as a new hypothesis.

Only that analytic interface is used by I.4.10. Other I.4.9 declarations in the
reused development are auxiliary and are **not** promoted by this document.

## Proof of the uniform marginal error

`Arbitrary.lean` adds the previously missing probabilistic estimate without
using I.4.9.

1. The maximum-cluster functional is increasing, and stochastic domination in
   the actual cutoff family proves `M_{\beta,r} ≤ M_{\beta_c,r}` for `β ≤ β_c`.
2. The tree inequality gives `M₄(β,r) ≤ 15 M₁(β,r)^7`, and Cauchy--Schwarz gives
   `connMassAt ≤ √M₄ √interSecondAt` at the same arbitrary law.
3. Universal tightness is instantiated at the arbitrary cutoff law, then edian
   monotonicity gives
   `interSecondAt ≤ momentConst 1 1 · M_r · M₁(β,r)`.
4. Sharpness proves the required finiteness before every `toReal` conversion,
   including the critical endpoint by strict cutoff domination.
5. Lemma I.4.7 supplies the sign and connected-mass upper bound for
   `cutE1At(β,r)` at all `β ≤ β_c`.

Write `Q(β,r) = M₁(β,r).toReal / ((α/β) r^α)` and

```
marginalDriver(r) = (√M_r/r^α) · (r^d/|B_r|).
```

The proved normalized estimate, uniform for `β_c/2 ≤ β ≤ β_c` and `r ≥ 1`, is

```
cutE1At(β,r) ≤ √(15 C) (2α/β_c)² · marginalDriver(r) · Q(β,r)².
```

Consequently, `exists_uniform_cutErrorAt_add_delta` gives

```
|cutErrorAt(β,r)| ≤ δ₀(r) + δ₁(r) Q(β,r)^(2 : ℝ)
```

with `δ₀ = |cutE0|` and

```
δ₁(r) = √(15 C) (2α/β_c)² |1-cutE0(r)| marginalDriver(r).
```

Both coefficients tend to zero under `d = 3α` and `Hydro`. The composite-error
proof uses the exact identity
`cutErrorAt = cutE0 + (1-cutE0) cutE1At`, not an error-shaped assumption.
There is no relevant special norm representative or `ℓ∞` substitution.

The older artifact's stronger normalized `η(r) r^(-3α/2) Q^(3/2)` requirement is
not manufactured from the weaker tightness estimate. The new proof instead uses
the valid quadratic estimate. It does not assume I.4.9's `q = 3/2` bound, a
factor-two first-moment estimate, or a first-moment asymptotic.

## Additive corner-safe bootstrap

`TailBootstrap.lean` and `AdditiveBootstrap.lean` prove the uniform subcritical
threshold and critical left-limit bound for

```
|e(β,r)| ≤ δ₀(r) + δ₁(r) Q(β,r)^q
```

where `δ₀,δ₁ → 0`. No monotonicity or continuity of an auxiliary `η` is needed.
The proof tests at `r₀(β)/2`, making the scale factor exactly `2`, and applies
the corner-safe ODE comparison on the resulting tail. The error majorant is
required only locally on that tail. The critical bound follows by the proved
extended-real left continuity of the cutoff mean.

`Capstone.lean` constructs the minimal subcritical sharpness thresholds and
obtains the eventual critical bound `M₁ ≤ (2α/β_c)r^α`. It then uses the
established critical fourth-moment/tightness estimate and the actual Hydro
median driver to prove `cutE1 → 0`. The median conclusion is never confused
with a first-moment limit.

Finally, `Final.tendsto_cutE1_of_hydro` instantiates compact AC and the a.e. ODE
using `ac_ae_cutMassRealAt_ode_of_moments`, rather than retaining them as
premises. Positivity and left continuity uses a separate proved endpoint
finiteness argument; no `toReal ⊤ = 0` inference is made.

## Zero critical intensity

The final theorem does not assume `0 < β_c`. In the zero-intensity case,
`ZeroBeta.lean` evaluates the law as the point mass at the empty configuration
and proves, for every `r > 0`,

```
cutMoment p r = 1,
pairMass r = |B_r|,
connMass r = 1,
cutE1 r = 1 / |B_r|.
```

Lattice-ball divergence therefore gives `cutE1 → 0` directly. The positive
intensity branch uses the bootstrap above.

## Source reconciliation

The literal every-radius two-sided Russo derivative is replaced only as a proof
device by compact AC, an a.e. derivative, and closed-interval corner gluing.
This is the attained-radius reconciliation used by the source analysis, not a
change to Lemma I.4.10's conclusion or hypotheses.

The paper's eventual bootstrap bound is passed to `β = β_c` with the sharp
constant `2α/β_c`; the auxiliary final displayed `β` denominator is handled by
the continuous left limit. The proof uses the valid quadratic normalized error
instead of asserting an unsupported stronger majorant. This changes only the
proof's constant/scalar bookkeeping, not the source statement.

No finite-window substitute, `cutoffPiFamily`, `disjSet`-for-`apartSet`,
`toReal`-top shortcut, invented AC/ODE/HD/asymptotic process premise,
`native_decide`, custom axiom, `sorry`, or `admit` occurs.

## Verification

`./build.sh` sequentially checks all 15 modules: `Defs`, `Basic`, `Scalar`,
`Model`, `Assembly`, the four original corner modules, `TailBootstrap`,
`AdditiveBootstrap`, `Arbitrary`, `Capstone`, `ZeroBeta`, and `Final`, followed by
`Audit.lean`. Every module uses exactly

```
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true
```

with staged outputs under `.scratch/build`. The complete focused rebuild and
expanded axiom audit pass. Every printed theorem, including the final
`tendsto_cutE1_of_hydro`, depends only on `propext`, `Classical.choice`, and
`Quot.sound`.


## Production integration

The arbitrary-intensity core is shared at `Analysis/Cutoff/AllSubcritical/{Defs,Basic}.lean`; the I.4.10-specific chain is under `VolumeMoments/I410/`. The same core can be consumed by a later I.4.9 integration without duplicating declarations. The package-target build repeats the ordered validation in production.
