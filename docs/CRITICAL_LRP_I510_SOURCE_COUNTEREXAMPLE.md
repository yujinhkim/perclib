# I.5.10: source comparison and rigorous obstruction

## Verdict

The complete printed row **does not merit FULL**; the accepted packet shows that it is false as stated. This overlay proves a counterexample at
the actual infinite-volume cutoff law, rather than failing to bridge a finite estimate. The
finite-host three-partition theorem remains valid and explains the term omitted by the
printed two-alternative display.

Production was read at `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, with Lean 4.35.0.
No production, mirror, dependency, toolchain, or git file was edited.

## Printed statement and ledger

The source at `paper-tex.txt:1819-1828` states that a universal `C` makes

```
P(x,y,z,w all connected)^2 <= C max {
  P(x<->y<->z) P(z<->w) P(x<->y<->w),
  P(x<->y<->z) P(y<->w) P(x<->z<->w) }
```

valid for all lattice points and all `beta,r >= 0`. Lemma I.5.10 supplies no proof here; its
preceding footnote defers the higher Gladkov argument to paper II. It is used immediately
in the second-order gyration calculation in the proof of Lemma I.5.7, Case 2.

The coverage ledger classifies the row NOT FORMALIZED. It records the completed native
finite-host bound with three ordered partition shapes and says that neither the literal
infinite-lattice statement nor the two-shape reduction follows. The present counterexample
is stronger: it identifies why that requested two-shape conclusion cannot be exported as
stated.

## Actual model used in Lean

`I510Cutoff/Basic.lean` uses `Witness.sourceModelWitness` with `d=1` and arbitrary `alpha>0`.
This has the source normalization: the norm `2 ||.||_infinity` has unit-volume unit ball, and
its radial profile has derivative `r^(-1-alpha-1)`. The strictly positive intensity `beta` is
an `NNReal`. No assumption expressing the target display or any finite-host bound appears.

Set the cutoff radius to `r=3`. For embedded integers `vertex a : Fin 1 -> Z`, the normalized
lattice distance is `2 |a-b|`. Therefore:

* distance `2`, exactly `|a-b|=1`, has intensity `K(2)-K(3)>0`;
* every other distinct lattice pair has distance at least `4`, hence zero cutoff intensity.

`lattice_law_eq_source` is definitional equality to
`longRangeMeasure ((sourceModelWitness ...).cutKernel 3) ... beta`. This is the actual
infinite product law, not a finite host, a nearest-neighbour substitute, or an arbitrary
weighted graph. The supporting `cutoffKernel_eq_source` is also `rfl`.

The motivating critical-dimensional context is included: specializing the final theorem to
`alpha=1/3` gives `d=3*alpha=1`. No large-cutoff or subcritical/critical-beta restriction is
needed, since the printed lemma quantifies over every nonnegative intensity and radius.

## Exact probability calculation

Let `t = 1-exp(-beta*(K(2)-K(3)))`. Independence and uniqueness of paths on the integer
Hasse graph give, at `(x,y,z,w)=(0,2,3,1)`:

```
P(x,y,z,w all connected) = t^3
P(x<->y<->z)                  = t^3
P(z<->w)                      = t^2
P(x<->y<->w)                  = t^2
P(y<->w)                      = t
P(x<->z<->w)                  = t^3.
```

All four coordinates are pairwise distinct. The two printed alternatives both equal `t^7`,
so the requested display would read `t^6 <= C*t^7`, or `1 <= C*t` for `t>0`.

`exists_cutoffProfile_eq` realizes any `t in [0,1)` by

```
beta = -log(1-t) / (K(2)-K(3)).
```

`exists_lattice_cutoff_display_counterexample` chooses `t = 1/(2*(|C|+1))`, which gives
`0<t`, `t<1`, and `C*t<1` for every real `C`. It returns an explicit nonnegative source
intensity violating the display. This refutes the lemma's `exists C, forall beta,r, points`
quantifier order at the genuine infinite-volume model.

The third finite-host partition shape here is `t^2*t*t^3=t^6`. Retaining it makes the
native three-partition majorant compatible with this calculation; deleting it is precisely
what fails. This does not refute that completed three-partition theorem.

## Checked declarations

* `cutoffProfile_apply`: exact source cutoff kernel and line-profile normalization.
* `cutKernel_unit_pos`: strict positivity of the unit-bond intensity.
* `exists_cutoffProfile_eq`: exact intensity inversion through the exponential formula.
* `conn_zero_two_of_conn_zero_three_ae` and
  `conn_zero_one_of_conn_zero_two_ae`: connected-path implications under the actual line law.
* `distinct_majorant_real` and `law_four_zero_two_three_one_real`: exact `t^7` and `t^3`
  probabilities at the pairwise-distinct tuple.
* `map_law_cutoff`, `lattice_three_eq_line`, `lattice_four_eq_line`: measure and event
  transport through the genuine lattice coordinate bijection.
* `lattice_law_eq_source`: direct equality with the source witness cutoff measure.
* `exists_lattice_cutoff_display_counterexample`: final uniform-in-`C` obstruction.

Probabilities are finite probability masses before `.toReal`; no `toReal top = 0` step is
used. The development has no `sorry`, `admit`, `native_decide`, custom axioms, or
conclusion-shaped premises.

## Validation and axioms

Run `./build.sh`. It invokes exactly the required focused command with strict warning,
auto-implicit, and Mathlib-standard-set flags against production imports. Output goes to
`build.log`.

The final strict build passed. `#print axioms` in the module reports only
`propext`, `Classical.choice`, and `Quot.sound` for the cutoff computation, intensity
realization, law transport, source-law equality, and final counterexample.


## Production integration

The checked source module is now `PercLib/CriticalLRP/Analysis/I510SourceCounterexample.lean`. Its integration repeated the strict focused build and standard-axiom audit. This counterexample changes the ledger only to PARTIAL/errata, never FULL.
