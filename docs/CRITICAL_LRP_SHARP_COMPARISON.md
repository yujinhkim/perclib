# Sharp two-intensity comparisons and exact counterexamples

The accepted `_sharp` family strengthens the two-case Pinsker algebra while preserving the
source-constant statements under their existing names.

## The sharp quadratic step

`Analysis/RelativeEntropy/SharpTwoCase` proves the exact consequence of generalized Pinsker:

$$v\le u+D+\sqrt{D^2+2Du}\le2u+2D.$$

The last bound is attained, so the coefficient `2` of `D` cannot be lowered, nor can the
coefficient `2` of `u` at that value of `D`. The source's lossy split instead produces `2u+8D`.
A theorem with coefficient `4A/β₁` therefore has a strengthening with coefficient `A/β₁`.
`SharpFiniteBox` applies this to the finite-box comparison and to its window interface via
`TwoIntensityTailComparisonENN_of_window_sharp` and its finite-real counterpart.
`finiteBox_comparison_sharp`
retains the same `hDM`/`hKL` hypotheses; the new sharp modules do not discharge them.

The arithmetic strengthens explicit constants, not the source's theorem statement or the
probabilistic inputs. The source-constant comparisons remain available in the original modules.
Attainment is established for the abstract hypothesis class, not for percolation.

`MonotoneFiniteBox` adds the corresponding `_sharp` versions under `weightAt ≤ A`. In particular,
`finiteBox_comparison_halted_le_sharp` uses `A/β₁` and has no remaining box-level `hDM`, `hKL`,
`hEv`, or `hRev` input; its canonical `windowBox` consumer still requires `hEv` and `hChi`. See
[the monotone finite-box note](CRITICAL_LRP_MONOTONE_FINITE_BOX.md).

## Exact uncut/cutoff and orientation instances

`Analysis/RelativeEntropy/UncutRefutation` constructs a normalized probability law on `ℕ`,
`f n = Z⁻¹(n+1)⁻²`, with `vol n = n+1`. Harmonic divergence gives `χ = ∞`, while each tail has
strictly positive mass. The uncut real-valued comparison fails because `χ.toReal = 0`, whereas the
truncated comparison remains true. This counterexample distinguishes the two forms concretely;
it is not a construction of Hutchcroft's lattice `SourceModelData`.

`SharpFiniteBox` also gives a two-point orientation instance. The source budget based on
`D(f₁‖f₂)` holds, while the reversed budget `D(f₂‖f₁)` fails at the same data. The squared event
inequality can control either event mass, but those entropy budgets are not interchangeable.

## What remains open

The older homogeneous `_sharp` window interfaces retain their source `hDM`/`hKL` inputs, and
no `_sharp` assembly discharges `hwin` or supplies a countable version of every event bound.
The projective full-sequence identification and its marginals, the canonical
`TwoIntensityTailComparison`, and the critical $n^{-1/2}$ tail remain separate work.
The earlier `HaltedTail` module closes the finite halted-law/event compatibility problem and is
therefore an input to these comparisons, not a conclusion from them.
