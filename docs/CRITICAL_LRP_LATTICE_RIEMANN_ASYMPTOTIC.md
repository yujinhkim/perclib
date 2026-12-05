# Normalized lattice-ball Riemann asymptotics

## Completed analytic extension

`Analysis/LatticeBallRiemannAsymptotic/Basic.lean` packages the existing
unit-cell discrepancy for an arbitrary normalized source norm. For
`wmono u m z = ⟨z,u⟩^(2m)` and `q = d+2m`, it proves an explicit constant
`K ≥ 0`, such that for every `R ≥ max 1 cubeConst`,

`|S(R) − R^q I| ≤ K R^(q−1)`, where `S` is the lattice-ball sum and `I` is the
corresponding unit-ball integral.

`latticeBall_wmono_sub_scaledIntegral_isBigO_atTop` is the genuine
`=O[atTop]` form. `tendsto_latticeBall_wmono_div_pow` divides by `R^q` and
proves convergence to `I`, including when `I = 0`.
`latticeBall_wmono_isEquivalent` requires only `I ≠ 0`. The degree-zero cell
case is split out explicitly so natural subtraction `2m−1` does not corrupt the
exponent argument. The shell estimate is handled over the stated positive
large-radius range with nonnegative factors.

## Actual arbitrary normalized source carrier

`Orchestration.SourceNormData.toLatticeBallRiemann` copies the model's own
`ρ` and its positivity, homogeneity, triangle inequality and unit-volume
normalization; it is not a replacement norm. `mem_riemannBallFinset_iff_mem_ball`
identifies the finite carrier with the actual `M.ball`, and
`sourceBallPow_eq_unitBallIntegral` identifies the constant with
`I518.sourceBallPow`.

For every `SourceModelData`, `tendsto_sourceLatticeBallPow_div_pow` proves
scaled convergence with no cluster, HD+, sharpness or moment assumption.
For nonzero `u`, `sourceLatticeBallPow_isEquivalent` and
`tendsto_sourceLatticeBallPow_ratio_one` give the literal ratio-one replacement,
using `sourceBallPow_pos` to discharge the denominator. No nonzero-denominator
statement is made when `u = 0` turns the directional integral into zero.

This is the weighted lattice-sum input used in the analytic parts of I.5.18
and I.5.29, not a complete derivative or cluster-moment recurrence. The remaining
spatial Russo inputs, actual displacement-moment finiteness, mixed-window
decorrelation/error bounds, Case-2/Case-3 analysis and full HD+ assemblies
remain open. `Lemma_I_5_18_statement` stays a target definition, not a theorem.
Both paper rows remain **PARTIAL**.

## Validation

The member proof and eight capstone axiom reports were independently rebuilt
from production under Lean 4.35.0, with
`-DwarningAsError=true -DautoImplicit=false
-Dweak.linter.mathlibStandardSet=true`. The build exited zero and all eight
reports contain only `propext`, `Classical.choice` and `Quot.sound`. The eight
`#print` commands have moved to `Audit.lean`; proof statements and arguments are
unchanged in `Basic.lean`.
