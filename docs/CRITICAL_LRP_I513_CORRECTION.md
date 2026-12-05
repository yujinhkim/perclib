# I.5.13: coefficient-rate erratum and compiled correction

## Verdict

**I.5.13 is not promoted to FULL.** The printed proof establishes the five-arm
and cross-term bounds but does not justify replacing the two raw leading
coefficients at uniform squared-logarithm accuracy. The source's standing
assumptions give logarithmic integrability of the relevant normalization errors,
not the stronger `O((log r)^(-2))` rates used in the displayed statement.

This packet proves a corrected, source-compatible **multiplicative-error ODE**
from the actual HD(2)/(3), subcritical sharpness, and uncut critical-mean
divergence inputs. It also gives a Lean-checked coefficient-model obstruction
to the missing rate inference. The latter is not represented as a percolation
counterexample: no claim is made here that the literal theorem is false for
all actual percolation models.

## Exact source gap

Write `F_u(r) = E_{βc,r} Σ_{x∈K} 〈x,u〉²`, `G(r) = E_{βc,r} Σ_{x∈K} ‖x‖²`,
`Q_u = ∫_B〈y,u〉²dy`, and `D_u(r) = (α²/βc) r^(α+1) Q_u`. The proved raw
leading terms factor exactly as

```
|J'(r)| |B_r| r^(α+1) = 1-E0(r),
χ(r) = (α/βc) r^α (1+H(r)),
βc |J'(r)| χ(r)² Σ_{y∈B_r}〈y,u〉² = (1+δ(r))(1+H(r))²(1+η_u(r)) D_u(r).
```

Here `χ(r) = E_{βc,r}|K|`; the first raw leading coefficient is therefore
`(2α/r)(1-E0)(1+H)`.

Consequently, in production's notation,

```
E1 = (1-cutE0)(1+H)-1,
E2 = (1+δ)(1+H)²(1+η_u)-1.
```

The normalized first-moment asymptotic gives `H → 0`; I.4.2/I.4.13 give the
stronger `IsLogErrorFunction H` under HD(2)/(3). The kernel assumption gives
`IsLogErrorFunction δ`, and the lattice-ball calculation gives `η_u = O(1/r)`.
None of these statements implies `E1 = O((log r)^(-2))`, or the stronger scaled
second rate requested by the current explicit-error wrapper.

After using only I.5.11's lower gyration bound, the second coefficient defect
contributes

```
G(r) r^(1-α) |E2(r)| = (G(r)/r) (r^(2-α)|E2(r)|).
```

Thus the existing explicit-error assembly needs exactly

```
E1 = O((log r)^(-2)),
r^(2-α) E2 = O((log r)^(-2)).
```

When α < 2, the second requirement is not redundant even if `E2` itself is
`O((log r)^(-2))`: `r^(2-α)` grows. HD(2) permits α < 2. HD(3) has α = 2 and
no phase issue, but its arbitrary logarithmically integrable kernel error still
does not supply a squared-logarithm rate.

## Lean-checked obstruction

`exists_logError_factors_with_slow_coefficient_products` exhibits `E0,H,δ,R`,
all satisfying `Analysis.IsLogErrorFunction`, for which both exact coefficient
products are the profile `(log r)^(-3/2)`. The previously reviewed LogRate module
proving that this profile is logarithmically integrable but not
`O((log r)^(-2))` is reused, not reproved. In the zero-H/zero-Riemann slice,
`secondCoefficientError_eq_kernelError_of_zero_errors` checks that a slow kernel
error survives unchanged in the actual second product.

This refutes the generic inference from the available factor properties to the
printed rates. It does not by itself rule out extra cancellations in a genuine
percolation model.

## Compiled correction

The new theorem
`exists_betaAbsDeriv_mul_fourTermBracket_sub_multiplicativeLeading_bound`
proves the eventual bound

```
|βc|J'| bracket -
  ((2α/r)(1+E1) F_u + D_u(1+E2))|
≤ C ‖u‖² G r^(-1) (log r)^(-2).
```

Only the independently established five-arm remainder is assigned the
squared-logarithm envelope; both normalization factors remain in their true
places. This avoids both the unsupported rate inference and the α < 2 phase
absorption.

`exists_compact_tail_ae_hasDerivAt_multiplicativeLeading` gives the same
correction for the actual derivative almost everywhere on arbitrary bounded
positive tail windows, with arbitrary finite vertex/edge exhaustions. It uses
the accepted compact-AC/a.e. interface and makes no attained-corner
or every-radius differentiability claim.

The supporting new theorems derive:

* `IsLogErrorFunction p2H` from HD(2)/(3), `hsub`, and `htop` via the actual
  open-triangle and arbitrary-source I.4.2 producers;
* `IsLogErrorFunction (riemannRatioError M u)` for every nonzero `u`;
* `IsLogErrorFunction firstCoefficientError` and
  `IsLogErrorFunction secondCoefficientError` under those same model inputs.

No new assumptions, axioms, target-specific source laws, or named rate wrappers
are introduced.

## Precise remaining FULL-row clause

A FULL proof of the literal printed I.5.13 still needs a genuine percolation
argument for the combined coefficient defects at least at the two rates above
(or a different, noncircular absorption argument yielding the same displayed
remainder). Factorwise logarithmic integrability is insufficient. In particular,
using the later I.5.7 gyration asymptotics to remove `r^(2-α)` would be circular.
This packet does not supply that argument and does not update the numbered-row
ledger. The corrected multiplicative ODE is available for a subsequent I.5.7
assembly, but that downstream assembly is not claimed here.

## Files and verification

* `I513Corrected/Main.lean`: proofs only; no new definitions.
* `I513Corrected/Audit.lean`: nine principal `#print axioms` reports.
* `build.sh`: two focused strict checks with member-local root and artifacts.
* `.scratch/main-check.log`: successful Main check.
* `.scratch/audit-output.txt`: successful Audit check.

Run `bash build.sh`. It invokes only

```
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true
```

with member `--root` and import-matched `I513Corrected/{Main,Audit}.olean`
outputs. Production is read-only and no package-wide build is run. All nine
reports contain only `propext`, `Classical.choice`, and `Quot.sound`. There is
no `sorry`, `admit`, `native_decide`, custom axiom, toolchain/dependency change,
commit, push, or PR.
