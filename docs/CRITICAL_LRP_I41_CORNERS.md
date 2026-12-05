# Source comparison: Lemma I.4.1 (paper p. 33)

## Source text used

The comparison uses the exact projection `.scratch/source/paper-tex.txt` at production HEAD
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`. Its lines 815--842 state, for every integer
`p ≥ 1`, every `0 ≤ β ≤ β_c`, and every `r > 0`,

\[
  \frac{\partial}{\partial r}\mathbb E_{\beta,r}|K|^p
  =\beta|J'(r)|\sum_{\ell=0}^{p-1}\binom p\ell
  \mathbb E_{\beta,r}\Big[|K|^{\ell+1}\sum_{y\in B_r}
  \mathbf 1(y\notin K)|K_y|^{p-\ell}\Big].
\]

The proof invokes infinite-volume Russo, mass transport, and the binomial expansion. It says that
infinite-volume application is justified by sharpness when `β ≤ β_c`. Definition I.1.5 uses the
closed cutoff: a pair at distance `s` has weight `1(s ≤ r)∫_s^r|J'(u)|du`. Thus `B_r` is also
closed. These conventions matter at an attained radius, where the strict and closed balls differ.

## What this packet actually proves

All results are at the compiled literal normalized power-law witness `sourceModelWitness d hd α
hα`, in the actual infinite countable-lattice cutoff model. There is no finite-window substitute,
no `cutoffPiFamily` carrier, and no capped-moment conclusion. Every theorem retains precisely:

* `hβ : 0 < betaCrit`;
* `hsub`: the uncut first moment is finite at every intensity strictly below `betaCrit`.

The second is the source's sharpness input. It yields all cutoff moments used by the proofs through
`cutMoment_ne_top_of_subcritical_first`; no finite critical uncut mean and no conclusion-shaped ODE
premise is assumed. These two inputs are not proved or instantiated in this packet. Positivity can
be reduced elsewhere to nearest-neighbour supercriticality, but sharpness remains an input.

### `sourceModelWitness_oneSided_cutMassReal_of_attained_of_subcritical`

At `p = 1`, `β = β_c`, and any attained `r > 0`, proves all of:

* the left derivative is `rhsScalarLt r`, computed with the strict ball;
* the right derivative is `rhsScalar r`, the printed closed-ball expression;
* `rhsScalarLt r < rhsScalar r`.

The proof chooses adjacent corner-free intervals by isolation of attained radii, applies the actual
infinite-lattice off-corner derivative on both intervals, and evaluates the shell contribution. The
strict/closed decomposition identifies the difference as
`coeffRHS r * (exclMassShell r).toReal`; shell positivity makes it strictly positive. This is the
correct corner decomposition, not a finite-box model and not an assertion of differentiability.

### `sourceModelWitness_not_hasDerivAt_cutMassReal_of_attained_of_subcritical`

Uses uniqueness of one-sided derivatives of a two-sided derivative to prove that no two-sided
`HasDerivAt` exists at any attained radius. This is a direct counterexample to the universal radius
quantifier already at `p = 1` and `β = β_c`. It refutes the closed-ball reading; it does not claim
that every form of the identity is false off corners.

### `sourceModelWitness_not_forall_hasDerivAt_cutMassReal_of_subcritical`

Packages the preceding result as negation of `∀ r > 0, ∃ L, HasDerivAt cutMassReal L r`. A single
`p` and a single allowed `β` suffice to refute the lemma's nested universal statement. It does not
assert anything false about the degenerate `β = 0` case or about off-corner radii.

### `sourceModelWitness_ae_hasDerivAt_cutMassReal_of_subcritical`

Proves the corrected `p = 1` statement: the printed closed-window `HasDerivAt` identity holds for
Lebesgue-almost-every positive radius. The only excluded set is the null attained/corner set. The
underlying off-corner statement also holds pointwise by the existing actual-model wrapper used in
the proof. This is not merely monotonic differentiability: the derivative value is the source RHS.

### `sourceModelWitness_ae_hasDerivAt_cutMomentReal_two_of_subcritical`

Proves the corrected statement at `p = 2`, again almost everywhere on `(0,∞)`, with derivative

`powLawCoeff β_c d α r * (p2RHS r).toReal`.

Here `p2RHS` is the actual two-term excluded-mass expression produced by mass transport and the
binomial expansion; `powLawCoeff` is `β_c r^(-d-α-1)` for the exact witness. The coefficient three
of the combined second-moment form is not changed. The proof uses the infinite-lattice sharpness
wrapper and the nullity of corner radii, not the finite-window identity as its conclusion.

## Clause/premise/exclusion checklist

| Source clause | Status in this packet |
| --- | --- |
| Arbitrary normalized kernel and norm | The counterexample and corrections use the genuine normalized power-law witness, which is enough for a counterexample but not a general positive proof. |
| Every `p ≥ 1` | Only `p = 1` corner obstruction and `p = 1,2` corrected identities are proved. General `p`, especially `p ≥ 3`, remains open. |
| Every `0 ≤ β ≤ β_c` | The counterexample uses `β = β_c`, which falsifies the universal claim. No all-`β` corrected theorem is claimed. |
| Every `r > 0` | Refuted for two-sided `HasDerivAt` under the literal closed cutoff. Proved corrected forms are a.e. on the positive ray. |
| Exact binomial coefficients | `p = 1` uses the actual excluded mass; `p = 2` uses the actual `p2RHS`, retaining the mass-transport coefficient three. No all-`p` coefficient sum is asserted. |
| Closed `B_r` | Preserved in the right derivative and off-corner identity. The left derivative deliberately uses `B_{<r}` and is labelled separately. |
| Infinite volume | All percolation laws are the source countable lattice laws. Finite windows occur only as analytic exhaustion devices inside established proofs. |
| Russo/mass transport | Consumed from existing actual-model theorems. This packet proves the missing corner comparison rather than reasserting finite-window Russo as the final result. |
| Sharpness | Kept explicitly as `hsub`, along with `hβ`; not replaced by the conclusion or by critical finite-mean fabrication. |
| Endpoints below the source tail threshold | The corner theorem uses no large-radius restriction: it works at every attained positive radius. |
| Off-corner exclusion | Proved null and explicitly identified as the exceptional set in both a.e. corrections. |
| `p ≥ 3`, arbitrary `β`, arbitrary normalized model | Not addressed; these are genuine remaining obligations, not silently discharged. |

## Corrected statement supported by the formal results

For the explicit normalized source witness under `hβ` and `hsub`, the appropriate corner-safe
statement at `p = 1,2` is an almost-everywhere derivative on `(0,∞)`, equivalently the pointwise
identity off attained radii. At an attained radius and `p = 1`, the right derivative uses the
printed closed ball and the left derivative uses the strict ball; they are unequal. A replacement
for all `p ≥ 1` and all `0 ≤ β ≤ β_c` still needs a general-`p` derivation and its moment inputs.

## FULL-row verdict

**The whole row does not merit FULL.** The printed every-`r` two-sided statement is incompatible
with the closed-cutoff corner phenomenon in the actual source model class, given the source's own
sharpness input. The packet supplies a genuine source-scale counterexample and corrected `p = 1,2`
statements, not a semantic relabelling to FULL. A separate all-`p` corrected theorem, all intended
intensity endpoints, and the remaining source model generality are still missing. The source flaw
and the corrected statements are therefore reported separately rather than promoted.

## Verification

`build.sh` runs the required focused command with `warningAsError`, `autoImplicit=false`, and the
Mathlib standard-set lint. `logs/I41CornerCounterexample.log` contains the successful build and all
five `#print axioms` results. Every target uses only `propext`, `Classical.choice`, and
`Quot.sound`. The module contains no `sorry`, `admit`, `native_decide`, or custom axiom.
