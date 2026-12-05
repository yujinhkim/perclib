# Global near-critical estimate and Case-3 consumers

## New global extension

`Analysis/NearCritical/CaseThreeConsumers/Basic.lean` proves
`exists_susceptibilityBound_of_nearCritical_derivative` on arbitrary normalized
`SourceModelData`. It takes subcritical finiteness, uncut critical-mean
divergence, `0 < a < β_c`, and a continuous representative `χ'` of the actual
uncut real susceptibility derivative on `[a,β_c)`. On that interval, an envelope
function `Δ` satisfies `1 ≤ Δ ≤ D` and the real differential inequality

$$\chi(x)\frac{\chi(x)-\Delta(x)}{3x^2\Delta(x)^2}\le\chi'(x).$$

Using the production local analytic estimate with
`Q = D²(3β_c² + β_c)`, the theorem produces

```text
K = Q + Q β_c/(β_c-a)
```

and the global predicate `M.SusceptibilityBound K`:

$$0\le K\quad\land\quad
\chi_\beta\le \mathrm{ofReal}\!\left(\frac{K}{\beta_c-\beta}\right)
\quad(\beta<\beta_c).$$

On `[a,β_c)` the proved local estimate gives `χ ≤ Q/(β_c-β)` and `Q ≤ K`.
For `β<a`, monotonicity compares the susceptibility at `β` to that at `a`.
The corresponding cross-denominator inequality is proved by the explicit
choice of `K`, not by an unguarded limit or division. Every real conversion
uses subcritical finiteness; no `toReal ⊤ = 0` inference is used.

`exists_criticalVolumeTail_of_nearCritical_derivative` combines this bound
with the proved infinite-volume finite two-intensity comparison, yielding an
actual nonnegative constant for `M.CriticalVolumeTail`. No separate
`TwoIntensityTailComparison` premise remains. This does not assert the same
tail theorem without its differential/sharpness inputs.

## Case-3 all-p and second-moment consumers

The triangle-tail all-p theorem derives the susceptibility bound and therefore
both subcritical finiteness and the critical volume tail. It obtains the
normalized first-moment limit through the arbitrary-source Case-3 proof, then
uses existing Russo/diagram work for every `p ≥ 1`: exact ratio-one convergence
to `VolumeMoments.HigherMoments.mixedMoment` and regular variation of index
`(2p−1)α`. These are actual ordinary cutoff moments
`I420Case3.momOf (M.cutProb r) 0 p r`, identified with
`(M.cutMoment p r).toReal`. The printed double-factorial expression is the
same `mixedMoment`, including the `p=1` convention.

The large-distance-HD(3) variant supplies the triangle and its vanishing tail
from `M.Case3HDLarge` and adds no `hP`, `hTri`, `hTail` or `hVolTail` premise.
Its `p=2` specialization gives second-moment regular variation of index `3α`
in `(M.cutMoment 2 r).toReal` form. This does not establish the separate
positive power-law limit `E|K|²/r^(3α) → A`, which needs the error-log package;
at `p=2`, the all-p asymptotic expression is vacuous.

## Source-fidelity boundary

The packet does **not** prove the probabilistic differential inequality behind
external `thm:main_chi`, derive it from HD, or provide a particular continuous
triangle derivative representative. Its `Δ` is the exact interface supplied by
the hypothesis; it is not silently replaced by an invented constant. The
general finite-triangle interface also retains the separately cited
vanishing-tail condition; `Case3HDLarge` supplies it through the proved
convolution/log-error route rather than by assertion.

Accordingly I.4.20 and I.4.15 remain PARTIAL. The Case-2 packet closes another
all-p branch, but the complete three-alternative propositions still need their
source-grade phase and near-critical model inputs, and the positive
second-moment limit remains distinct. No FULL promotion or dashboard update
is claimed.

## Verification

The member Basic, an independently emitted olean and its imported Audit all
pass strict Lean 4.35.0 checks. The production Audit also compiles under the
package rules. All five principal declarations use only `propext`,
`Classical.choice`, and `Quot.sound`.
