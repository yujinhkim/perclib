# I.5.8 separated covariance and connected remainders

## Genuine two-cluster gap

`I58Covariance/Basic.lean` defines `cutCov` as the real difference between the
actual separated-cluster probability and the product of the two cutoff
connection probabilities. `crossT3`/`crossT4` are its signed spatial double
sums; the absolute and connected majorants stay in `ℝ≥0∞`.

`cutLaw_twoCluster_gap` identifies `pairDisjSet` with the source's
`apartSet` and applies the sharp Lemma-I.2.2 interface at the genuine
loop-safe `M.cutLaw`. It proves

$$0\le P(0\leftrightarrow x)P(y\leftrightarrow z)-P(\text{separated})
 \le P(\text{all four connected}).$$

No `disjSet` substitution, restoration hypothesis or factor-two approximation
is present. The absolute covariance is bounded by the probability that `0,x,y,z`
are all connected.

## Exact AM–GM and connected transport

The covariance terms are dominated by the connected `q(x)`, `q(z-y)` and
`q(y)` four-point sums with the exact factor `1/2` from AM–GM. The relative
`q(z-y)` half is translated to the absolute `q(x)` half at `-y`; the closed
source ball is even under that reflection. The three identified lintegrals
are the actual source mixed observations
`G = E[|K||K∩B_r|Σ_{x∈K}⟨x,u⟩²]` and
`Gq = E[|K|² Σ_{x∈K∩B_r}⟨x,u⟩²]`.

Consequently the absolute covariance double sums satisfy, globally over the
source ball,

$$|\!|\mathrm{T3}\!|\!\le G, \qquad
  |\!|\mathrm{T4}\!|\!\le (G+Gq)/2.$$

These inequalities use genuine four-point connected probabilities, not
independent-product replacements.

## Signed source-ball majorants

`abs_sum_crossT3_le_toReal_mixed` and its T4 analogue prove absolute bounds
on the actual signed sums over `(M.finite_ball r).toFinset`. Before applying
`toReal`, they prove product summability from a finite ENNReal absolute double
sum; the latter follows from connected-mean finiteness. The source-norm ball
is only a finite index set, not a finite-window law.

The range-supported moment estimate supplies
`G ≤ ofReal(C*r^2+1) * cutMoment 5 r`. The closed-ball spatial estimate gives
`Gq ≤ ofReal(C*r^2) * cutMoment 3 r`. Therefore, with the norm-equivalence
constant and a single finite `cutMoment 1 r`, the final exported bounds are

```text
|Σ T3| ≤ (ofReal(C*r^2+1) * M5).toReal
|Σ T4| ≤ ((ofReal(C*r^2+1)*M5 + ofReal(C*r^2)*M3)/2).toReal
```

Every ordinary moment finiteness and ENNReal-to-real guard is discharged.

## Exact remaining identification and scope

The accepted independent-product parity results remain separate. To identify
the original raw sums with `crossT3`/`crossT4`, one must know the designated
`raw = cutCov + independentProduct` and then add/subtract the zero independent
`tsum`. This requires summability of the independent-product double family (or
an equivalent raw-family summability theorem). Zero `tsum` alone is a
non-summability convention and does not license this algebra. The covariance
majorants above are not represented as supplying that proof.

The other factoring estimates, canonical `spatialFluxLimitENN` six/four-term
identification, complete displayed big-O I.5.2 assembly and derivative/FTC
package remain outside this packet. No FULL I.5.8 promotion is claimed.

## Verification

The complete Basic/Main/Audit sequence was independently rebuilt with the
member's strict overlay script and again in production. All ten principal
axiom reports use exactly `propext`, `Classical.choice`, and `Quot.sound`.
