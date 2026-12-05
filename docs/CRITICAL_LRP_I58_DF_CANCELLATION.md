# I.5.8: signed DF cancellation and independent-product parity

## Actual finite-domain DF result

`Analysis/GyrationMoments/I58Cancellation/Basic.lean` proves the signed DF
cancellation on the genuine infinite `M.cutLaw r`. It defines real (not
`ℝ≥0∞`) connection indicators and the per-site terms

$$D_y=\mathbf1(y\notin K_0)|K_0|\langle y,u\rangle
  \sum_{z\in K_y}\langle z-y,u\rangle,$$
$$F_y=\mathbf1(y\notin K_0)|K_y|\langle y,u\rangle
  \sum_{x\in K_0}\langle x,u\rangle.$$

(The source-facing definitions also allow an external vertex weight `χ`,
multiplying both terms identically.) Real-to-ENNReal conversions at cluster
volumes are used only on the stated almost-everywhere finite-cluster domain;
there is no `toReal ⊤ = 0` cancellation.

The genuine point reflection `reflSite y z = y-z` and configuration reflection
`reflConfig y` are used. `shiftedLinearClusterMoment_reflConfig` proves the
recentred signed linear moment becomes minus the root moment, without a
summability premise. Reindexed cluster volumes and disconnection match
exactly, giving `D_y(reflConfig y ω) = -F_y(ω)` on that finite domain.

For a reflection-invariant law and a fixed site, with almost-sure finiteness
of `K_0` and `K_y` and Bochner integrability of `D_y` alone:

* `integrable_dfTermF_of_dfTermD` derives `F_y`'s integrability;
* `integral_dfTermD_eq_neg_integral_dfTermF` proves `E[D_y]=-E[F_y]`;
* `integral_dfTermD_add_dfTermF_eq_zero` gives zero defect.

The source specialization uses `cutLaw_map_reflConfig` and finite sums over
the exact source-norm ball `(BallAverage.ball_finite M r).toFinset`, with
`χ=1`. Every source-ball `y` carries its own explicit cluster-finiteness and
`D`-integrability hypothesis. The set need not be reflection-symmetric, since
reflection is applied separately at each site.

## Independent-product cross remainders

`independentT3_eq_zero` and `independentT4_eq_zero` prove that the independent
product portions of the two cross covariance remainders vanish identically
for the actual `M.cutTwoPoint`. No moment-finiteness or remainder hypothesis
is used.

* T3 factors the inner recentred rooted sum and applies translation, evenness
  and odd reindexing.
* T4 uses an odd reindexing of its outer lattice sum directly.

Neither proof interchanges the double sum or invokes a `disjSet` replacement.

## Scope boundary

This handles DF and the independent-product parity parts of I.5.8. It does not
supply their analytic inputs, the first two factoring estimates, the actual
covariance-gap/BK error bounds, the existing BC term's finiteness
requirements, the monomial trinomial assembly, or the identification of the
untruncated spatial flux limit with the expanded source derivative. The four
remaining error pieces and complete finite-moment/off-corner derivative
assembly are still separate work. No zero-percolation inference or attained-
radius differentiability is assumed. I.5.8 remains PARTIAL and no FULL row is
added.

## Verification

The member source was independently rebuilt with strict Lean 4.35.0 flags.
The migrated mathematical module and sixteen-result Audit also pass under the
package rules. All reports use exactly `propext`, `Classical.choice`, and
`Quot.sound`.
