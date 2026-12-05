# I.5.8 canonical flux and expanded per-site source algebra

## Canonical flow to the actual anchored and transported fluxes

`Analysis/GyrationMoments/I58Canonical/Main.lean` proves, for every
nonnegative target weight `q`, positive `r`, finite `M.cutMoment 1 r`, and a
monotone exhausting vertex family `A`,

$$\mathrm{spatialFluxLimitENN}(q,r)
 = \operatorname{ofReal}(\beta_c(-K'(r)))\,
   \int \mathrm{fluxA}(B_r,q)\,d(M.cutLaw(r)).$$

After the accepted transport, it gives the same identity with `fluxB`.
The per-edge standardized excluded-flux identity is first proved for finite
weighted targets. Finite first-moment sharpness supplies absolute summability
of the corresponding real edge series—needed for `ofReal` to commute with
that real sum. All subsequent finite-target cofinal, ordered-pair/shear,
unordered-edge and integral exchanges use genuine ENN Tonelli/monotone
convergence arguments. No finite-window law or `toReal ⊤ = 0` shortcut is
present.

`spatialFluxLimitENN_second_eq_fluxA_of_subcritical_first` and the fluxB
counterpart specialize the genuine second directional displacement observation.
`exists_ae_hasDerivAt_secondDisplacementMoment_fluxB_of_subcritical_first`
then rewrites the accepted FTC package in the actual transported source
display. It retains interval integrability, the integrated canonical identity
and almost-everywhere off-corner differentiation, with the same constructive
subcritical first-moment input. It does not claim differentiability at each
attained radius.

## Exact finite-cluster expansion

`Expansion.lean` converts the raw per-site transported summand into finite
cluster sums and uses the accepted displacement identity to prove

$$\mathrm{raw}=A+B+C+2D-2E-2F.$$

The coefficients are exactly `1,1,1,+2,−2,−2`. With explicit shifted-square
identities and the newly defined BC defect halves, it proves the alternative
identity

$$\mathrm{raw}=A+2C-2E-4F+(\mathrm{bcFirst}-\mathrm{bcSecond}).$$

`ofReal_rawFluxTermB` identifies the raw real per-site observation with the
actual `termB (qWeight u)` source summand, only on finite clusters. The almost-
everywhere forms use a finite first cutoff moment via
`PivotFlux.ae_forall_lt_top_clusterVol`, so they really are statements at
`M.cutLaw`. The Bochner forms include exactly the required separate component
integrability inputs; finite first moment alone is not used as a universal
integrability theorem.

None of these expansions zeros a covariance term. Independent-product parity
and the later covariance bounds remain separate results about different
remaining parts of the source expression.

## Remaining source obligations

To conclude the bare four-term source cancellation, the explicit aggregated
`bcFirst − bcSecond` must be put into the existing `cutLaw_lintegral_BC` or
`integral_BC_sub_eq_zero` form and its mean-finiteness premise proved. That
step is not claimed here. Finite-ball aggregation and global integrability of
the expanded sums are likewise needed before the full source derivative
becomes an expectation-level four-term formula.

The two factoring estimates, genuine connected-minus-independent terms,
remaining covariance majorant identification, normalization and log-error
assembly are not completed by this packet. Thus it proves exact canonical flux
and per-site/source algebra, not FULL I.5.8 or the final big-O I.5.2 estimate.

## Verification

The four source modules were independently rebuilt in order with nested
module-output paths and strict Lean 4.35.0 flags (the member's advertised
`check.sh` was not executable). The migrated mathematical sources and Audit
also compile in production. All fourteen principal axiom reports use exactly
`propext`, `Classical.choice`, and `Quot.sound`.
