# I.5.8: normalized assembly and source-shaped big-O

## Completed identifications

`Analysis/GyrationMoments/I58Normalized/Main.lean` proves the previously
missing A/C agreements at actual arbitrary normalized cutoff law.
`integral_sixTermA_one_eq_weighted_separated_toReal` identifies a real per-site
A integral with the corresponding `qWeight`-weighted separated moment;
`integral_sixTermC_one_eq_separated_toReal` does the same for C. Ball weights
and every required lintegral/integral interchange have finite/integrable
premises. Therefore

```text
Σ_ball ∫sixTermA = firstSeparated.toReal
Σ_ball ∫sixTermC = secondSeparated.toReal.
```

No alternate moment model is used: these are the same separated terms consumed
by the completed first-two factoring bounds.

## Literal leading terms and error budget

`abs_sourceBall_four_sub_i58_leading_le_sharp` bounds the actual four-term
source-ball expression

$$A+2C-2T_3-4T_4$$

minus the literal leading display

$$2|B_r|\chi E\!\left[\sum_x\langle x,u\rangle^2\right]
 +\chi^2\sum_{y\in B_r}\langle y,u\rangle^2,$$

by `3 Gq + 6 G`, where `Gq` is the squared-volume times windowed spatial
mean and `G` is the mixed cluster/window/full-spatial mean. The factor of two
belongs to Aggregation, not to `secondLeading`.

The sharper coefficients come from exactly
`Gq + 2G + 2G + 4(G+Gq)/2`: first factoring, coefficient-two second factoring,
two T3 factors, and four T4 factors respectively. The source-shaped version
uses the bound `3 (C r²) H + 6 G`, with `H` the cubed-window expectation.
This retains arbitrary directional comparison `dotR u v ^2 ≤ C ρ(v)^2`,
including `u = 0`; the statement never divides by `‖u‖`.

## Normalized derivative capstone

The fixed-radius normalized theorem divides by `β_c |deriv M.K r|` only when
that scalar is positive, shows the bare four-term derivative's normalized
coefficient, and applies the source-shaped error estimate. The compact
corner-free capstone
`exists_ae_hasDerivAt_secondDisplacementMoment_i58_of_subcritical_first`
preserves:

* canonical interval integrability and integrated FTC;
* the genuine bare four-term a.e. derivative with positive `β_c |J'|`;
* the same literal leading/bracket error estimate,
with only positive β_c and constructive subcritical first-moment finiteness
as model regularity inputs.

It does **not** assert differentiability at every attained radius. The actual
cutoff has shell-attained jumps; the a.e. formulation is deliberately kept
separate from that impossible every-attained-radius version.

## Every-radius bracket estimate and big-O theorem

Independent of differentiation, the normalized assembly proves the bracket
inequality separately for every `r ≥ 1`, using the source sharpness input.

`isBigO_sourceBall_four_sub_i58_leading_sourceErrors_of_subcritical_first`
then proves genuine
`Asymptotics.IsBigO (𝓟 (Set.Ici 1))` for the bracket error relative to its
sum of source-shaped error functions, with a uniform constant `6`.
The more precise preceding theorem retains separate coefficients `3` and `6`.
Nonnegativity of the two majorants is established rather than assumed.

The intermediate PDF T3 discrepancy remains visible: its displayed reasoning
yields `G` by transporting two copies, not `G/2`. The assembly uses the honest
`3Gq+6G` budget without changing the relevant big-O classes.

This completes the normalized bracket and big-O assembly, not the global
differentiability upgrade required for an unrestricted FULL claim. No new
FULL row or dashboard promotion follows.

## Verification

The full Main/Audit sequence was independently rebuilt under four-thread Lean
4.35.0 with warning-as-error, no auto-implicit, and Mathlib-standard-set
linter flags. The migrated source Audit also compiles successfully. All eleven
principal axiom reports use exactly `propext`, `Classical.choice`, and
`Quot.sound`; the build's forbidden-proof-token scan passes.
