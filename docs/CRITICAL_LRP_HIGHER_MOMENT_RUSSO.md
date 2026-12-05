# Source comparison: higher ordinary moments and integrated Russo regularity

Source: Tom Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1.
Relevant clauses: Lemma I.4.1 (ordinary `p`-moment Russo identity, all `p ≥ 1`),
and the `d = 3α` + (Hydro) branch of Proposition I.4.20. The supplied exact text
is the production `.scratch/source/paper-tex.txt` associated with SHA256
`c6fa1e85ebe807d99d03417030eb6b6b8e153bd4b357b60c4e6538cc921e22a3`.
This development uses production at HEAD `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`
as a read-only dependency.

## What is mathematically proved

`HigherMomentRusso.rhsMass_eq_excludedSum` identifies the actual general-`p` paper
sum with the binomial sum of excluded mixed moments. `rhsMass_ne_top` proves
finiteness at a finite `M_{p+1}` ordinary moment. The full infinite-edge series
is identified in `tsum_cutEdgeDeriv_mul_pivotalFlux_volPow_eq_rhsScalar`.
The finite-window Russo derivative is integrated, not treated as a finite-window
substitute for the theorem.

The new closed/unexcluded ghost comparison is
`W_unexcluded ≤ W_binomial + 2^p |K0|^p 1(0↔b)1(b↔c)`. It sums to the bound
`∑ W_unexcluded ≤ paperSumP + 2^p |K0|^(p+2)`.
This controls both full and window flips almost surely. In particular, the window
limit is proved by dominated convergence, not by the false assertion that flips
are monotone in the edge window.

`tendsto_windowFlux` proves fixed-radius convergence of finite-window fluxes to
the exact Russo RHS. `windowFlux_le_majorant` gives a uniform-in-window radius
majorant. `intervalIntegrable_rhsScalar` uses the proved estimate
`rhsMass p r ≤ 2^(p+1) |B_r| M_(p+1)(r)`. The partial binomial coefficient sum is
correctly bounded by `2^p` (it is `2^p - 1` for `p ≥ 1`, not claimed equal to `2^p`).

`integral_rhsScalar_eq_sub_offCorner` proves the integrated identity on off-corner
windows. `integral_rhsScalar_eq_sub` glues it across every finite set of corner
radii using continuity of the actual ordinary cutoff moment and the generic
primitive-consistency theorem. No derivative at an attained corner is asserted.
`ac_and_ae_cutMomentReal` gives compact AC plus an almost-everywhere exact binomial
Russo derivative. `exists_momOf_regularity_tail` states the same result in the
actual `I420Case3.momOf` interface.

`exists_case2_moment_asymptotic_all_of_russo` applies the existing Case-2 consumer
with every one of `hSm`, `hac`, and `hae` discharged. Its conclusion has the ordinary
moment ratio `→ 1` and regular variation of index `(2p-1)α`, for every `p ≥ 1`.

## Retained hypotheses and unfinished source clauses

The Case-2 capstone deliberately retains only:

* the first-moment asymptotic `hP` in its exact source normalization;
* second-moment regular variation `h2` of index `3α`;
* `d = 3α` and `(Hydro)`;
* positivity of the arbitrary base radius supplied to the wrapper.

These are the actual inputs of the accepted Case-2 consumer, not analytic premises
such as AC, a.e.-differentiability, attained-corner differentiation, a finite-window
moment identity, a cutoff family, an `apartSet` substitute, or a `toReal`-of-`top`
assumption. Finite higher moments are derived internally from `hP` and the ordinary
tree bound. Compact coefficient bounds are derived internally from `exists_error`.

No claim is made that all of Proposition I.4.20 is complete: the other cases and
the source proofs of the retained `hP` and `h2` are separate obligations. The result
is a strictly built new integrated-Russo/AC-AE component and completed Case-2
handoff, not a relabelling of a conditional wrapper as a full theorem of the paper.
No `hsub`, `htop`, `hSm`, `hac`, or `hae` premise remains in the capstone.

Restored-carrier I.5.28 is outside this component and is not claimed.


## Production integration

The complete ordinary-moment Russo/AC-AE chain is integrated at `VolumeMoments/HigherMoments/Russo/`. It is source infrastructure for I.4.20 but does not promote literal I.4.1, I.4.20 or restored-carrier I.5.28 by itself. The Case-2 handoff still visibly preserves hP/h2.
