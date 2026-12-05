# I.4.17: zero-exponent boundary and validity of the printed index range

## Source-domain issue

The supplied Lemma I.4.17 does not explicitly quantify the exponent domain in
its displayed sentence or the immediately preceding paragraph.
`Correlation/I417/ZeroExponentBoundary/Basic.lean` records why an unqualified
all-natural-number reading is not a valid FULL target.

At a self-pair, `rawDiff` is zero because disconnection from oneself is
impossible. At exponents `(0,0)`, `(0,1)` and `(1,0)`, however, the moment
difference is positive while the printed sum from `3` to `p+q+1` is empty.
The three `not_printed_upper_*_self` theorems refute those assertions for every
coefficient function, without assuming moment finiteness or adding a separate
transitivity/basepoint premise. This is a counterexample to a literal unbounded
interpretation, not a refutation of the intended positive-exponent theorem.
The independently reviewed positive-index capstone is now completed in
`Correlation/I417/PositiveCapstone`; this boundary packet does not qualify its
explicit positive-exponent scope or its matrix/diagram proof. See
`docs/CRITICAL_LRP_I417_POSITIVE_CAPSTONE.md`.

## Exact production-polynomial boundary facts

`composedCoeff` has an explicit factor `q`, so the production polynomial is
zero at `q=0`; the base-depth sum is empty at `p=0`. When connection is
possible and the raw disconnected moment is finite, this cannot bound the
positive star gap. The exact positive-connectivity characterization is:

`momentProd - rawDiff ≤ markedGapPoly` at a zero exponent if and only if
`rawDiff = ⊤`.

That is the `⊤−⊤=0` truncated-subtraction case, and the finite other case is
strictly positive. These statements expose ENN semantics rather than treating
infinite real quantities as zero.

The module also proves endpoint/exponent symmetry and left-zero additive and
finite-raw subtractive star identities. Subtractions carry their actual
finiteness premise; no `toReal ⊤` cancellation is used.

## Remaining nonempty-range depth-two distinction

For `q=0`, `moment_gap_right_zero_le_nonplane_markedDepth` and its symmetric
left-zero counterpart package the existing marked-tree bound with depths
`2, …, p+1` (respectively `2, …, q+1`). The original range begins at `3`.
When that original range is nonempty, the depth-two summand remains a genuine
mathematical discrepancy, not a finite-summation or ENN syntax issue. This
module neither deletes it nor asserts that it is logically unremovable.

No FULL promotion or change to the positive-exponent assembly follows from
this boundary packet alone. The general normalized row remains under review.

## Verification

The member source was independently rebuilt under Lean 4.35.0 with the
required warning-as-error, no-auto-implicit and Mathlib-standard-set flags.
The modulo-separated production `Basic.lean` and `Audit.lean` also compile
under the package build. Every one of the 26 reports uses only `propext`,
`Classical.choice` and `Quot.sound`.
