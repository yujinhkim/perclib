# I.5.8: global first-two factoring estimates

## Additive separated-product comparisons

`I58Factoring/Basic.lean` defines separated weighted two-cluster moments,
their independent-product leading terms, and their all-connected errors on
the actual arbitrary normalized `M.cutLaw r`.

For an arbitrary spatial weight `q` represented by `ofReal`,
`separatedWeighted_eq_tsum` and `independentWeighted_eq_tsum` expand the two
objects by genuine ENN Tonelli identities. The accepted `cutLaw_twoCluster_gap`
then proves pointwise

$$R_y\le L,\qquad L\le R_y+E_y,$$

where `R_y` is the separated moment and `E_y` is the exact all-connected
weighted error. ENN addition is used throughout; no signed infinite subtraction
or `tsum` convention is relied on.

## The actual first two source terms

The first capstone comparisons specialize unit spatial weight to yield

```text
firstSeparated ≤ firstLeading ≤ firstSeparated + firstConnectedError.
```

`firstLeading` is literally `(E|K|)^2 * Σ_{y∈B_r} ⟨y,u⟩²`, and
`firstSeparated_eq_lintegral_volumes` is the literal ball-sum of
`qWeight u y * indN y 0 * (|K_0| |K_y|)`. The first connected error is
`E[|K|² Σ_{y∈K∩B_r}⟨y,u⟩²]`.

The second comparisons give

```text
secondSeparated ≤ secondLeading ≤ secondSeparated + secondConnectedError.
```

Here the leading term is
`|B_r| * E|K| * E[Σ_x ⟨x,u⟩²]`, with the actual `M.ball r` cardinality
preserved. Its raw separated term has
`indN y 0 * (|K_y| Σ_x⟨x,u⟩²)`, and its error is
`E[|K||K∩B_r|Σ_x⟨x,u⟩²]`. These identifications invoke the accepted
`I58Covariance.connectedY/connectedX` transports rather than duplicating or
weakening them.

## Real estimates and moment finiteness

The two-sided additive comparisons yield real inequalities only after
finiteness of both leading term and connected error is proved. A finite first
cutoff moment supplies the first leading term and first error. The second
additionally uses `0 ≤ r` and the accepted `displacementMoment_one_ne_top_of_one`
range/path bridge for the genuine full spatial mean. Nothing assumes that an
ordinary first moment and a displacement moment are the same definition.

Finite-ball evaluation gives first leading as
`(M.cutMoment 1 r).toReal^2 * Σ_{y∈B_r}⟨y,u⟩²`, and second leading with the
exact `|B_r|` factor. With the explicit source-norm directional comparison,
the final real bounds are

```text
|L₁.toReal - R₁.toReal| ≤ (C r²) * (M.cutMoment 3 r).toReal
|L₂.toReal - R₂.toReal| ≤ (C r² + 1) * (M.cutMoment 5 r).toReal.
```

`firstLeading_toReal` and `secondLeading_toReal` expose those terms literally;
the first error may retain its sharper cubed-window form. No infinity is
replaced by zero.

## Scope

This completes the fixed-radius global first-two factoring package. It does
not perform BC aggregation, establish the bare four-term derivative, prove the
every-`r≥1` derivative display, or finish the normalized big-O estimate
(I.5.2). The signed covariances and canonical flux/off-corner assembly remain
separate inputs to those next steps. No FULL promotion is made.

## Verification

Basic, Main and Audit were independently rebuilt in sequence with nested
module roots and strict Lean 4.35.0 flags. The migrated production build also
passes. All seventeen principal reports use exactly `propext`,
`Classical.choice`, and `Quot.sound`.
