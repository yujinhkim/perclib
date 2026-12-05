# Lemma I.4.17: completed positive-index capstone

## FULL scope, with an explicit source-domain erratum

`Correlation/I417/PositiveCapstone/Basic.lean` contains
`I417IndependentAudit.two_sided_basepoint_of_transitive`, the complete
positive-index two-sided form of Lemma I.4.17 on a genuinely vertex-transitive
independent weighted graph. For every opening profile `π : Sym2 V → unitInterval`
with `π e < 1`, every basepoint `o` and pair `x,y`, full profile-preserving
transitivity at `o`, and every `p,q ≥ 1`, it proves

$$E[1(x\nleftrightarrow y)|K_x|^p|K_y|^q]\le M_o(p)M_o(q)$$

and

$$M_o(p)M_o(q)-E[1(x\nleftrightarrow y)|K_x|^p|K_y|^q]\
 \le \sum_{\ell=3}^{p+q+1}C_{p,q,\ell}\,
 T^\ell(x,y)\,M_o(1)^{2p+2q+1-\ell}.$$

Here
`M_o(r) = ∫⁻ cardFun (cluster ω o)^r ∂(edgeMeasure π)`, so both moment factors
use one common root rather than a mixture of roots or a surrogate mean volume.
The first inequality is retained explicitly: in `ℝ≥0∞`, proving merely
`0 ≤ M_o(p)M_o(q) - rawDiff` would be vacuous. No moment-finiteness,
`toReal`, or finite-window premise is introduced.

The supplied PDF does **not** print an explicit exponent quantifier in the lemma
or its immediately preceding paragraph. Its proof uses a nonempty set of base
and fresh arms. The completed domain is therefore the positive-index reading,
not an unqualified all-natural-index assertion. This interpretation is recorded
rather than silently inserted: the adjacent `ZeroExponentBoundary` packet proves
that `(0,0)`, `(0,1)`, and `(1,0)` are already false for arbitrary coefficients,
because their displayed sums are empty and their diagonal moment gaps are
positive. Other nonempty-range zero-index cases have a separate depth-two issue.
No zero-index extension is claimed here.

The ledger was already FULL for the documented positive-index source theorem;
this packet independently verifies that existing result and its common-basepoint
normalization. It is not a new FULL promotion, and it is not a claim that the
literal all-natural-index reading is valid. This records explicitly how a printed
theorem with a necessary repaired proof is distinguished from a verbatim
assertion of every displayed formula.

## Explicit universal coefficients and genuine matrix powers

`markedGapPoly_eq_source_normal_form` expands the right side literally as

$$\sum_{\ell\in[3,p+q+1]}
  C_{p,q,\ell}\,T^\ell(x,y)\,\chi^{2p+2q+1-\ell},$$

with `χ = I417.meanVol π o`. The coefficients are the natural numbers

```text
composedCoeff p q L =
  q * ∑ ℓ ∈ Icc 2 (p+1),
    nonplaneMarkedCount p ℓ * genCoeff q (L-ℓ).
```

They depend only on `p,q,L`, not on the graph, opening profile, basepoint or
intensity. They are nonnegative integers with no ENNReal division or omission
of plane/multiplicity conventions.

`I417Base.iterPow T L x y` is the actual iterated two-point matrix power. The
polygon identity combines base depth `ℓ` and fresh depth `m` as
`T^(ℓ+m)(x,y) = Σ_w T^ℓ(x,w) T^m(w,y)`. Base and fresh diagram terms have
respective factor counts `2p+1` and `2q`; after summing the mark, the exponent
plus the path length is `2p+2q+1`, and the path range is `[3,p+q+1]`. The outer
`q` is the number of selected fresh terminals.

The underlying summed fresh theorem performs a genuine arm/history fibre
exchange, not a bound summed independently of the marked terminal. The base
coefficients are finite child-swap orbit counts. Both are evaluated using
actual independent product bond measures and the real restore/least-path
phenomena, not named target-diagram premises.

## Boundary and conditional obstruction retained

The positive-index result neither proves that zero exponents were asserted by
the PDF nor repairs every such case. In particular, the existing marked-tree
zero-side bound includes depth two, unlike the printed range beginning at
three. The existing `no_perVertex_twoTerm_constants` theorem is audited only
under its explicit `QZeroDiagInputs` package; non-vacuity of that package is
not claimed, and no concrete transitive-graph countermodel is manufactured
from it. The all-natural-index counterexamples and this conditional diagonal
obstruction are independent numeric checks, not substitutes for the positive
capstone's source proof.

## Verification

The independent capstone and the existing diagonal-obstruction export were
rebuilt with strict Lean 4.35.0 flags before acceptance. The migrated
`PositiveCapstone/{Basic,Audit}` also builds under the package rules and the
direct required-flag audit. All reports use only `propext`,
`Classical.choice`, and `Quot.sound`.

The separate [zero-exponent boundary document](CRITICAL_LRP_I417_ZERO_BOUNDARY.md)
retains the evidence concerning the omitted quantifier. The positive-index row
was already FULL before this audit; its status is unchanged. The 75-row tally
remains **39 FULL / 31 PARTIAL / 5 NOT FORMALIZED**, and the HTML dashboard is
intentionally not regenerated until the user's requested 67-FULL target is
genuinely reached.
