# I.5.21 — PARTIAL report

## Source checked

Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1, Theorem I.5.21 and its proof, read directly from `paper-tex.txt` lines 2373--2387 and 2715--2772. The conclusion is the asymptotic for every finite family of real polynomials, with `±o(1)` multiplying the whole prefactor, so zero or negative signed constants are allowed.

## New compiled component

`I521/Defs.lean` gives a source-faithful finite-splitting model:

* monomials are multisets of linear directions;
* `N(S)` is the exact colour-fibre cardinality;
* the attachment family contains the unchanged complement and the merged product of all `S₀` factors;
* the two excluded terms are exactly the full `S₁=P` splitting and the singleton `S₀=P` splitting;
* the stable and Brownian interfaces have the printed denominators and the Brownian `q(S)=0` restriction.

`I521/Basic.lean` proves the factorization identity, the exact colour-grouping formula, `∑_S N(S)=3^p`, the degree identity `degree(left)+degree(right)+degree(bridge)=p`, and both lexicographic descent lemmas. In a singleton split the left family can retain cardinality but has strictly lower degree; in a full split the right family can retain cardinality but has strictly lower degree. The exports `eq_of_stableRecurrence` and `eq_of_brownianRecurrence` prove uniqueness of signed coefficient families under the respective recurrences and source boundary agreement, by strong induction on `(n,p)`. No positivity or nonzero-limit assumption is used.

## Exact unproved clauses (therefore not FULL)

1. No theorem here evaluates the actual `M.cutLaw r` cluster-monomial expectation or proves its `±o(1)` asymptotic with the source prefactor.
2. Recurrence laws for percolation coefficients and for tree-integrated coefficients remain inputs to the uniqueness theorems. In particular, (I.5.44), its I.5.29/I.5.27/I.5.26 inputs, and the I.4.20/I.5.14 boundary identifications are not proved here.
3. Existing I.5.30 ordered-graph recurrences are not summed into a signed non-plane source-tree-class identity. The existing `sourceClassDiagramSum` is ENNReal/nonnegative and does not supply that bridge. The root-cut identification of tree integrals with the splitting recurrences remains open.

The new result advances the final uniqueness step of I.5.21 only; it does not change the row from PARTIAL and makes no claim about I.5.22 or any downstream limit.

## Verification

Focused commands used `lake env lean -R <own-root> -DwarningAsError=true -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true`, with import-matched `.scratch/I521/{Defs,Basic,Audit}.olean` output paths. Logs: `strict-defs.log`, `strict-basic.log`, and `axioms-audit.log`. All ten audited substantial exports use only `propext`, `Classical.choice`, and `Quot.sound`.
