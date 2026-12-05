# I.5.21 signed non-plane bridge — PARTIAL

## Source and scope

Checked Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1,
Theorem I.5.21 (PDF p. 79), Proposition I.5.30 and displays (I.5.47)–(I.5.48)
(pp. 87–89), and the recurrence argument (I.5.44)–(I.5.46) (pp. 90–91), using
`.ultramath/smx9gn1vj/m1/work/source.txt` lines 4761–4793 and 5240–5576.
Also checked the prior accepted splitting/uniqueness package in
`.ultramath/smx9gn1vj/m3/I521`; none of it is duplicated here.

This is a source-faithful combinatorial/analytic bridge, not a FULL promotion.
No canonical excursion measure `N`, actual percolation moment, moment limit,
boundary identification, or `±o(1)` statement is introduced as a hypothesis.

## New checked components

### `I521/Defs.lean`

Defines real (signed) `subtreeWeight`, `positionIntegral`, plane source sums,
`sourceClassDiagramSum`, and root-cut terms. The non-plane index is literally
`RTree.swapOrbits (Fin n)`, the same child-swap class used by the existing
nonnegative `I111.sourceClassDiagramSum`; there is no positive-coefficient
substitute. Only labelled leaves carry tests. Internal vertices have weight
one. The root leaf `0` of the paper is deleted and pinned at zero, with the
remaining `Fin n` leaves integrated over product measure.

### `I521/Basic.lean`

* `subtreeWeight_eq_of_mem_swapFiber` and
  `treeDiagram_eq_of_mem_swapFiber`: child swaps preserve signed diagrams.
  Only commutativity of real multiplication is needed.
* `planeLabelledDiagramSum_eq`: the plane sum is exactly `2^(n-1)` times the
  non-plane class sum. This is an identity of arbitrary real numbers, so zero
  and negative coefficients are retained.
* `sum_rootCutTerm_powerset`: production's actual `RootCut` bijection reindexes
  the signed plane continuum sum over every ordered root cut `(A,Z\A)`.
* `two_pow_mul_sourceClassDiagramSum_eq_rootCuts`: the corresponding exact
  non-plane identity for `n≥2`.

### `I521/Factor.lean`

* `subtreeWeight_mapLabel_inl/inr`: restriction of joined test families is
  compatible with recursive tree weights.
* `integral_rootCut_product`: proves both Fubini steps and the product
  factorization for an arbitrary real three-factor integrand. Its only
  substantial premise is joint integrability of that complete integrand;
  no product identity or separate recurrence is assumed.
* `positionIntegral_joined_node`: for a node joining trees on `β` and `γ`, the
  sum-type position space is transported by the measure-preserving equivalence
  to `(β→E)×(γ→E)`. The joined signed integral equals the parent-position
  integral of `G(0,w)` times the two independently integrated subtree weights,
  under the displayed joint-integrability premise. This is the analytic step
  needed after a combinatorial root cut, not a restatement of it.

### `I521/Audit.lean`

Audits all ten substantial exports. Every one uses only `propext`,
`Classical.choice`, and `Quot.sound`.

## Exact remaining gaps

1. Production's `stable_tree_recurrence` and `posDef_brownian_tree_recurrence`
   quantify over ordered graphs on `Fin(k+1)`. A canonical vertex enumeration
   and diagram identity between those `spatialIntegral`s and the present RTree
   non-plane classes is still required.
2. The root-cut here is the recursive root node. Displays (I.5.47)–(I.5.48)
   sum over every ordered edge with that edge replaced by `κ*κ` or
   `κ*1_B*κ`. The arbitrary-edge atlas decomposition, convolution insertion,
   unit-ball coordinate, and translation/change of variables are not yet coded.
3. The paper's three coordinates for each selected monomial must be expanded
   into the accepted `leftFamily`/`rightFamily`/`bridgeDegree` algebra, with the
   exact colour multiplicities `N(S)`, both exclusions in `S'`, and the Brownian
   restriction `q(S)=0`. The present root-node factorization does not assert
   that assembly.
4. The displayed joint-integrability hypothesis still needs to be instantiated
   for the actual stable and Brownian source kernels and grouped monomials.
   Recurrence-to-moment limits, I.4.20/I.5.14 boundary agreement, canonical `N`,
   and the final asymptotic with `±o(1)` remain outside this component.

Accordingly these files do not prove (I.5.45), (I.5.46), or Theorem I.5.21 and
make no FULL-row claim.

## Verification on production base `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`

Toolchain: Lean 4.35.0. All checks used the production package environment,
`-R <own-root>`, `-DwarningAsError=true`, `-DautoImplicit=false`,
`-Dweak.linter.mathlibStandardSet=true`, and import-matched outputs in
`.scratch/I521`. The command prefix was exactly
`LEAN_PATH=<own-root>/.scratch lake env lean`; Lake retained all production
entries and appended the local import directory.

Passed, in dependency order:

```
lake env lean -R <own-root> <strict-options> -o <own-root>/.scratch/I521/Defs.olean <own-root>/I521/Defs.lean
lake env lean -R <own-root> <strict-options> -o <own-root>/.scratch/I521/Basic.olean <own-root>/I521/Basic.lean
lake env lean -R <own-root> <strict-options> -o <own-root>/.scratch/I521/Factor.olean <own-root>/I521/Factor.lean
lake env lean -R <own-root> <strict-options> -o <own-root>/.scratch/I521/Audit.olean <own-root>/I521/Audit.lean
```

`strict-defs.log`, `strict-basic.log`, and `strict-factor.log` are empty on
success. `axioms-audit.log` contains exactly the standard-axiom results. A
source scan found no `sorry`, `admit`, `native_decide`, custom `axiom`, or
forbidden campaign shortcuts. No production or sibling file was modified and
no package-wide build was run.
