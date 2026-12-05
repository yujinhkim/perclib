# General I.5.28 monomial splitting and finite Russo formula

## Finite algebra proved

`VolumeMoments/HigherMoments/I528` supplies the general monomial partition
algebra omitted by the older arbitrary-weight `SpatialPivot` formalization.
A `SourceMonomial` is an ordered list of linear factors. Each occurrence is
3-coloured, and `splitFactor` forgets order only within each colour's multiset.
`splittingSet` is the finite image and `multiplicity` is exactly the fibre card.
Distinct direction occurrences remain distinguishable, while repeated directions
retain their multiset multiplicity. No direction or exponent is flattened.

The package proves:

* `sum_colourings_eq_sum_splitting`: collecting by splitting inserts the exact
  number of colourings;
* `split_add_add_add_of_mem_splittingSet`: listed factors reconstruct the
  original monomial;
* `multiplicity_pos_iff`: listed splittings are precisely those with positive
  N(S);
* `sum_multiplicity`: the total N(S) is `3^degree`, so every colouring is
  accounted for;
* `orderedEval_displacement`: full trinomial expansion through
  `x+(z-y)+(y-x)=z`, preserving attachment, restored-cluster and bridge terms;
* `finiteWeightPartition_eq_sum_splitting` and
  `finiteWeightSum_union_sub_orderedEval`: the complete nonempty-I expansion,
  with complement old-cluster factors and per-monomial multiplicities.

For the actual arbitrary normalized source, `sourceMonomial_eval_displacement`
uses the existing `I527.SourceMonomial.eval` on `M.V`, not a replacement model.
`finiteWeightSum_union_sub_sourceMonomial` proves

`S(A∪B) − S(A) = restoredIncrement latticeDot A B P x y`

whenever finite `A,B` are disjoint. `finiteWeightSum_sourceMonomial_eq_sum_pi`
identifies the left side with the literal ordered `n`-tuple sum. No moment
finiteness, cutoff-law split or attained-radius differentiation is assumed for
these algebraic results.

## Finite-volume Russo, explicitly finite

`clusterWeightMoment` is the ordered product of all `n` finite cluster sums,
allowing distinct signed weights at the indices. The one-edge pivot identifies
all choices of at least one index in the restored component. For both edge
orientations, a genuine merger replaces the corresponding restored component
moment by the full nonempty-I `restoredIncrement` described above, with the
actual attachment and restored endpoints in their source order.

`hasDerivAt_expectation_clusterWeightMoment_restoredIncrement` invokes the
actual finite-volume `hasDerivAt_expectation_cutoff` Russo theorem. Its only
analytic inputs are the existing off-corner condition and kernel derivative.
No positivity or boundedness of signed monomials is needed to differentiate
these finite sums.

**This is not an infinite-volume I.5.28 derivative.** What remains is countable
signed/unbounded monomial flux summability, infinite Russo and expectation
conversion, oriented edge/mass-transport with the real
`β_c |J'(r)|`/length restriction, the exclusion indicator at the pivotal
configuration, and passage from finite cluster subsets to the genuine clusters.
For I.5.29 one must add its leading-order ghost/mixed-cluster factorization,
common error normalization and HD+ estimates. Future lattice-to-ball work must
reuse `Analysis/LatticeBallRiemannAsymptotic`, already in production, not a
duplicate tiling proof. The rows stay PARTIAL.

## Validation

The supplied `I528/validate.sh` was run independently. All seven modules compile
under Lean 4.35.0 with the required strict flags, and `Main.lean` prints the
important capstones with only `propext`, `Classical.choice` and `Quot.sound`.
The migration retains all theorem arguments and definitions, uses the complete
per-directory `PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528` imports,
moves the central axiom report to `Audit.lean`, and then successfully rebuilds
the whole production dependency chain and audit.
