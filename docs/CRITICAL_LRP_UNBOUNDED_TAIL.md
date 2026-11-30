# Untruncated revenue and capped answer-stream KL

`DecisionTree/Revealment/UnboundedTail.lean` removes the cap from the **revenue** in the adaptive
KL/revealment inequality. For each $j\le n$, $j\le\min(n,|K|)$ is equivalent to $j\le|K|$, so a
cap-$n$ revenue is the $n$-th finite partial sum of the genuine unbounded cluster-volume tail. The
statements preserve that level distinction rather than replacing a finite tail count by a finite
window assertion.

For $j=n+1$ and infinite $|K|$ the equivalence is false; this is recorded explicitly. The finite cap
revenues are monotone partial sums, with supremum the genuine tail series
$\sum'_j P_{\beta_1}(j+1\le|K|)$. Consequently both exact and upper-bound incident-weight forms hold
with that untruncated revenue on the right. The connection to canonical halting probabilities is
proved at the same law.

## What the real summability argument gives

`klStream_eq_chain_of_nonneg` presents each finite divergence depth as a nonnegative increment.
Nonnegative `stepKL`, including the zero-weight edge case, gives monotonicity of the finite KL
partial sums. The uniform revenue majorant then supplies **both** summability of the cap-$n$
answer stream's real KL series and its bound, without inserting the forbidden bare-summability
premise of `Revealment/AllTimeObstruction`.

The two finiteness assumptions are kept explicit: the incident coefficient is not `⊤`, and the
untruncated cluster-tail series is not `⊤`. The second is a finite lower-intensity mean in the
intended application, not a consequence of incident row summability. It is deliberately not
asserted from `SourceModelRowSum`, which is a different object.

The integrated statements use nonnegative $J$. The zero-weight edge has the same degenerate
conditional law at both intensities, so its divergence contribution is zero. This makes the
argument applicable to the source kernel including its loop term.

## Cap nesting and accuracy boundary

`CapNesting.lean` shows that smaller-cap transcripts are prefixes of larger-cap transcripts at the
same configuration, and therefore have a subset of queried edges. This is structural input for a
future comparison, not a proof that capped KLs are monotone, nor a data-processing comparison.

Even the cap-uniform bound on a supremum of capped replay t budgets still does **not** identify
that supremum with the KL of an infinite-depth exploration. The source's relative-entropy proof
uses lower semicontinuity for infinite answer streams. The layer-cake equality of the untruncated
tail series with the mean is a separate input. Finally, the full Borel-computed event comparison
and the near-critical tail are not claimed by this file.

## Audit example: why discovered-set charging is essential

`SourceRevenue.lean`, with weights and the example tree in `Models/MatchingRevenue/Defs.lean`,
gives a unit-weight perfect matching with incident sum one at every vertex of an infinite graph.
A non-repeating two-edge tree at that model reveals weight two while its proposed cap-one revenue
is one, at a genuine canonical long-range probability law. Non-repetition alone therefore does
not supply the exploration's structural bound on queried edges. A singleton discovered set cannot
meet both queried matching edges. The corresponding matching-model budget application with correct
charging is also proved, so this is a test of hypotheses, not a source contradiction.
