# Canonical adaptive query plans and finite-dimensional KL

`Analysis/DecisionTree/AdaptivePlan/{QueryPlan,CanonicalFibre,FiniteKL,Freshness,ExpectedWeight,Audit}` joins the
finite-query-plan KL chain to the actual infinite-edge canonical product measure. It is a finite
depth result, not the final two-intensity comparison or critical-volume tail.

## Faithful reconstruction, not an imposed enumeration

For a `DecisionTree E` and `∀ L, T.step L ≠ none`, `wordHistory T e₀ n x` reconstructs a lawful
history from every `x : Fin n → Bool`. The default edge `e₀` occurs only in the definition of the
plan at impossible halting steps. Each recorded query is determined by the preceding answers,
and `wordHistory_getElem` identifies it with the existing `QueryPlan.qe`.

The exact bridge `ans_eq_iff_transcript_eq_wordHistory` says, at every word and for every
configuration `u`,

$$\operatorname{ans}(\operatorname{toQueryPlan}(T),u,n)=x
 \iff \operatorname{transcript}(T,u,n)
 =\operatorname{wordHistory}(T,e_0,n,x).$$

The identity needs no finite edge type, fresh-edge premise or finite path-depth counterexample.
Nonhalting is stated explicitly. Its strength is genuine word realization, rather than only
injectivity of answer prefixes on existing lawful histories.

## Canonical fibre mass and the finite Dirac law

With nonrepetition added, `longRangeMeasure_ans` computes each such answer fibre under the
canonical long-range law as the product of `bem` weights of its reconstructed queried edges.
`measurable_ans` derives measurability from the honest finite-transcript cylinder events. There
is no fixed global `ℕ → E`, finite edge set, global a.s.-halting or truncation argument.

At positive weights and intensity, `wordMass` packages strictly positive finite masses.
`answerLaw_eq_diracSum` identifies the measurable canonical pushforward onto `Fin n → Bool`
with the finite Dirac sum already used by `RelativeEntropy/FiniteDirac`. This means that the
actual model laws are present at the finite entropy bound, not merely a similar abstract sum.

## Exact KL, and its finite-vertex budget

`klDiv_ans_eq_klPath` proves that the measure-theoretic `InformationTheory.klDiv` of two such
canonical answer laws is `ENNReal.ofReal (klPath J β₁ β₂ (toQueryPlan T e₀) n)`. The direction is
$D(P_{\beta_1}\Vert P_{\beta_2})$, with the first measure taken at $\beta_1$. The equality is for
arbitrary countable `V`, positive edge weights and positive intensities.

On finite `V`, `klDiv_ans_le` instantiates the existing conditional entropy chain and Lemma 3.3
without inserting another entropy estimate as a premise. It gives the source-oriented bound by
$((β₂-β₁)^2/(2β₁))∑_e J_e\,\operatorname{rev}_{β₁}(e)$. This transports the established finite
query-plan argument to the canonical answer law. `Freshness` establishes the original freshness
interface independently when a later fibre proof needs it. `klDiv_ans_le_expectedQueryWeight` also
removes the finite-vertex restriction from the per-edge entropy step: on any countable `V`, it
bounds the actual canonical answer-law KL by
$((β₂-β₁)^2/(2β₁))\,∑_{i<n}\mathbb E_{eta_1}[J(T_i)]$, represented by a finite sum of answer-word
masses times their next-query edge weights. It does not identify this with canonical revealment.

## Boundaries left open

The weighted-infinite-edge budget is not identified with canonical revealment here. In particular,
the finite sum over `Sym2 V` is not a proof of the required infinite sum/Tonelli identity, and a
uniform-in-$n$ bound is still missing. The last inequality does not identify the existing `rev`
with a cluster exploration's revealment or discovered-set expectation. There is no critical-tail
transfer, generalized Pinsker comparison, Borel-computability theorem, `SusceptibilityBound`, or
completed Hutchcroft theorem.

The bridge deliberately uses a nonhalting tree. A halting tree's `none` symbols need a different
finite support analysis or one of the already established finite halted laws; they are not silently
replaced by arbitrary Boolean answers. The corresponding finite support of zero-mass `none` words,
the canonical one-arm normalization, and the ambient-window event/moment premises remain visible
work for subsequent layers.
