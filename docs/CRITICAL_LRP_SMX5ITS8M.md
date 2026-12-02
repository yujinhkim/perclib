# Scoped successor packets: `smx5its8m`

This note records all eight independently reviewed and accepted directions in
Ultramath `smx5its8m`, plus the coordinator's almost-everywhere native assembly.
The source is Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1.
The run has ended solved. The paper is not completely formalized; I.5.10 remains
NOT FORMALIZED pending its literal infinite-lattice statement, and all other
unproved source inputs retain their explicit boundaries.

## From host tree to exact root-free realization

`HigherRouteGeometry/HostSplit/RootFree/Basic.lean` proves that the final
retained endpoint was newly discovered and is not the root, using the concrete
first transition to all-retained-found and the already visited root. The side
of the last endpoint supplies a nonempty root-free terminal set. Its finite
complement contains root and forms an exact disjoint cover of all retained
terminals. Both host orientations are constructed, with unique off-revealed
connectors and revealed/open first-copy tree edges.

On revealed coordinates `evalFirst` agrees with `copy false`, by expanding
`amalFirst`. This supplies the missing right-tree/second-connector openness in
the actual second copy. `exists_source_realization_nativeHigherDfsContinuation_rootFree`
therefore establishes the literal pointwise Assembly realization for the source
powerset domain, not just nonempty terminal witnesses. The separate
`Continuation/Realization/Basic.lean` packages the corresponding native
second-copy realization with its coordinate-level support proof.

`Continuation/Orientation/Basic.lean` defines the actual good orientation: a
root-to-first-attachment path meeting the second connector only at its own
endpoint. Reciprocal prefix inclusions along a simple path force attachment
coincidence. The other attachment order is supplied by the real
`higherCopyExchange`. Host-supported edge probabilities supply this dichotomy
almost everywhere, yielding the exact factor two into the good event and a
literal adaptive vdBK certificate. `Assembly/NativeGood/Basic.lean` estimates a
single-oriented good event by the full terminal split sum, then applies the
actual exchange exactly once, with no inner factor two, and reaches the
conditional four-terminal square coefficient 54.

## Exact route partition and completed finite assembly

`HigherRouteGeometry/Partition/Basic.lean` compares the concrete stopped DFS
executions rather than asserting equal stopping times. It proves route
disjointness from retained-terminal membership and last-discovery exhaustion on
host-supported `jointConn A`. The resulting almost-sure identity is exactly

$$\mathbb P(\text{jointConn }A)=
\sum_{a\in A\setminus\{a_0\}}
 \mathbb P(\text{higherRouteAt}_a\cap\text{jointConn }A).$$

The singleton obstruction is separate, so $2\le |A|$ and $q=0$ off host are
explicit. With root and connectivity assumptions this supplies Assembly's
literal `hsplit`, without assuming the measure identity it is meant to prove.

The coordinator-only `Assembly/NativePartition/Basic.lean` applies the root-free
realization to the actual diagonal native joint event. Host support of both
copies is established almost everywhere, and both orientations give exact
adaptive vdBK events with the complementary terminal reinsertion proved. These
yield

$$\mathbb P(R_a\cap\text{jointConn }A)^2
 \le2\mathbb P(R_a)\sum_{S\ne\varnothing}
 \tau(S\cup\{a\})\tau(A\setminus S).$$

Continuation/HK supplies the lower bound, and Cauchy–Schwarz supplies the
remaining exact terminal sum/max comparison. The completed theorem
`higherGladkov_four_sq_le_54_majorant_native` keeps only finite host data,
$root\in A$, $|A|=4$, and $q=0$ off host:

$$\tau(A)^2\le54\,M.$$

Here $M$ retains **all three terminal partition factors**, including the third
four-point split. The coefficient is the sharper intermediate $2$ of the
source proof, not its looser headline constant. This completes the generic
finite-host assembly: there is no remaining realization, route-partition, or
orientation hypothesis. It is not yet a statement about the source's literal
infinite-lattice I.5.10 or a two-alternative reduction.

## Concrete directional covariance limits

`Analysis/GyrationMoments/DirectionalCovariance.lean` uses the actual source norm
ball $\{\rho\le1\}$ and proves compactness and integrability there. An explicit
nonempty open subset gives strict positivity of its directional and radial
quadratic integrals. The normalized source-ball matrix has the exact expected
quadratic form, unit trace, and positive definiteness; no arbitrary positive
limit is supplied.

For $\alpha<2$ and $\alpha=2$, full normalized-cutoff matrix convergence is
proved by polarization from the actual directional asymptotics, including
$r^4\log r$ in the critical case. The normalized ratio is the source-ball ratio.
For $\alpha>2$, the accepted exact gyration ODE gives directional limits as a
ratio of its two explicit coefficients; polarization constructs
`exactGyrationCovariance`, with strict positivity and trace one. Eventual
gyration finiteness comes from the positive radial asymptotic, not from treating
`toReal ⊤ = 0` as a value.

The unnormalized model asymptotics and exact derivative equations remain
inputs. No canonical proof of those ODEs, displacement process, or ledger
upgrade is claimed.

## Inverse-Gaussian and biased Gamma scalar laws

`LevyAnalysis/CRTLength/Probability/Basic.lean` constructs a genuine restricted
Lebesgue measure for the inverse-Gaussian mixture. Its positive measurable
density has unit mass, exact mean $x$, and exact Laplace transform
$x\mapsto\exp(x-x\sqrt{1+2s})$ for $x>0$, $s\ge0$, with the first-moment and
Laplace integrands proved integrable at the measure level. The substitution is
checked with the exact Jacobian and exponent changes.

The paper's final biased scalar total-length law is recorded separately as
`gammaMeasure (2n-1,1)`, with unit mass and positive density for $n>0$. This is
not misidentified as the inverse-Gaussian mixture, and is not derived from a
CRT mass mixture. No CRT samples, mass-bias coupling, Gamma-duplication,
independent-exponential subdivision, distance arrays, or I.5.24 are claimed.

## Mixed-sixth attachment on the first spine

`Correlation/SixPoint/MixedSixth/RootSpine/{Defs,Evaluation,Main}.lean` proves
the previously absent literal $j=0,i=5$ class for every `Fin 15` label. The
first joint uses the split root arm and $Q$; the other uses both outer arms and
the reversed continuation to $v$. All nine original walks and global `Nodup`
are retained, along with both landing events, seven disjoint certificates and
exact ENNReal peels. The two halves of $s_1$ occur as distinct residual links,
not as a spurious factor two. The exact total bound is
$(E|K|^2)^2(E|K|)^5$ with no moment-finiteness premise. This is a component,
not arbitrary Lemma I.4.16 or its constructive-840-to-printed-945 assembly.

## Validation boundary

Every packet was read and independently rebuilt with strict flags by the
coordinator, with only standard axioms reported. The coordinator's wrapper was
then elaborated separately. Production full validation, independent mirror
validation, and refreshed HTML are separate gates; member reports alone do not
imply them or source-level completion.
