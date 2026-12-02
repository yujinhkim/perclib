# Scoped successor packets: `smx5gfhw9`

This note records all eight independently reviewed and accepted packets of
Ultramath `smx5gfhw9`, in nine Lean modules. The source is Hutchcroft,
*Critical long-range percolation I*, arXiv:2508.18807v1. The run has ended
solved, but host-tree orientation and four-point terminal assembly still have
explicit downstream gaps. This note is not itself a full-validation marker.

## Finite-subgraph means and the sharpness endpoint

`MomentMonotonicity/Exhaustion/Subgraph.lean` proves measurability of restricted
connectivity and, along a monotone cofinal exhaustion, equality of the infinite
cluster mean with the supremum of induced-subgraph means. The proof uses actual
restricted paths and monotone convergence, not unrestricted finite-window
volumes. Each approximant is also identified with an expectation under the
finite independent law on the induced internal edges. Canonical boxes satisfy
the same convergence, and a finite uncut mean is equivalent to one finite bound
uniform over induced-box means. Termwise finiteness alone is not used as such a
uniform bound. This does not supply the cited Theorem I.2.14 lower estimate or
unconditional critical-mean divergence.

`SharpnessEndpoint/Main.lean` proves the complementary supercritical endpoint:
with a nonempty percolating set and $\beta>\beta_c$, translation invariance and
the finite-first-moment/no-percolation theorem imply infinite uncut mean at the
origin, hence at every root. The finite-mean intensities lie in `Iic β_c`, and
criticality is their only possible point outside `Iio β_c`. The exact
conditional first-infinite-mean threshold reformulation is proved as well.
This is not the missing all-subcritical sharpness: `SubcriticalFiniteMean`
remains a hypothesis wherever it is used, and zero percolation probability is
never used to infer finite mean.

## Concrete cutoff covariances

`Analysis/GyrationMoments/Covariance.lean` defines the actual matrix
$$\Sigma_r(i,j)=\sum_y x_i x_j\,\tau_r(0,y),$$
normalized by the gyration numerator. Finite gyration proves absolute summability
of all coordinate weights before the sum exchanges. The file proves the exact
directional quadratic form, symmetry/PSD, the unnormalized trace, unit trace
under finite nonzero normalizers, and identity with the source denominator
$\xi_2(r)^2 E_r|K|$ under its finite nonzero first-moment hypotheses. The
Gaussian covariance bilinear form and exponential-time characteristic function
are identified with the normalized directional second moment.

For an explicitly supplied genuine matrix limit, PSD passes to the limit, as
does unit trace under eventual finite nonzero normalizers. Independent
convergence of every nonzero normalized directional moment to a strictly
positive limit proves PosDef and absolute continuity of the stopped Gaussian.
These implications do not assert that a matrix is positive because a real
shadow vanishes or because `toReal ⊤ = 0`. Canonical matrix convergence,
nonzero normalized limits, directional positivity, the alpha-case split and the
source displacement limit remain unproved.

## CRT scalar total-length integral

`LevyAnalysis/CRTLength/Basic.lean` proves, for $a>0$,
$$\int_0^\infty t^{-3/2}e^{-a(t+t^{-1})}\,dt=\sqrt{\pi/a}\,e^{-2a},$$
and, for $x>0$,
$$\int_0^\infty t^{-3/2}e^{-t/2-x^2/(2t)}\,dt
 =\sqrt{2\pi}\,x^{-1}e^{-x}.$$
The substitutions $t=s^2$, inversion, and $u=s-s^{-1}$ give an exact Gaussian
attack with explicit integrability and Jacobian steps. The paper's
proportionality is strengthened to an exact equality.

This is an analytic input to I.5.24 only. It does not construct a CRT, its mass
measure, normalized distance arrays, mass-biased samples, or a spatial
superprocess. I.5.24 and the other five root-level unproved statements remain
unchanged.

## Second root-arm mixed-sixth class

`Correlation/SixPoint/MixedSixth/SecondRootArm/{Defs,Main}.lean` proves every
`Fin 15` label of the previously missing literal `SevenShape ... 0 2` event.
The two attachment terminals and $Q,Q'$ are exchanged, while all nine walks
remain present. A proved edge-list permutation preserves global `Nodup` and
both landing hypotheses, yielding the accepted RootArm certificate at $(2,0)$
after this exchange. An explicit involution reindexes the sixfold label sum and
gives the exact $(E|K|^2)^2(E|K|)^5$ ENNReal bound without finiteness premises.
A collapsed non-vacuity witness retains arbitrary coincident terminals. This
is not the full coefficient union, the 840-to-945 argument, or I.4.16 itself.

## Actual higher-DFS copy exchange

`HigherRouteGeometry/Continuation/Symmetry/Basic.lean` compiles the actual
multi-terminal stopped DFS to a finite decision tree. It proves well-formedness,
all-`S`, exact `evalSet`, route decidability, and a native complete continuation
for continuation/HK. No old first-target route is substituted for the higher
last-discovery route.

The configuration-dependent `higherCopyExchange` flips only the two copies off
`evalSet T₂ ν`. Deterministic self-support proves that this preserves the
higher DFS and hence `S`. The flip is involutive and has exact
`copy false`/`evalFirst` interchange identities. Singleton Bernoulli masses are
preserved, leading to image-measure preservation for this adaptive involution.
Consequently a good-orientation event and its exchanged image cover the joint
numerator with exactly the source factor two.

The final theorems retain `Gd ∪ exchange '' Gd`, or the equivalent
good/opposite-orientation dichotomy, as the geometric input. They do not assert
that input, construct the host SharedTreeSplit, evaluate the good event by
vdBK, or sum terminal partitions. This is a native symmetry interface, not a
complete I.5.10 proof.

## Host-tree geometry and conditional square assembly

`HigherRouteGeometry/HostSplit/Basic.lean` extends the concrete active DFS path
into a spanning tree of the actual visited subgraph, retaining its simple path
and all revealed/open edge certificates. The crossing induction proves that the
final active-path endpoint is a retained terminal. Deleting the first edge after
the attachment determines two connected acyclic components, with the deleted
edge assigned to the last-terminal side; singleton cuts handle the degenerate
case. Transport to the original host yields an actual `SharedTreeSplit`.

The resulting $L,R$ are the retained terminals in the two actual pieces and
cover `A.erase missing`. Their nonemptiness follows from opposing root/last
positions, but they may use root as a witness. The stronger root-free nonempty
terminal split of the final source sum is not constructed. Tree edges are proved
open in the first configuration only; second-copy/right-piece openness,
orientation and vdBK realization remain absent.

`HigherRouteGeometry/Assembly/Basic.lean` proves route-mass comparison, exact
nonempty subset counting, finite ENNReal Cauchy--Schwarz, and terminal
square/max comparison with the sharp intermediate coefficient
$$2(|A|-1)^2(2^{|A|-2}-1),$$
hence $54$ at four terminals. It retains all splits, including the full four-
terminal third shape, rather than asserting the I.5.10 two-alternative display.
Input adapters handle pointwise realization and the weaker exact measure-
numerator bound separately, with the factor-two/interface hypotheses explicit.
Exact missing-route partition `hsplit`, host geometry/copy realization,
canonical lattice specialization and infinite-volume passage remain open.

## Review boundary

Every included packet was read and independently rebuilt with the required
strict flags by the coordinator, with only `propext`, `Classical.choice` and
`Quot.sound` in its axiom reports. Member-packet checks are not a substitute for
the fresh production/mirror validation and HTML-generation gate.
