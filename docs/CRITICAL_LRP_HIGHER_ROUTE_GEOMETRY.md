# Directed four-point path vdBK geometry

`Correlation/Gladkov/FiniteDFS/HigherRouteGeometry/Basic.lean` was accepted
and independently rebuilt from `smx54j170/m7`. It is a supporting geometric
component for Hutchcroft I.5.10, not the source theorem.

## What is proved

Let a genuinely simple walk `p:a→b` be open in both configurations, with
`v₁,v₂` on its support. Two paths `q₁:z→v₁`, `q₂:z→v₂` are open in the
respective configurations and avoid the revealed edge set `S`. If `y` also
lies on `p`, the order/position split constructs finite forcing certificates
for either `conn a y ∩ conn a z` together with `conn b z`, or `conn a z`
together with `conn b y ∩ conn b z`. The prefix/drop suffix walks are
edge-disjoint by genuine simplicity of `p`; every other shared edge comes
from a connector excluded from `S`. Hence `I∩J⊆Sᶜ`, not the incorrectly
extracted bare-`S` condition.

Reversing attachment order supplies the two copy-swapped alternatives. The
resulting four-event union consists of literal finite-tree `vdbkEvent`s,
using the production adaptive amalgam. `fourPointPathVdbk_le` proves the
corresponding product-Bernoulli bound
$$2\big(P(ay,az)P(bz)+P(az)P(by,bz)\big),$$
where `P(ay,az)` denotes the probability of the *joint* event, not its
factorization into independent arms. A concrete shared-ray-path example
checks non-vacuity, including nil connector arms.

## Comparison with the cited higher-order proof

The versioned [paper II
HTML](https://arxiv.org/html/2508.18808v1#S3.Thmthm1), Theorem II.3.1 and its
proof through equations (II.3.4)–(II.3.5), starts with a depth-first snapshot
tree connecting all but one target. Its two later continuation paths connect
the unseen target back to any attachment vertices of that snapshot tree. It
then splits a **general shared tree**, including trivial vertex trees, uses a
symmetry/probability-one-half argument, handles all nonempty terminal
partitions, and squares/assembles each route estimate. This is more than the
specialized path-certificate/component implemented here.

Accordingly, this module does not supply higher DFS routes or their
continuation/HK numerator, general shared-tree geometry, all terminal
partitions, the four-point square estimate or any infinite-volume limit.
Although the events match two partition products in that argument, many
other alternatives and the full source-domain reduction remain. I.5.10 stays
NOT FORMALIZED. Existing nearest-neighbour-ray calculations do not generate
a counterexample to its actual positive long-range lattice law and are not
used to obtain one here.
