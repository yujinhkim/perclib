# Finite decision-tree frontiers and event data processing

`Analysis/DecisionTree/Frontier.lean` is the independently rebuilt, migrated `smx2xm106/m4`
package. `transcript_mem_frontier` proves that every depth-$k$ transcript belongs to the explicit
finite set `frontier T k`. Every member is lawful and either has length $k$ or has halted. This
includes the honest frozen `none` branch; it does not assume termination.

For nonrepeating `T`, the frontier fibres have canonical product masses. `sum_atom_mass` proves
normalisation and `atom_toReal` proves that those masses are strictly positive when edge weights
and intensity are strictly positive. These premises are genuine: nonrepetition supplies the required
edge distinctness for the product-cylinder formula.

`bkl_atomUnion_le_depthKL` is finite-support data processing for a union of transcript atoms.
`event_mass_sq_le_depthKL` gives its squared-difference counterpart, with explicit event-mass
interiority premises. The depth-one `rootTree` instance evaluates the entropy exactly to one
Bernoulli divergence, and proves its Lemma-3.3 bound. The focused axiom audit reports only
`propext`, `Classical.choice`, and `Quot.sound`.

## Orientation and remaining gaps

The coarse-graining proof is stated in the `β₂`-first direction. That is a valid separate inequality,
but it is **not** the source's $D(P_{\beta_1}\Vert P_{\beta_2})$ chain-rule or revealment budget.
The source explicitly samples the first answer sequence $X$ at $\beta_1$ and takes expectations at
$\beta_1$; the reverse entropy cannot be interchanged with the source budget. The existing
`SharpFiniteBox` two-point orientation witness also refutes that interchange.

The finite frontier therefore does not discharge source `hKL`/`hDM` inputs, nor the reverse-budget
hypothesis of an older generic `twoIntensity_tail_le_sum` interface. No adaptive entropy chain,
canonical revealment estimate, Borel-computability of the cluster-tail event, limit as $k\to\infty$,
infinite-volume comparison, susceptibility bound, or critical tail is claimed here. Construction of
these source-critical-paper-direction results remains open.

The independent report and rebuild passed. Migration supplied ordinary module/public headers and
resolved the duplicate transcript identity helper by an explicit suffixed declaration without
changing its mathematical content. The package retains its candidate's explicitly set linter options.
