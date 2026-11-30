# I.5.10: obstruction to arbitrary-weighted-graph transfer

`Analysis/I510Degenerate` evaluates the square display of Lemma I.5.10 on the independent nearest-
neighbour ray. This is a source-fidelity warning about the **carrier**; it is not an assertion that
the paper's particular lattice theorem fails.

For edge intensity $t$, the pairwise-distinct tuple $(x,y,z,w)=(0,2,3,1)$ has four-point
probability $t^3$. The two displayed alternatives factor as $t^3 t^2 t^2$ and $t^3 t t^3$, hence
both are $t^7$. The formal theorem `exists_ray_pairwise_distinct_counterexample` gives, for every
real `C`, a homogeneous ray violating the displayed inequality. It proves the conjunction of
acyclic-path event simplifications, the exact two-point masses, and the subsequent strict
comparison in Lean, not merely a numerical simulation. A secondary `w=x` calculation gives the
analogous $t^6$ versus $t^8$ diagnostic.

The paper instead quantifies over its long-range lattice measures $P_{\beta,r}$ on $\mathbb Z^d$,
$\beta,r\ge 0$. The nearest-neighbour ray is not an instantiation of that positive long-range
kernel. Therefore this example rules out a direct universal arbitrary-weighted-graph transfer,
without refuting the source model or settling Lemma I.5.10. A more general proof must retain the
specific long-range family, cutoff and normalization; a generic use of the first Gladkov theorem
does not supply the square estimate. This is not recorded as a paper error or as a weakened
replacement theorem. I.5.10 remains NOT FORMALIZED.
