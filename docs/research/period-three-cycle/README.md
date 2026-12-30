# Finite exclusion for three-periodic Hamilton colors

The frozen Lean proposition for [Lean4Human topic 0243](https://github.com/lean4human/L4H-20261229-170631-0243-MonochromaticReachabilityOrRainbowDirectedTriangle) asks for either a rainbow directed triangle or one vertex with a monochromatic directed path to each other vertex. The path color can depend on the destination. The local source is at baseline `935dcf9f5fe2141f61b81992ed7a470c6f27d900` and has SHA-256 `28e09b9e2259b6d8910a87887f7f919c2d63d6d27d2d6e2a404325ce573bfde4`. The theorem is Conjecture 1.2 in Georgakopoulos and Sprüssel, *On 3-coloured tournaments*, arXiv:0904.1967v2. Their Problem 2.1 on page 5 asks whether a minimal counterexample can have the three colors repeating along its obstruction Hamilton cycle. [Fixed source](https://arxiv.org/pdf/0904.1967v2#page=5)

Independent LRAT replay excludes such a three-periodic obstruction at orders 3, 6, 9, 12 and 15. The order-15 certificate uses the symmetry reduction described below. The general order-9 exclusion agrees with AlyciaBHZ’s later reported SAT result for the minimality-strengthened model. The same comment reports the earlier cyclic encoding only through order eight. The Lean reduction there formalizes the obstruction cycle from Shen Minggang’s lemma. The finite CNF claims passed both standalone LRAT replay and runtime execution of Lean 4.35.0’s checker. The graph-to-CNF translation below is a mathematical argument. It has not been formalized in Lean. [Issue #2](https://github.com/lean4human/L4H-20261229-170631-0243-MonochromaticReachabilityOrRainbowDirectedTriangle/issues/2#issuecomment-8196416227)

## Translation to SAT

Take a counterexample minimal under taking nonempty induced subtournaments. Use Lemma 2.1 from the paper to label vertices modulo its order `n` so that the obstruction Hamilton cycle has each arc from `i+1` to `i`. Then `i` reaches every distinct vertex except `i+1` by some monochromatic directed path. The arc direction is also forced by the absent reachability and the tournament axiom.

For each ordered pair of distinct vertices and each color `a`, let `X(i,j,a)` mean a direct arc of color `a`, and `R(i,j,a)` mean that there is a monochromatic walk of color `a` from `i` to `j`. Removing cycles from a walk preserves its color and gives a path. Each actual counterexample assigns all of these variables. It satisfies each constraint below.

- Exactly one of the six arc literals for each unordered pair is true.
- Every direct arc is a walk. Two successive walks of one color concatenate. The transitivity clauses only need distinct endpoints because every variable refers to distinct vertices.
- Each directed triangle has two edges of one color. The encoding anchors the minimum of its three indices first and checks both cyclic orientations.
- No vertex reaches its successor, and every ordered pair of distinct non-successors admits some color.
- Proposition 2.4 says that every vertex has two different incoming colors and two different outgoing colors. Theorem 3.1 says that all three colors occur among the combined incident arcs at each vertex.

The optional periodic input sets `X(i+1,i,i mod 3)` with the vertex addition taken modulo `n`. For orders divisible by three, a permutation of the color names converts the source's order of red, green and blue into this order. For the general input the Hamilton cycle has a color turn, because following a monochromatic Hamilton cycle would let every vertex reach its successor. Rotation and a color permutation put the first two reverse cycle arcs in colors 0 and 1.

For `--symmetry`, use lexicographic order on the vector of non-cycle arc literals. Rotating the vertices by `s` and adding `s` to colors modulo 3 preserves every periodic assumption. Reflecting by `i ↦ s−i`, reversing the arcs, and sending color `a ↦ s−a−1` modulo 3 also preserves every assumption. Indeed, the fixed input arc from `i+1` to `i` maps under reflection and reversal to the arc from `s−i` to `s−i−1`, exactly the periodic arc of color `s−i−1`. The reachability conditions survive reflection and reversal because `j = i+1` if and only if `s−i = (s−j)+1` modulo `n`. Every orbit has a lexicographically least vector and hence a representative satisfying the added clauses. An equal-prefix flag is forced while all earlier literal pairs agree, and an enforced comparison forbids a true left literal and false right literal at the first mismatch.

As a boundary check, take the three-vertex periodic cycle. The fixed true direct arc literals are `X(1,0,0)`, `X(2,1,1)` and `X(0,2,2)`. The no-rainbow clause for the ordered triple `(0,2,1)` contains exactly the negations of these literals and is false on this assignment. With 1's outgoing arc to 0 recolored 1 instead, the arcs from 2 through 1 to 0 both have color 1. This violates the forbidden successor reachability from 2 to 0. Both direct checks use the wraparound edge of the input.

No clause asserts that every true unconstrained reachability variable has an actual walk witness. Unsatisfiability is sufficient for the exclusion because a tournament induces an assignment satisfying all the clauses. A satisfiable relaxation would require an independent tournament and walk check.

## Reproduction

Run `python3 search.py 3 6 9 12 --period --seconds 60` for the four unsymmetrized periodic cases, `python3 search.py 15 --period --symmetry --seconds 60` for the symmetry-reduced case, and `python3 search.py 9 --seconds 60` for the general order-9 case. This uses CaDiCaL 3.1.1. A proof is produced by `cadical --lrat --no-binary instance.cnf instance.lrat`. The local checker is built with `clang -O2 lrat-check.c -o lrat-check` from the fixed upstream source whose observed SHA-256 is `bf07c2ac96b9035da1ebcc578cb95e956a2b795629d613154cdb307f8a8f4a95`. Run `python3 replay.py` to check the known certificates against their CNF digests. [Pinned checker source](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/lrat-check.c)

The first 20-second period-three pass excluded orders 3, 6, 9 and 12 and timed out on order 15. A separate 35-second general pass excluded orders 3 through 9 and timed out on order 10. The 55-second period-three pass with symmetry excluded orders 12 and 15 and timed out on order 18. One additional 60-second `--unsat` pass timed out on general order 10 and period-three order 18. The general conjecture and the larger cases of Problem 2.1 remain unresolved.

Lean 4.35.0 executed all six certificate checks with `lean --trust=0 -DwarningAsError=true --run CertificateCheck.lean instance.cnf instance.lrat` from this folder. It also compiled the abstract soundness theorem `replayLRAT_sound`, whose axioms are `propext`, `Classical.choice` and `Quot.sound`. The concrete checks use runtime execution. Kernel reduction through the concrete checker remained blocked, so there is no claim of a concrete kernel proof of unsatisfiability or of the graph-to-CNF transfer.

## A structural condition excluding all periodic orders

Suppose a directed Hamilton cycle uses the residue classes modulo three in strict rotation, and every arc between different residue classes uses a color determined solely by its unordered pair of classes. Suppose the three class pairs use distinct colors. Then the tournament has a rainbow directed triangle, irrespective of all within-class colors.

More precisely, the tournament orientation has a transversal directed triangle even without the coloring. Label the cycle so every `i → i+1` holds modulo `n`. If there is no transversal directed triangle, any directed two-arc path with three different residue classes can be shortcut in its forward direction. Otherwise, the reverse shortcut forms a transversal directed triangle. Show by strong induction on `d` that `i → i+d` for all `0 < d < n` not divisible by three. The case `d=1` holds by the original cycle. If `d ≡ 2` modulo three, split `d=1+(d−1)`. Both summands have residue 1. If `d ≡ 1` and `d>1`, split `d=2+(d−2)`. Both summands have residue 2. In either case each summand is positive and smaller than `d` and the vertices of the two-arc path lie in three different residue classes. Therefore its forward shortcut is forced. Taking `d=n−1` yields the reverse of the original cycle arcs, which contradicts tournament orientation.

For example, on nine vertices the induction forces `0→5` via `0→1→5` and `0→8` via `0→1→8`. The residues of those two triples are `(0,1,2)` in each case. Since the given cycle has `8→0`, the second forced arc is impossible. For a concrete nine-vertex test, orient an arc forward when the positive cyclic distance is in `{1,2,3,4}`. Direct evaluation found the triangle `(0,1,5)` with cyclic distances `(1,4,4)` and colors `(2,0,1)` when a class pair uses its missing class as its color.

This graph statement follows from the strong multipartite tournament theorem of Guo and Volkmann. Delete the within-class arcs. The remaining tripartite tournament is strong because it retains the Hamilton cycle. A directed triangle in it meets all three classes. The applicable theorem is reproduced as Theorem 2.1 on page 4 of Gutin et al., *Note on Disjoint Cycles in Multipartite Tournaments*, arXiv:2311.13369v1. The original journal citation is Guo and Volkmann, *Cycles in Multipartite Tournaments*, JCTB 62(2), 363–366, 1994. [Readable statement](https://arxiv.org/pdf/2311.13369v1#page=4) · [Original publication](https://doi.org/10.1006/jctb.1994.1075)

The direct modular proof and its coloring consequence compiled in Lean 4.35.0 with `--trust=0 -DwarningAsError=true`, and `LEAN_PATH=. leanchecker TripartiteCycle` exited successfully. Both theorems have only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The extra hypothesis on arcs between classes is not in Problem 2.1 and has not been established for all periodic minimal counterexamples.

### Regenerate and check the order-15 certificate locally

Use the original generator and environment without uploading the generated 141 MiB certificate, the checker executable, or any third-party source. From the folder containing `search.py` and `CertificateCheck.lean`, run:

```sh
python3 search.py 15 --period --symmetry --seconds 60
cadical --lrat --no-binary period-15-sym.cnf period-15-sym.lrat
shasum -a 256 period-15-sym.cnf period-15-sym.lrat
lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true --run CertificateCheck.lean period-15-sym.cnf period-15-sym.lrat
```

The two CaDiCaL runs succeeded with solver exit code 20, the usual UNSAT status. The CNF SHA-256 is `b8be12ecd7079aefbf6485aa3f7f8c14c737e0e576aaa1670b457d93992519c5`. The locally generated LRAT SHA-256 was `3621455394fac5c49b3b58a4a2304d6b5a53d685ce0fd553d88f686401111df5`. A solver version or build may produce different proof bytes. Success is Lean’s VERIFIED result for the pinned CNF.

Original explanations are offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original source code follows the repository's software license. Codex carried out the modeling, solver and checker replays, and formalization.
