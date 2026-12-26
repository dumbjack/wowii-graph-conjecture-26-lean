# Written on the Wall II — Conjecture 26 Disproof in Lean 4

Formalization of the disproof of **Written on the Wall II, Conjecture 26** (`WrittenOnTheWallII.GraphConjecture26.conjecture26`) from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture26.lean) in Lean 4 (`v4.36.0`).

## Statement

WOWII Conjecture 26 claimed that for every nontrivial finite connected simple graph $G$,

$$b(G) \ge \left\lceil 1 + \mathrm{dd}(G)^{1/4} \right\rceil,$$

where $b(G)$ is the order of a largest induced bipartite subgraph and $\mathrm{dd}(G)$ is the number of distinct vertex degrees.

The theorem `WrittenOnTheWallII.GraphConjecture26.conjecture26` proves the negation of this claim.

## Counterexample & Proof Overview

Take the $163$-vertex graph on `Fin 82 ⊕ Fin 81` formed by two cliques of sizes $82$ and $81$, with cross edges between $\mathrm{inl}(i)$ and $\mathrm{inr}(j)$ whenever $j < i$:

- **Connectivity**: Every vertex is either equal to or adjacent to $\mathrm{inl}(81)$.
- **Distinct degrees**: For each $i \in \{0, \dots, 81\}$, $\deg(\mathrm{inl}(i)) = 81 + i$, giving at least $82$ distinct vertex degrees. Since $3^4 = 81 < 82$, we have $1 + \mathrm{dd}(G)^{1/4} > 4$, so $\lceil 1 + \mathrm{dd}(G)^{1/4} \rceil \ge 5$.
- **Largest induced bipartite subgraph**: Any $2$-coloring of an induced subgraph is injective on each clique, so an induced bipartite subgraph contains at most $2$ vertices from each clique, giving $b(G) \le 4 < 5$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build` compiles `Solution` with 0 errors, 0 warnings, and 0 `sorry`
- **Axioms**: `propext`, `Classical.choice`, `Quot.sound` only
- **Statement fidelity**: `set_option pp.all true` output for `SimpleGraph.largestInducedBipartiteSubgraphSize` and `WrittenOnTheWallII.GraphConjecture26.conjecture26` matches `Challenge.lean` identically

## References

- E. DeLaViña, *Written on the Wall II: Conjectures of Graffiti.pc*, Conjecture 26: https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html
- `google-deepmind/formal-conjectures`: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture26.lean

## Contributions and license

- Project lead: 洪浩淼 (Hong Haomiao)
- License: Apache-2.0

Hong Haomiao directed the project and maintains the repository. Gemini Neon generated and debugged the Lean proofs. Codex reviewed the metadata, recompiled the Lean files and checked the target signatures and axioms. The intentional placeholders in `Challenge.lean` specify the comparison targets.
