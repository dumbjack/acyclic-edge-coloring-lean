# Acyclic Edge Coloring Conjecture (`maxDegree_le_three` Variant) in Lean 4

Lean 4.36.0 formalization of the `maxDegree_le_three` variant of the Acyclic Edge Coloring Conjecture (Burnstein 1979; [Alon–Sudakov–Zaks 2001](https://doi.org/10.1002/jgt.1010)): every finite simple graph $G$ with maximum degree $\Delta(G) \le 3$ admits an acyclic edge coloring with at most $\Delta(G) + 2$ colors.

## Main Result

`Solution.lean` proves the exact statement from `google-deepmind/formal-conjectures` (`FormalConjectures/Paper/AcyclicEdgeColoringConjecture.lean`):

```lean
theorem AcyclicEdgeColoringConjecture.acyclic_edge_coloring_conjecture.variants.maxDegree_le_three :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ 3 →
        AcyclicEdgeColoringConjectureFor G
```

## Proof Overview

The proof handles $\Delta(G) \in \{0, 1, 2, 3\}$ directly:
- $\Delta = 0$: $G = \bot$, colored trivially with 2 colors.
- $\Delta = 1$: $G$ is a matching (hence acyclic), colored using a single color class out of 3.
- $\Delta = 2$ (4 colors) and $\Delta = 3$ (5 colors): proved by induction on the number of edges $|E(G)|$. Removing an edge $uv$ yields $H$ with $\deg_H(u), \deg_H(v) \le \Delta - 1$. The induction step extends an acyclic coloring of $H$ to $H + uv$ via elementary local single-edge recolorings (`recolor_disjoint_edge`) analyzed by the size of the shared incident color set $C(u) \cap C(v) \in \{0, 1, 2\}$, without requiring Kempe-chain swaps.

## Verification

- Toolchain: `leanprover/lean4:v4.36.0`
- Mathlib commit: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- Axioms: `propext`, `Classical.choice`, `Quot.sound`
- Build:
  ```bash
  lake build Challenge Solution
  ```

## Author

洪浩淼 (Hong Haomiao) (GitHub: `dumbjack`)

## License

Apache-2.0

## Proof development

Hong Haomiao (洪浩淼) directed the project and maintains this repository. Gemini Neon generated and debugged the Lean proofs. Agents checked the target statements and ran the verification workflow.
