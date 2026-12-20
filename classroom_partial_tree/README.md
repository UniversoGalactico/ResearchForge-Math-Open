# Classroom exercise: when a partial graph cannot settle a question

Does a tree have **exactly two pairs of leaves at distance four**? Here the
tree has six labeled vertices, and some edges are known present or absent;
the remaining pairs have not been observed.

Both trees in the exercise agree on every observation. The first has
distance-four leaf pairs (3, 4) and (3, 5); the second has none. These two
witnesses settle what can be concluded from the observation: neither answer
is forced.

Run from the repository root (Python 3.11+; no install or network needed):

```sh
python -B classroom_partial_tree/check.py
```

Expect `"observation": "underdetermined"`, the two lists of pairs, and
`"checks_passed": 6`. The checker tests connectivity, known edges and
non-edges, and exact pair identity. The negative controls reject two
completions with the same answer, a known absent edge, a missing known edge,
a duplicate edge and a disconnected graph. A connected six-vertex graph
with five distinct edges is a tree.

**Scope.** Two literal witnesses, not a count of all completions, a
proof search system, or a claim about all trees. The standalone Python
check is not a Lean kernel certificate. The exercise does not use the
ResearchForge engine.

**Para el aula.** Intentá hallar primero los caminos a mano. Hay dos
árboles compatibles con los datos, uno que responde «sí» y otro «no».
Lo desconocido no debe convertirse en un «no».

Generated with ChatGPT. Distributed under this repository's MIT license.
