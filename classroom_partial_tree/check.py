"""ResearchForge Math Open classroom exercise (MIT). Generated with ChatGPT.

Verify two literal witnesses; deliberately do not enumerate all completions.
"""
import json
from collections import deque
from itertools import combinations

VERTICES = tuple(range(6))
POSSIBLE_EDGES = frozenset(combinations(VERTICES, 2))
KNOWN_PRESENT = frozenset({(0, 1), (0, 4), (1, 2)})
KNOWN_ABSENT = frozenset({(0, 2), (1, 3), (1, 4), (1, 5),
                          (2, 4), (2, 5), (3, 4), (3, 5)})
YES_EDGES = ((0, 1), (0, 4), (0, 5), (1, 2), (2, 3))
NO_EDGES = ((0, 1), (0, 3), (0, 4), (0, 5), (1, 2))


def distances(neighbors, start):
    seen, waiting = {start: 0}, deque([start])
    while waiting:
        origin = waiting.popleft()
        for neighbor in neighbors[origin]:
            if neighbor not in seen:
                seen[neighbor] = seen[origin] + 1
                waiting.append(neighbor)
    return seen


def check_tree(edges):
    as_set = frozenset(edges)
    if (len(edges) != 5 or len(as_set) != 5
            or not as_set <= POSSIBLE_EDGES):
        raise ValueError("expected five distinct canonical edges on vertices 0 through 5")
    neighbors = {vertex: set() for vertex in VERTICES}
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    if len(distances(neighbors, 0)) != 6:
        raise ValueError("the graph is not connected")
    if not KNOWN_PRESENT <= as_set or KNOWN_ABSENT & as_set:
        raise ValueError("the graph contradicts the observation")
    leaves = [vertex for vertex in VERTICES if len(neighbors[vertex]) == 1]
    return [pair for pair in combinations(leaves, 2)
            if distances(neighbors, pair[0])[pair[1]] == 4]


def compare(a, b):
    first, second = check_tree(a), check_tree(b)
    if (len(first) == 2) == (len(second) == 2):
        raise ValueError("the completions must give opposite answers")
    return {"observation": "underdetermined", "distance_four_pairs": [first, second]}


def reject(expected, action):
    try:
        action()
    except ValueError as error:
        if expected not in str(error):
            raise RuntimeError(f"wrong rejection: {error}") from error
        return
    raise RuntimeError(f"expected rejection containing {expected!r}")


def main():
    outcome = compare(YES_EDGES, NO_EDGES)
    if outcome["distance_four_pairs"] != [[(3, 4), (3, 5)], []]:
        raise RuntimeError("wrong witness pairs")
    reject("opposite", lambda: compare(YES_EDGES, YES_EDGES))
    reject("observation", lambda: check_tree(((0, 1), (0, 4), (1, 2), (1, 3), (0, 5))))
    reject("observation", lambda: check_tree(((0, 1), (0, 5), (1, 2), (2, 3), (4, 5))))
    reject("distinct", lambda: check_tree(YES_EDGES[:-1] + ((0, 1),)))
    reject("connected", lambda: check_tree(((0, 1), (0, 4), (1, 2), (0, 2), (3, 5))))
    print(json.dumps(outcome | {"checks_passed": 6}, sort_keys=True))


if __name__ == "__main__":
    main()
