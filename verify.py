"""Independent verifier for the k=4 certificates; Python standard library only."""

from itertools import combinations, permutations
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent / "certificates"
PAIRS = tuple(combinations(range(4), 2))
FAMILIES = {
    4: (0, 1, 3, 7, 11, 12, 13, 15, 30, 31, 63),
    5: (0, 1, 12, 13, 30, 31, 63),
    6: (0, 12, 13, 30, 63),
    8: (0, 12, 30, 63),
    10: (0, 13, 63),
}


def label_pattern(mask):
    variants = []
    for order in permutations(range(4)):
        renumbered = [PAIRS.index(tuple(sorted((order[i], order[j])))) for i, j in PAIRS]
        variants.append(sum(((mask >> old) & 1) << new for new, old in enumerate(renumbered)))
    return min(variants)


LABEL = tuple(map(label_pattern, range(64)))
TYPES = frozenset(LABEL)


def bit(rows, i, j):
    assert i != j
    return (rows[max(i, j)] >> min(i, j)) & 1


def induced_type(rows, vertices):
    return LABEL[sum(bit(rows, vertices[i], vertices[j]) << k
                     for k, (i, j) in enumerate(PAIRS))]


def check_upper(n, family):
    levels = json.loads((ROOT / f"grow{n}.json").read_text())
    assert len(levels) == n + 1
    assert len(levels[0]) == 1 and levels[0][0][0] == []
    assert levels[-1] == []
    for order, (parents, children) in enumerate(zip(levels, levels[1:])):
        for rows, moves in parents:
            assert len(rows) == order
            known = {added: (target, perm) for added, target, perm in moves}
            for added in range(2 ** order):
                extended = rows + [added]
                if any(induced_type(extended, tri + (order,)) in family
                       for tri in combinations(range(order), 3)):
                    continue
                target, perm = known[added]
                assert 0 <= target < len(children)
                target_rows = children[target][0]
                assert len(target_rows) == order + 1
                assert sorted(perm) == list(range(order + 1))
                for i, j in combinations(range(order + 1), 2):
                    assert bit(extended, i, j) == bit(target_rows, perm[i], perm[j])
    print(f"upper S(4,{n}) <= {len(family)}: checked {[len(level) for level in levels]}")


def check_lower(n, bound):
    hosts = json.loads((ROOT / f"lower{n}.json").read_text())
    for rows, labels in hosts:
        assert len(rows) == n
        actual = {induced_type(rows, vs) for vs in combinations(range(n), 4)}
        assert actual == set(labels)
    for family in combinations(sorted(TYPES), bound - 1):
        assert any(set(family).isdisjoint(labels) for _, labels in hosts)
    print(f"lower S(4,{n}) >= {bound}: checked {len(hosts)} host graphs")


if __name__ == "__main__":
    assert len(TYPES) == 11
    for n, family in FAMILIES.items():
        check_upper(n, family)
    for n, bound in ((4, 11), (5, 7), (7, 5), (9, 4)):
        check_lower(n, bound)
