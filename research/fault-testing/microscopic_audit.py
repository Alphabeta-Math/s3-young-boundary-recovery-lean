#!/usr/bin/env python3
"""Independent exact 13-edge ladder audit; integers only, standard library.

This is a conditional certificate with trusted final code projection, NOT a
certificate for a noisy final syndrome-extraction circuit. See LADDER_AUDIT.md.
"""
from collections import Counter, defaultdict
from itertools import permutations, product, combinations
from pathlib import Path
import json

PERMS = tuple(permutations(range(3)))
N = {p: i for i, p in enumerate(PERMS)}
M = [[N[tuple(a[b[i]] for i in range(3))] for b in PERMS] for a in PERMS]
I = [N[tuple(p.index(i) for i in range(3))] for p in PERMS]
e, s, a, b = [N[p] for p in ((0, 1, 2), (1, 0, 2), (2, 1, 0), (0, 2, 1))]
G, H, R = tuple(range(6)), (e, s), (e, a, b)
rep = {M[h][r]: r for h in H for r in R}
vertices = tuple((x, y) for y in range(3) for x in (1, 2))
edges = tuple([((x, y), (x + 1, y)) for y in range(3) for x in range(3)]
              + [((x, y), (x, y + 1)) for y in range(2) for x in (1, 2)])
top = (6, 7, 8)
right = (2, 5, 8)


def config(h, qs):
    u = dict(zip(vertices, qs))
    u.update({(0, y): h for y in range(3)})
    u.update({(3, y): e for y in range(3)})
    return tuple(M[u[v]][I[u[w]]] for v, w in edges)


def gauge(z, v, t):
    out = list(z)
    for j, (x, y) in enumerate(edges):
        if x == v:
            out[j] = M[t][out[j]]
        if y == v:
            out[j] = M[out[j]][I[t]]
    return tuple(out)


def protocol(z):
    m1 = rep[z[6]]
    z = gauge(z, (1, 2), m1)
    m2 = rep[z[7]]
    z = gauge(z, (2, 2), m2)
    r = rep[z[8]]
    z = list(z)
    for j in right:
        z[j] = M[z[j]][I[r]]
    return (m1, m2, r), tuple(z)


def graph_checks():
    collapse = lambda v: "L" if v[0] == 0 else "R" if v[0] == 3 else v
    gedges = [(collapse(v), collapse(w)) for v, w in edges]
    supports = 0
    for k in range(3):
        for deleted in combinations(range(13), k):
            reached = {"R"}
            while True:
                more = set(reached)
                for j, (v, w) in enumerate(gedges):
                    if j not in deleted:
                        if v in reached:
                            more.add(w)
                        if w in reached:
                            more.add(v)
                if more == reached:
                    break
                reached = more
            assert len(reached) == 8
            supports += 1
    # Explicit logical h -> h*s has support the three right-boundary edges.
    return supports


def output_code_checks():
    domains = (G, G, G, G, H, H)
    outputs = {h: tuple(config(h, q) for q in product(*domains)) for h in H}
    assert all(len(set(zs)) == 5184 for zs in outputs.values())
    assert not set(outputs[e]).intersection(outputs[s])
    checked = 0
    for k in range(3):
        for support in combinations(range(13), k):
            hist = [Counter(tuple(z[j] for j in support) for z in outputs[h])
                    for h in H]
            assert hist[0] == hist[1]
            checked += 1
    return outputs, checked


def ideal_branch_checks(outputs):
    out_sets = {h: set(outputs[h]) for h in H}
    cases = 0
    branch_columns = 0
    for g in G:
        seen = defaultdict(set)
        for q in product(G, repeat=6):
            rec, out = protocol(config(g, q))
            h = M[g][I[rec[2]]]
            assert h in H and out in out_sets[h]
            assert out not in seen[rec]
            seen[rec].add(out)
            cases += 1
        assert len(seen) == 9
        for rec, zs in seen.items():
            h = M[g][I[rec[2]]]
            assert zs == out_sets[h]
            branch_columns += 1
    return cases, branch_columns


def fast_path_checks(outputs):
    out_sets = {h: set(outputs[h]) for h in H}
    tested = accepted = 0
    columns = 0
    for g in G:
        seen = defaultdict(set)
        for q in product(G, repeat=6):
            z = config(g, q)
            tested += 1
            if z[6] not in H or z[7] not in H:
                continue
            r = rep[z[8]]
            out = list(z)
            for j in right:
                out[j] = M[out[j]][I[r]]
            out = tuple(out)
            h = M[g][I[r]]
            assert h in H and out in out_sets[h]
            assert out not in seen[r]
            seen[r].add(out)
            accepted += 1
        assert len(seen) == 1
        r, zs = next(iter(seen.items()))
        assert zs == out_sets[M[g][I[r]]]
        columns += 1
    return {"input_configurations_checked": tested,
            "accepted_configurations_checked": accepted,
            "nonzero_branch_columns_checked": columns,
            "branch_amplitude": "1/3",
            "input_independent_acceptance": "1/9"}


def readout_checks():
    # Every input's top row depends only on these three variables. Thus this
    # covers the top-membership rejection for all other 6^4 gauge assignments.
    count = 0
    for g, q1, q2 in product(G, repeat=3):
        original = (M[g][I[q1]], M[q1][I[q2]], q2)
        for location in range(3):
            for offset in (1, 2):
                z = list(original)
                for i in range(2):
                    actual = rep[z[i]]
                    announced = (R[(R.index(actual) + offset) % 3]
                                 if location == i else actual)
                    z[i] = M[z[i]][I[announced]]
                    z[i + 1] = M[announced][z[i + 1]]
                actual = rep[z[2]]
                announced = (R[(R.index(actual) + offset) % 3]
                             if location == 2 else actual)
                z[2] = M[z[2]][I[announced]]
                assert any(x not in H for x in z)
                count += 1
    return count


def controller_counterexample(outputs):
    target_sets = {h: set(outputs[h]) for h in H}
    cases = 0
    for h in H:
        mapped = set()
        for z in outputs[h]:
            faulty = list(z)
            for j in right:
                faulty[j] = M[faulty[j]][s]
            mapped.add(tuple(faulty))
            cases += 1
        assert mapped == target_sets[M[h][s]]
    return cases


def main():
    graph_supports = graph_checks()
    outputs, marginal_supports = output_code_checks()
    cases, branches = ideal_branch_checks(outputs)
    results = {
        "arithmetic": "exact integer permutations and counts; no random samples",
        "physical_edges": 13,
        "output_orbit_per_logical_h": 5184,
        "connected_complement_supports_size_at_most_two": graph_supports,
        "equal_output_diagonal_marginal_supports_size_at_most_two": marginal_supports,
        "all_input_configurations_checked": cases,
        "nonzero_complete_ideal_branch_columns_checked": branches,
        "ideal_branch_amplitude": "1/3",
        "parallel_heralded_fast_path": fast_path_checks(outputs),
        "valid_trit_readout_fault_cases_checked": readout_checks(),
        "shared_controller_logical_fault_configurations_checked":
            controller_counterexample(outputs),
        "code_distance": 3,
        "fault_certificate_scope": "Arbitrary single-edge quantum fault, or valid-trit readout flip, with trusted final mixed-code projection. No noisy final-check circuit certificate.",
        "counterexample": "One shared controller fault applying R_s on all three right-boundary edges induces logical right-X and passes final projection."
    }
    Path(__file__).with_name("microscopic-results.json").write_text(
        json.dumps(results, indent=2) + "\n")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
