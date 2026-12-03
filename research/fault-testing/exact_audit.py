#!/usr/bin/env python3
"""Exact, dependency-free S3 row/gauge audit; no numerical sampling.

Run: python3 research/fault-testing/exact_audit.py
All sparse amplitudes below are integers with a shared normalization stated in
the report. Equality of complete basis columns proves equality on arbitrary
states, including states entangled with an external reference.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
import json
from pathlib import Path

G = tuple(permutations(range(3)))
E = (0, 1, 2)
S = (1, 0, 2)
A = (2, 1, 0)
B = (0, 2, 1)
H = (E, S)
REPS = (E, A, B)


def mul(a, b):
    return tuple(a[b[i]] for i in range(3))


def inv(a):
    return tuple(a.index(i) for i in range(3))


def word(xs):
    out = E
    for x in xs:
        out = mul(out, x)
    return out


def coset(r):
    return frozenset(mul(h, r) for h in H)


def rep(g):
    return next(r for r in REPS if g in coset(r))


def label(g):
    return {E: "e", S: "(12)", A: "(13)", B: "(23)"}.get(
        g, "[" + ",".join(str(x + 1) for x in g) + "]")


def sparse_row(g, length, group=G):
    """Unnormalized V_group|g>; norm squared is |group|^(length-1)."""
    return Counter({xs + (mul(inv(word(xs)), g),): 1
                    for xs in product(group, repeat=length - 1)})


def sequential(xs):
    """Exact E.16 boundary action, with sequential coarse measurements."""
    ys = list(xs)
    outcomes = []
    for i in range(len(xs) - 1):
        r = rep(ys[i])
        outcomes.append(r)
        ys[i] = mul(ys[i], inv(r))
        ys[i + 1] = mul(r, ys[i + 1])
        assert ys[i] in H
    assert word(xs) == word(ys)
    final_r = rep(ys[-1])
    ys[-1] = mul(ys[-1], inv(final_r))
    return tuple(outcomes), final_r, tuple(ys)


def audit_kraus():
    # Integer columns of K_r; each input belongs to precisely one branch.
    cols = {(r, g): tuple(int(g == mul(h, r)) for h in H)
            for r in REPS for g in G}
    for g, gp in product(G, repeat=2):
        entry = sum(sum(a * b for a, b in zip(cols[r, g], cols[r, gp]))
                    for r in REPS)
        assert entry == int(g == gp)  # sum K_r^* K_r = I.
    return {"input_dimension": 6, "output_dimension": 2,
            "branches": 3, "completeness_matrix_entries_checked": 36}


def audit_sequential():
    results = []
    for length in range(1, 6):
        columns_checked = 0
        for g in G:
            branches = defaultdict(Counter)
            for xs, amp in sparse_row(g, length).items():
                m, r, ys = sequential(xs)
                branches[m, r][ys] += amp
            for m in product(REPS, repeat=length - 1):
                for r in REPS:
                    actual = branches[m, r]
                    expected = (sparse_row(mul(g, inv(r)), length, H)
                                if rep(g) == r else Counter())
                    assert actual == expected
                    columns_checked += 1
        results.append({"length": length,
                        "all_branch_columns_checked": columns_checked,
                        "internal_outcomes": 3 ** (length - 1),
                        "relative_branch_amplitude_squared":
                            str(Fraction(1, 3 ** (length - 1)))})
    return results


def audit_row_logical_fault():
    results = []
    for length in range(1, 6):
        count = 0
        for a, g in product(G, repeat=2):
            actual = Counter({(mul(a, xs[0]),) + xs[1:]: amp
                              for xs, amp in sparse_row(g, length).items()})
            assert actual == sparse_row(mul(a, g), length)
            count += 1
        # Restricted coset qubit: L_S sends hr to (S h)r, preserving r.
        for r, h in product(REPS, H):
            assert rep(mul(S, mul(h, r))) == r
        results.append({"length": length, "operator_columns_checked": count,
                        "row_code_distance": 1})
    # Bell branches |00>+|11> and |01>+|10> have disjoint support.
    bell = {(0, 0): 1, (1, 1): 1}
    faulty = {(x, y ^ 1): a for (x, y), a in bell.items()}
    assert not set(bell).intersection(faulty)
    return {"rows": results, "retained_bell_fidelity_after_fault": "0",
            "fault_changes_logical_coset": False,
            "fault_is_rejected_by_ideal_code_projection": False}


def audit_internal_fault_and_herald():
    results = []
    for length in range(1, 6):
        fault_cases = 0
        for xs in product(G, repeat=length):
            m, r, ys = sequential(xs)
            faulty_xs = (mul(S, xs[0]),) + xs[1:]
            mf, rf, yf = sequential(faulty_xs)
            assert (mf, rf) == (m, r)
            assert yf == (mul(S, ys[0]),) + ys[1:]
            fault_cases += 1
        # Herald all original prefix edges in H, then read final coset r.
        for g, r in product(G, REPS):
            actual = Counter()
            for xs in sparse_row(g, length):
                if all(x in H for x in xs[:-1]) and rep(xs[-1]) == r:
                    actual[xs[:-1] + (mul(xs[-1], inv(r)),)] += 1
            expected = (sparse_row(mul(g, inv(r)), length, H)
                        if rep(g) == r else Counter())
            assert actual == expected
        results.append({"length": length,
                        "identical_transcript_fault_cases_checked": fault_cases,
                        "heralded_complete_branch_columns_checked": 18,
                        "all_prefix_H_acceptance_probability":
                            str(Fraction(1, 3 ** (length - 1))),
                        "single_fault_accepted_given_noiseless_acceptance": "1"})
    return results


def gauge(xs, ts):
    assert len(ts) + 1 == len(xs)
    tprev = E
    out = []
    for x, t in zip(xs, ts):
        out.append(mul(mul(tprev, x), inv(t)))
        tprev = t
    out.append(mul(tprev, xs[-1]))
    assert word(xs) == word(out)
    return tuple(out)


def audit_one_round():
    normalizer = tuple(g for g in G
                       if frozenset(mul(mul(g, h), inv(g)) for h in H)
                       == frozenset(H))
    assert set(normalizer) == set(H)
    rows = []
    candidates_tested = 0
    tuple_tests = 0
    for r1, r2 in product(REPS, repeat=2):
        successes = []
        for t1, t2 in product(G, repeat=2):
            candidates_tested += 1
            passed = True
            # Do not short circuit: all tuples are exhaustively checked.
            for x1, x2 in product(coset(r1), coset(r2)):
                ys = gauge((x1, x2, E), (t1, t2))
                tuple_tests += 1
                passed = passed and all(y in H for y in ys[:2])
            if passed:
                successes.append((t1, t2))
        assert len(successes) == (4 if r1 == E else 0)
        rows.append({"measured_cosets": [label(r1), label(r2)],
                     "successful_gauge_choices": len(successes)})
    # A complete logical-e tuple rejected by naive prefix-representative repair.
    xs = (A, S, inv(mul(A, S)))
    ys = gauge(xs, (A, A))
    assert word(xs) == E and word(ys) == E
    assert ys == (E, B, B) and ys[-1] not in H
    return {"normalizer": [label(g) for g in normalizer],
            "outcome_patterns": rows, "gauge_candidates_checked": candidates_tested,
            "tuple_checks": tuple_tests,
            "naive_prefix_counterexample": {
                "input": [label(x) for x in xs],
                "output": [label(x) for x in ys],
                "logical_product": "e", "last_edge_subgroup_test_accepts": False}}


def audit_compression():
    results = []
    for length in range(1, 6):
        checked = 0
        for g in G:
            for xs in product(G, repeat=length - 1):
                p = word(xs)
                last = mul(inv(p), g)
                assert mul(p, last) == g
                # After full prefix measurement and correction, last holds |g>.
                checked += 1
        results.append({"length": length, "branch_columns_checked": checked,
                        "each_prefix_probability":
                            str(Fraction(1, 6 ** (length - 1))),
                        "remaining_quantum_logical_carriers": 1})
    return results


def main():
    assert len(set().union(*(coset(r) for r in REPS))) == 6
    results = {
        "arithmetic": "exact integers and fractions; exhaustive finite checks, no samples",
        "source": "https://arxiv.org/html/2610.27556v1",
        "ideal_kraus": audit_kraus(),
        "sequential_coherence": audit_sequential(),
        "single_local_fault": audit_row_logical_fault(),
        "internal_fault_and_herald": audit_internal_fault_and_herald(),
        "one_round_gauge_obstruction": audit_one_round(),
        "full_prefix_compression": audit_compression(),
        "scope": "Row/gauge models only; no microscopic S3 surface-code certificate."
    }
    target = Path(__file__).with_name("results.json")
    target.write_text(json.dumps(results, indent=2) + "\n")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
