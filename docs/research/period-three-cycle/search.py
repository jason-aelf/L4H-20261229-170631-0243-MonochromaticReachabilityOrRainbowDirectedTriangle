"""Encode necessary conditions on a cardinality-minimal counterexample."""
import argparse
import itertools
from pathlib import Path
import subprocess
import time


def build(n, period, symmetry=False):
    vertices = range(n)
    colors = range(3)
    arcs = {}
    reach = {}
    clauses = []
    index = 0

    for i, j, a in itertools.product(vertices, vertices, colors):
        if i != j:
            index += 1
            arcs[i, j, a] = index
            index += 1
            reach[i, j, a] = index

    for i, j in itertools.combinations(vertices, 2):
        choices = [arcs[i, j, a] for a in colors] + [arcs[j, i, a] for a in colors]
        clauses.append(choices)
        clauses.extend([-x, -y] for x, y in itertools.combinations(choices, 2))

    for i, j, a in arcs:
        clauses.append([-arcs[i, j, a], reach[i, j, a]])

    for i, j, k in itertools.permutations(vertices, 3):
        for a in colors:
            clauses.append([-reach[i, j, a], -reach[j, k, a], reach[i, k, a]])
        if i == min(i, j, k):
            for a, b, c in itertools.permutations(colors):
                clauses.append([-arcs[i, j, a], -arcs[j, k, b], -arcs[k, i, c]])

    for i in vertices:
        for j in vertices:
            if j == (i + 1) % n:
                clauses.extend([-reach[i, j, a]] for a in colors)
            elif j != i:
                clauses.append([reach[i, j, a] for a in colors])

    # Any minimum counterexample meets all 3 colors at every vertex (Theorem 3.1).
    # Neither direction may have only one incident color (Proposition 2.4).
    for i, a in itertools.product(vertices, colors):
        clauses.append([arcs[i, j, a] for j in vertices if j != i]
                       + [arcs[j, i, a] for j in vertices if j != i])
        for incoming in (False, True):
            clauses.append([arcs[j, i, b] if incoming else arcs[i, j, b]
                            for j in vertices if j != i for b in colors if b != a])

    if period:
        # Indexing reverses the paper's forward Hamilton cycle.
        for i in vertices:
            clauses.append([arcs[(i + 1) % n, i, i % 3]])
    else:
        # A monochromatic Hamilton cycle contradicts the forbidden paths.
        # Rotate to a color turn, then use a color permutation to name it 0, 1.
        clauses.extend([[arcs[1, 0, 0]], [arcs[2, 1, 1]]])
    if symmetry:
        # Keep an orbit representative under rotations, and reflections
        # combined with arc reversal, with the color renamings preserving
        # the fixed period-three cycle. Ignore the already fixed cycle bits.
        keys = [key for key in arcs
                if (key[0] - key[1]) % n not in (1, n - 1)]
        for reverse, shift in itertools.product((False, True), vertices):
            if not reverse and shift == 0:
                continue
            prefix = []
            for i, j, a in keys:
                if reverse:
                    transformed = ((shift - j) % n, (shift - i) % n, (shift - a - 1) % 3)
                else:
                    transformed = ((i + shift) % n, (j + shift) % n, (a + shift) % 3)
                left, right = arcs[i, j, a], arcs[transformed]
                if left == right:
                    continue
                clauses.append(prefix + [-left, right])
                index += 1
                clauses.append(prefix + [left, right, index])
                clauses.append(prefix + [-left, -right, index])
                prefix = [-index]
    return index, clauses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orders", type=int, nargs="+")
    parser.add_argument("--period", action="store_true")
    parser.add_argument("--symmetry", action="store_true")
    parser.add_argument("--seconds", type=int, default=45)
    args = parser.parse_args()
    if any(n < 3 or (args.period and n % 3 != 0) for n in args.orders):
        parser.error("orders must be at least 3 and divisible by 3 for --period")
    if args.symmetry and not args.period:
        parser.error("--symmetry requires --period")
    start = time.monotonic()
    try:
        for n in args.orders:
            remaining = args.seconds - (time.monotonic() - start)
            if remaining < 1:
                print("STOP overall clock expired", flush=True)
                break
            count, clauses = build(n, args.period, args.symmetry)
            path = Path(__file__).parent / f"{'period' if args.period else 'general'}-{n}{'-sym' if args.symmetry else ''}.cnf"
            with path.open("w") as output:
                print(f"p cnf {count} {len(clauses)}", file=output)
                for clause in clauses:
                    print(*clause, 0, file=output)
            print(f"START n={n} variables={count} clauses={len(clauses)}", flush=True)
            log_path = path.with_suffix(".log")
            with log_path.open("w") as log:
                try:
                    remaining = max(0, args.seconds - (time.monotonic() - start))
                    result = subprocess.run(["cadical", str(path)], stdout=log, timeout=remaining)
                except subprocess.TimeoutExpired:
                    print(f"STOP n={n} overall clock expired", flush=True)
                    break
            verdict = {10: "SAT relaxation only", 20: "UNSAT", 0: "unknown"}
            print(f"STOP n={n} {verdict.get(result.returncode, result.returncode)}", flush=True)
    finally:
        print(f"ELAPSED {time.monotonic() - start:.3f}s", flush=True)


if __name__ == "__main__":
    main()
