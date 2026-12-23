#!/usr/bin/env python3
"""
Fast counterexample probe for Arxiv/2603.05100/MinimallyToughChordal:
Check whether any finite non-complete chordal graph on n <= 12 vertices
is minimally t-tough for t > 1.

Constructs chordal graphs via perfect elimination orderings (PEO):
start with K_d, repeatedly add a new vertex adjacent to a clique of size >= 3
in the current graph. (Every chordal graph with min-degree >= 3 is built this way!)

Hard wall-clock cap: 15s.
"""

import time
import random
from fractions import Fraction

DEADLINE = time.monotonic() + 15.0


def count_components(n, adj_mask, removed_mask):
    alive = ((1 << n) - 1) ^ removed_mask
    comps = 0
    while alive:
        comps += 1
        lsb = alive & -alive
        queue = lsb
        alive ^= lsb
        while queue:
            vbit = queue & -queue
            queue ^= vbit
            v = vbit.bit_length() - 1
            nxt = adj_mask[v] & alive
            if nxt:
                queue |= nxt
                alive ^= nxt
    return comps


def exact_toughness(n, adj_mask):
    """Exact toughness of a non-complete graph on n <= 13 vertices."""
    # Check if complete
    full = (1 << n) - 1
    if all((adj_mask[v] | (1 << v)) == full for v in range(n)):
        return None  # complete
    best = Fraction(n, 1)
    # Iterate over subsets S of size 1..n-2
    for S in range(1, full):
        c = count_components(n, adj_mask, S)
        if c > 1:
            s_sz = S.bit_count()
            val = Fraction(s_sz, c)
            if val < best:
                best = val
    return best


def is_minimally_tough(n, adj_mask, t):
    """Check if deleting EVERY edge lowers toughness below t."""
    for u in range(n):
        for v in range(u + 1, n):
            if (adj_mask[u] >> v) & 1:
                adj_mask[u] ^= 1 << v
                adj_mask[v] ^= 1 << u
                t_e = exact_toughness(n, adj_mask)
                adj_mask[u] ^= 1 << v
                adj_mask[v] ^= 1 << u
                if t_e is None or t_e >= t:
                    return False, (u, v, t_e)
    return True, None


def gen_chordal_graph(n, min_clique, rng):
    """Generate a random non-complete chordal graph with delta >= min_clique via PEO."""
    adj = [0] * n
    # Start with K_{min_clique + 1}
    k0 = min(min_clique + 1, n - 1)
    for i in range(k0):
        for j in range(i + 1, k0):
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    # Track all cliques of size >= min_clique (or sample a random existing vertex + subset of its clique)
    cliques = [list(range(k0))]
    for v in range(k0, n):
        base = rng.choice(cliques)
        sz = rng.randint(min_clique, len(base))
        nb = rng.sample(base, sz)
        for u in nb:
            adj[v] |= 1 << u
            adj[u] |= 1 << v
        cliques.append(nb + [v])
    return adj


def main():
    t0 = time.monotonic()
    rng = random.Random(2026)
    tested = 0
    tough_gt1 = 0
    min_tough_hits = []
    # Also track how many edges are non-critical on tough > 1 chordal graphs
    best_frac_crit = 0.0

    for n in range(6, 12):
        for trial in range(120):
            if time.monotonic() > DEADLINE:
                break
            adj = gen_chordal_graph(n, 3, rng)
            t = exact_toughness(n, adj)
            if t is None:
                continue
            tested += 1
            if t > 1:
                tough_gt1 += 1
                ok, fail = is_minimally_tough(n, adj, t)
                if ok:
                    min_tough_hits.append((n, t, adj[:]))
                    print(f"!!! COUNTEREXAMPLE FOUND: n={n}, t={t}, adj={adj}", flush=True)
                else:
                    # Count critical edges for small graphs
                    if n <= 9 and trial < 20:
                        edges = [(u, v) for u in range(n) for v in range(u + 1, n) if (adj[u] >> v) & 1]
                        crit = 0
                        for u, v in edges:
                            adj[u] ^= 1 << v
                            adj[v] ^= 1 << u
                            if exact_toughness(n, adj) < t:
                                crit += 1
                            adj[u] ^= 1 << v
                            adj[v] ^= 1 << u
                        frac = crit / len(edges)
                        if frac > best_frac_crit:
                            best_frac_crit = frac
                            print(f"  n={n}, t={t}: {crit}/{len(edges)} ({frac:.2%}) edges critical", flush=True)

    print(
        f"Done in {time.monotonic() - t0:.2f}s: tested={tested}, tough>1={tough_gt1}, "
        f"counterexamples={len(min_tough_hits)}",
        flush=True,
    )


if __name__ == "__main__":
    main()
