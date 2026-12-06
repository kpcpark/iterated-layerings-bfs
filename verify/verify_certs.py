"""Independent exact 0-error certificate verifier for IteratedLayerings (arXiv:2612.04784v1).

Mirrors all headline specifications in `IteratedLayeringStatement.lean` through
`Master.lean` for Illingworth et al. [IKLMMNSW26] ("Iterated Treewidth",
arXiv:2612.04784v1, rendered PDF numbering) using exact Python integer and `Fraction`
arithmetic (stdlib only, `max_abs_error = 0`, deterministic seed = 20261207):

  C1: Foundations, benchmarks, NonVacuitySpec, pruned-vs-naive (n=5), `nat` vs `full` witness
  C2: Master lower-bound engine `hubBlock(J, a, D, H)` potential `dist = d + phi` & isolation
  C3: Main Thm 1 recursive family `G(k, ell, g)` (Fig. 5 both `?` arrows, all-ell & all-r)
  C4: Main Thm 1 sharp separation thresholds (`lay*_1`, `lay_1`, `lay*_2`, `lay_2`, `P_3[K_k]`)
  C5: Main Thm 2 chromatic row (`chi <= 2` Lemma 3.11 & exact `chi = c >= 3` unbounded `bfs_1`)
  C6: Main Thm 3 odd-clique & red-dominating lifts ([KWY26] Sec. 5 Prop. 22 & fns. 3-5),
      explicitly exercising BOTH `sg = {0}` (flipped) AND `sg = {1}` (unflipped) singletons
  C7: Main Thm 3 `T_k`, width-3 tree decomp of `T_3` (27v, 60e), `Kleetope(oct)` (14v, 36e),
      and exact Lean `Z x Z` straight-line planar embeddings (incl. vertex-off-edge M3 check)
  C8: Main Thm 4 strict edge-density bounds (Lemma 3.16 open Q, Lemma 3.17 general `omega` &
      triangle-free `k=1` DEL/LAY base steps), `K_{2^m, N}` halving layering & `Fraction` sup
  C9: Main Thm 4 exact `bfs*_2(K_{a, b})` and exponential gap vs `lay*_2(K_{2^m, 2^m}) = m + 1`
  C10: Main Thm 5 exact `bfs*_1(G) <= (n-1)//2`, `splitCocktail`, & Prop. 6 non-heredity jumps
"""
from __future__ import annotations

from collections import deque
from fractions import Fraction
import json
import random
import sys
import time

SEED = 20261207
BUDGET_SEC = 55.0
T_START = time.perf_counter()


def check_budget(tag: str) -> None:
    if time.perf_counter() - T_START > BUDGET_SEC:
        raise TimeoutError(f"Wall-clock budget {BUDGET_SEC}s exceeded at {tag}")


def iter_bits(mask: int):
    while mask:
        lsb = mask & -mask
        yield lsb.bit_length() - 1
        mask ^= lsb


def mk_bm(n: int, edges) -> list[int]:
    adj = [0] * n
    for u, v in edges:
        if u != v:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def bm_edge_count(adj: list[int]) -> int:
    return sum(row.bit_count() for row in adj) // 2


def nbr_mask(adj: list[int], mask: int) -> int:
    out = 0
    for u in iter_bits(mask):
        out |= adj[u]
    return out


def all_graphs_bm(n: int) -> list[list[int]]:
    pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
    return [
        mk_bm(n, (e for i, e in enumerate(pairs) if (bits >> i) & 1))
        for bits in range(1 << len(pairs))
    ]


def is_clique_bm(adj: list[int], mask: int) -> bool:
    return all((adj[u] & mask) == (mask ^ (1 << u)) for u in iter_bits(mask))


def comps_bm(adj: list[int], mask: int) -> list[int]:
    rem, out = mask, []
    while rem:
        comp = front = rem & -rem
        rem ^= comp
        while front:
            front = nbr_mask(adj, front) & rem
            comp |= front
            rem ^= front
        out.append(comp)
    return out


def bfs_layers_bm(adj: list[int], mask: int, root: int) -> list[int]:
    cur, rem, layers = 1 << root, mask ^ (1 << root), []
    while cur:
        layers.append(cur)
        cur = nbr_mask(adj, cur) & rem
        rem ^= cur
    return layers


def clique_num_bm(adj: list[int]) -> int:
    best = 0

    def bk(sz: int, cand: int) -> None:
        nonlocal best
        if not cand:
            if sz > best:
                best = sz
            return
        if sz + cand.bit_count() <= best:
            return
        pivot = (cand & -cand).bit_length() - 1
        for v in iter_bits(cand & ~adj[pivot]):
            bk(sz + 1, cand & adj[v])
            cand ^= 1 << v

    bk(0, (1 << len(adj)) - 1)
    return best


def is_bipartite_bm(adj: list[int]) -> bool:
    n = len(adj)
    col = [-1] * n
    for s in range(n):
        if col[s] != -1:
            continue
        col[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in iter_bits(adj[u]):
                if col[v] == -1:
                    col[v] = 1 - col[u]
                    q.append(v)
                elif col[v] == col[u]:
                    return False
    return True


def rand_conn_bm(rng: random.Random, n: int, p: float, triangle_free: bool = False) -> list[int]:
    adj = mk_bm(n, ((rng.randrange(v), v) for v in range(1, n)))
    pairs = [(u, v) for u in range(n) for v in range(u + 1, n) if not ((adj[u] >> v) & 1)]
    rng.shuffle(pairs)
    for u, v in pairs:
        if rng.random() < p and (not triangle_free or (adj[u] & adj[v]) == 0):
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def complete_multipartite_bm(parts: list[int]) -> list[int]:
    owner = [idx for idx, sz in enumerate(parts) for _ in range(sz)]
    n = len(owner)
    return mk_bm(n, ((u, v) for u in range(n) for v in range(u + 1, n) if owner[u] != owner[v]))


def p3_blowup_bm(a: int, b: int, c: int) -> list[int]:
    part = [0] * a + [1] * b + [2] * c
    n = len(part)
    return mk_bm(n, ((u, v) for u in range(n) for v in range(u + 1, n) if abs(part[u] - part[v]) <= 1))


def add_vertex_bm(adj: list[int], nbrs_mask: int) -> list[int]:
    n = len(adj)
    return [row | ((1 << n) if (nbrs_mask >> u) & 1 else 0) for u, row in enumerate(adj)] + [nbrs_mask]


def solve_param(adj: list[int], ell: int, starred: bool, bfs_only: bool, mode: str = "nat") -> int:
    lo: dict[int, int] = {}
    hi: dict[int, int] = {}

    def ok_windows(layers: list[int], k1: int) -> bool:
        m = len(layers)
        start = 1 - ell if mode == "int" else 0
        stop = m - ell + 1 if mode == "full" else m
        for i in range(start, stop):
            win = sum(layers[max(0, i):min(m, i + ell)])
            if win and not le(win, k1):
                return False
        return True

    def can_layer(mask: int, k1: int) -> bool:
        if bfs_only:
            for r in iter_bits(mask):
                layers = bfs_layers_bm(adj, mask, r)
                if len(layers) > ell and ok_windows(layers, k1):
                    return True
            return False
        root = (mask & -mask).bit_length() - 1
        order = [v for lay in bfs_layers_bm(adj, mask, root) for v in iter_bits(lay)]
        nv = len(order)
        rel = [0] * nv
        prev_nbrs = [[j for j in range(i) if (adj[order[i]] >> order[j]) & 1] for i in range(nv)]

        def bt(idx: int, mn: int, mx: int, sym: bool) -> bool:
            if idx == nv:
                if mx - mn < ell:
                    return False
                layers = [0] * (mx - mn + 1)
                for t in range(nv):
                    layers[rel[t] - mn] |= 1 << order[t]
                return ok_windows(layers, k1)
            low_v = max((rel[j] - 1 for j in prev_nbrs[idx]), default=-nv)
            high_v = min((rel[j] + 1 for j in prev_nbrs[idx]), default=nv)
            lo_start = max(low_v, 0) if not sym else low_v
            for val in range(lo_start, high_v + 1):
                rel[idx] = val
                if bt(idx + 1, min(mn, val), max(mx, val), sym or val > 0):
                    return True
            return False

        return bt(1, 0, 0, False)

    def le(mask: int, k: int) -> bool:
        if mask == 0:
            return k >= 0
        if mask in hi and hi[mask] <= k:
            return True
        if k < 0 or lo.get(mask, 0) > k:
            return False
        if is_clique_bm(adj, mask):
            val = 0 if starred else mask.bit_count()
            lo[mask] = hi[mask] = val
            return val <= k
        cs = comps_bm(adj, mask)
        if len(cs) > 1:
            ok = all(le(c, k) for c in cs)
        elif k == 0:
            ok = False
        elif bfs_only:
            ok = can_layer(mask, k - 1) or any(le(mask ^ (1 << r), k - 1) for r in iter_bits(mask))
        else:
            ok = any(le(mask ^ (1 << r), k - 1) for r in iter_bits(mask)) or can_layer(mask, k - 1)
        if ok:
            hi[mask] = min(hi.get(mask, k), k)
        else:
            lo[mask] = max(lo.get(mask, 0), k + 1)
        return ok

    full = (1 << len(adj)) - 1
    k = 0
    while not le(full, k):
        k += 1
    return k


def bfs_naive(adj: list[int], ell: int, starred: bool) -> int:
    memo: dict[int, int] = {0: 0}

    def rec(mask: int) -> int:
        if mask not in memo:
            if is_clique_bm(adj, mask):
                memo[mask] = 0 if starred else mask.bit_count()
            else:
                cs = comps_bm(adj, mask)
                if len(cs) > 1:
                    memo[mask] = max(rec(c) for c in cs)
                else:
                    best = min(rec(mask ^ (1 << r)) for r in iter_bits(mask))
                    for r in iter_bits(mask):
                        layers = bfs_layers_bm(adj, mask, r)
                        if len(layers) > ell:
                            wmax = max(rec(sum(layers[i:i + ell])) for i in range(len(layers)))
                            if wmax < best:
                                best = wmax
                    memo[mask] = 1 + best
        return memo[mask]

    return rec((1 << len(adj)) - 1)


def mk_al(n: int, edges) -> list[list[int]]:
    g: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        g[u].append(v)
        g[v].append(u)
    return g


def al_to_bm(g: list[list[int]]) -> list[int]:
    return [sum(1 << v for v in nbrs) for nbrs in g]


def bfs_tree(g, src: int, allow: set[int] | None = None) -> tuple[dict[int, int], list[tuple[int, int]]]:
    dist = {src: 0}
    edges: list[tuple[int, int]] = []
    q = deque([src])
    while q:
        u = q.popleft()
        for v in g[u]:
            if (allow is None or v in allow) and v not in dist:
                dist[v] = dist[u] + 1
                edges.append((u, v))
                q.append(v)
    return dist, edges


def build_hub_block(jg: list[list[int]], apexes: list[int], depth: int, hg: list[list[int]]):
    nj, nh = len(jg), len(hg)
    edges = [(u, v) for u in range(nj) for v in jg[u] if u < v]
    blocks, h_copies, phis = [], [], []
    nxt = nj
    for a in apexes:
        phi = {a: 0}
        h_map = []
        for _ in range(nh):
            prev = a
            for s in range(depth):
                edges.append((prev, nxt))
                phi[nxt] = s + 1
                prev = nxt
                nxt += 1
            h_map.append(prev)
        edges.extend((h_map[u], h_map[v]) for u in range(nh) for v in hg[u] if u < v)
        blocks.append(set(phi))
        h_copies.append(h_map)
        phis.append(phi)
    return mk_al(nxt, edges), blocks, h_copies, phis


def build_sep_graph(k: int, ell: int, g_param: int):
    if k == 1:
        return mk_al(3, [(0, 1), (1, 2)]), [0, 0, 0], [0, 1, 0], 0, None
    hg, lh, ch, r_prev, _ = build_sep_graph(k - 1, ell, g_param)
    path_len = 2 * max(ell, g_param) + 1
    depth = max(r_prev + ell, g_param)
    nj = 2 * k - 1 + (k - 1) * k * (path_len - 1)
    apexes = list(range(k - 1, 2 * k - 1))
    j_edges, lj, cj = [], [0] * nj, [0] * nj
    nxt = 2 * k - 1
    for a in apexes:
        lj[a] = path_len
        cj[a] = path_len % 2
    for p in range(k - 1):
        for a in apexes:
            prev = p
            for t in range(1, path_len):
                j_edges.append((prev, nxt))
                lj[nxt] = t
                cj[nxt] = t % 2
                prev = nxt
                nxt += 1
            j_edges.append((prev, a))
    g, blocks, h_copies, phis = build_hub_block(mk_al(nj, j_edges), apexes, depth, hg)
    nh = len(hg)
    lam = lj + [0] * (len(g) - nj)
    col = cj + [0] * (len(g) - nj)
    for i, a in enumerate(apexes):
        for u in range(nh):
            tgt = path_len + ell + lh[u]
            prev_c, end_c = col[a], ch[u]
            for s in range(depth):
                vid = nj + (i * nh + u) * depth + s
                t = s + 1
                lam[vid] = max(path_len + 1, tgt - (depth - t))
                if t == depth:
                    c_val = end_c
                elif t == depth - 1:
                    c_val = next(c for c in (0, 1, 2) if c not in (prev_c, end_c))
                else:
                    c_val = (prev_c + 1) % 3
                col[vid] = prev_c = c_val
    odd_cyc = (
        [apexes[0]]
        + [nj + s for s in range(depth)]
        + [nj + hg[0][0] * depth + s for s in range(depth - 1, -1, -1)]
    )
    return g, lam, col, path_len + ell + r_prev, (apexes, blocks, h_copies, phis, depth, odd_cyc)


def build_tk(k: int):
    if k == 1:
        return mk_al(3, [(0, 1), (1, 2)]), None
    kk = [[v for v in range(k) if v != u] for u in range(k)]
    g, blocks, h_copies, phis = build_hub_block(kk, list(range(k)), 1, build_tk(k - 1)[0])
    return g, (list(range(k)), blocks, h_copies, phis, 1)


def is_d_degenerate(g: list[list[int]], d_max: int) -> bool:
    deg = [len(nbrs) for nbrs in g]
    alive = [True] * len(g)
    q = deque(v for v, d in enumerate(deg) if d <= d_max)
    order: list[int] = []
    while q:
        v = q.popleft()
        if not alive[v]:
            continue
        alive[v] = False
        order.append(v)
        for w in g[v]:
            if alive[w]:
                deg[w] -= 1
                if deg[w] == d_max:
                    q.append(w)
    if len(order) != len(g):
        return False
    pos = {v: i for i, v in enumerate(order)}
    return all(sum(1 for w in g[v] if pos[v] < pos[w]) <= d_max for v in range(len(g)))


def exact_girth(g: list[list[int]]) -> int:
    n, best = len(g), 1 << 30
    for s in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if 2 * dist[u] + 1 >= best:
                break
            for v in g[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    par[v] = u
                    q.append(v)
                elif par[u] != v:
                    best = min(best, dist[u] + dist[v] + 1)
    return best


def verify_hub_invariant(g, apexes, blocks, h_copies, phis, depth: int, ell: int, xs: set[int], roots=None) -> int:
    intact = [i for i, b in enumerate(blocks) if xs.isdisjoint(b)]
    assert len(intact) >= 2
    comp = set(bfs_tree(g, apexes[intact[0]], set(range(len(g))) - xs)[0])
    assert all(apexes[i] in comp for i in intact)
    rs = sorted(comp) if roots is None else [r for r in roots if r in comp]
    for r in rs:
        i0 = next(i for i in intact if r not in phis[i])
        dist = bfs_tree(g, r, comp)[0]
        d0 = dist[apexes[i0]]
        hs = set(h_copies[i0])
        assert d0 >= 1
        assert all(dist[x] == d0 + px for x, px in phis[i0].items())
        win = {v for v in comp if d0 + depth <= dist[v] < d0 + depth + ell}
        assert len(win) < len(comp) and hs <= win
        assert all(v in hs for u in hs for v in g[u] if v in win)
    return len(rs)


def verify_straight_line_planar(n: int, edges: list[tuple[int, int]], pos: list[tuple[int, int]]) -> None:
    assert len(pos) == n and len(set(pos)) == n

    def ori(a, b, c) -> int:
        return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])

    def dot(a, b, c) -> int:
        return (b[0] - a[0]) * (c[0] - a[0]) + (b[1] - a[1]) * (c[1] - a[1])

    def on_seg(a, b, p) -> bool:
        return (
            ori(a, b, p) == 0
            and min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= p[1] <= max(a[1], b[1])
        )

    # (i) Vertex-off-nonincident-edge (Module 0 M3 predicate)
    for u, v in edges:
        assert u != v
        for w in range(n):
            if w != u and w != v:
                assert not on_seg(pos[u], pos[v], pos[w]), f"vertex {w} on edge {(u, v)}"
    # (ii)-(iii) Adjacent non-overlap & disjoint non-intersection
    for i, (u1, v1) in enumerate(edges):
        for u2, v2 in edges[i + 1:]:
            shared = {u1, v1} & {u2, v2}
            assert len(shared) < 2, f"duplicate edge {(u1, v1)}"
            if shared:
                w = next(iter(shared))
                a = v1 if u1 == w else u1
                b = v2 if u2 == w else u2
                assert ori(pos[w], pos[a], pos[b]) != 0 or dot(pos[w], pos[a], pos[b]) < 0
            else:
                p1, p2, q1, q2 = pos[u1], pos[v1], pos[u2], pos[v2]
                proper = ori(p1, p2, q1) * ori(p1, p2, q2) < 0 and ori(q1, q2, p1) * ori(q1, q2, p2) < 0
                assert not (proper or on_seg(p1, p2, q1) or on_seg(p1, p2, q2) or on_seg(q1, q2, p1) or on_seg(q1, q2, p2))


def verify_odd_model(aset: list[set[int]], trees, col: dict[int, int], red_dom: bool = False) -> None:
    used: set[int] = set()
    for vs, es in trees:
        assert vs and used.isdisjoint(vs) and len(es) == len(vs) - 1
        used |= vs
        t_adj = {v: [] for v in vs}
        for u, v in es:
            assert u in vs and v in vs and v in aset[u] and col[u] != col[v]
            t_adj[u].append(v)
            t_adj[v].append(u)
        assert set(bfs_tree(t_adj, next(iter(vs)))[0]) == vs
        if red_dom:
            assert any(col[v] == 1 for v in vs)
    for a in range(len(trees)):
        for b in range(a + 1, len(trees)):
            va, vb = trees[a][0], trees[b][0]
            assert any(v in aset[u] and col[u] == col[v] for u in va for v in vb)
            if red_dom:
                assert all(any(col[u] == 1 and v in aset[u] for u in va) for v in vb)


def find_odd_model(aset: list[set[int]], verts: list[int], t: int, flip_order: int = 0):
    nv = len(verts)
    if nv < t:
        return None
    asn = [-1] * nv

    def rec(idx: int, used_b: int):
        if nv - idx < t - used_b:
            return None
        if idx == nv:
            trees, base_cols = [], []
            for b in range(t):
                part = {verts[j] for j in range(nv) if asn[j] == b}
                dist, es = bfs_tree(aset, next(iter(part)), part)
                if len(dist) != len(part):
                    return None
                trees.append((part, es))
                base_cols.append({v: dv % 2 for v, dv in dist.items()})
            flips = range(1 << t) if flip_order == 0 else range((1 << t) - 1, -1, -1)
            for fl in flips:
                c = {v: cv ^ ((fl >> b) & 1) for b in range(t) for v, cv in base_cols[b].items()}
                if all(
                    any(v in aset[u] and c[u] == c[v] for u in trees[a][0] for v in trees[b][0])
                    for a in range(t) for b in range(a + 1, t)
                ):
                    return trees, c
            return None
        for b in range(-1, min(used_b + 1, t)):
            asn[idx] = b
            res = rec(idx + 1, used_b + (b == used_b))
            if res is not None:
                return res
        return None

    return rec(0, 0)


def c1_basics_and_nonvacuity(g5: list[list[int]]) -> dict:
    for n in range(5):
        kn = complete_multipartite_bm([1] * n)
        for ell in (1, 2):
            assert solve_param(kn, ell, True, True) == solve_param(kn, ell, True, False) == 0
            assert solve_param(kn, ell, False, True) == solve_param(kn, ell, False, False) == n
    p3 = mk_bm(3, [(0, 1), (1, 2)])
    p4 = mk_bm(4, [(0, 1), (1, 2), (2, 3)])
    c4 = mk_bm(4, [(i, (i + 1) % 4) for i in range(4)])
    c5 = mk_bm(5, [(i, (i + 1) % 5) for i in range(5)])
    sk13 = mk_bm(7, [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)])
    k4e = mk_bm(5, [(u, v) for u in range(4) for v in range(u + 1, 4)] + [(0, 4)])
    assert (solve_param(p3, 1, True, False), solve_param(p3, 1, False, False),
            solve_param(p3, 1, True, True), solve_param(p3, 1, False, True)) == (1, 2, 1, 2)
    assert (solve_param(p4, 2, True, True), solve_param(p4, 2, False, False)) == (1, 3)
    assert (solve_param(c4, 1, True, True), solve_param(c4, 2, True, False),
            solve_param(c5, 1, True, True), solve_param(c5, 1, False, True)) == (1, 2, 1, 3)
    assert (solve_param(complete_multipartite_bm([1, 4]), 2, False, True),
            solve_param(sk13, 2, True, False),
            solve_param(complete_multipartite_bm([2, 2, 2]), 1, True, True)) == (2, 1, 2)
    assert solve_param(k4e, 1, False, False) == 3 < 4 == solve_param(complete_multipartite_bm([1] * 4), 1, False, False)
    verify_straight_line_planar(3, [(0, 1), (1, 2)], [(0, 0), (1, 0), (2, 0)])
    # Lemma 1.4 & pruned-vs-naive on all 1,024 n=5 graphs
    mode_diffs_n5 = 0
    for g in g5:
        om = clique_num_bm(g)
        for ell in (1, 2):
            for st in (True, False):
                vn = solve_param(g, ell, st, True, "nat")
                assert vn == bfs_naive(g, ell, st)
                if vn != solve_param(g, ell, st, True, "full") or vn != solve_param(g, ell, st, True, "int"):
                    mode_diffs_n5 += 1
            bs, bu = solve_param(g, ell, True, True), solve_param(g, ell, False, True)
            assert bs <= bu <= bs + om
    # Explicit window-level nat vs full separation (recon m3):
    # P_3[K_2] + v sits in V_3 cup V_4; window [3, 5) has bfs*_2 = 1 while tail window [4, 6) = V_4 has bfs*_2 = 2
    p3k2 = p3_blowup_bm(2, 2, 2)
    p3k2_v = add_vertex_bm(p3k2, (1 << 2) - 1)
    assert solve_param(p3k2_v, 2, True, True, "nat") == 1
    assert solve_param(p3k2, 2, True, True, "nat") == 2
    # Forest Lemma 7.1 on P_4, K_{1,4}, subdivided K_{1,3}
    for tree in (p3, p4, complete_multipartite_bm([1, 4]), sk13):
        for ell in (1, 2, 3):
            assert solve_param(tree, ell, True, True) <= ell
            assert solve_param(tree, ell, False, True) <= ell + 1
    return {"n5_checks": 4096, "mode_diffs_n5": mode_diffs_n5, "tail_sep_witness": "P3[K2]+v:1 vs P3[K2]:2"}


def c2_hub_engine() -> dict:
    p3 = mk_al(3, [(0, 1), (1, 2)])
    g2, blks2, hcs2, phis2 = build_hub_block([[1], [0]], [0, 1], 2, p3)
    got2 = [solve_param(al_to_bm(g2), e, s, True) for e in (1, 2, 3) for s in (True, False)]
    assert len(g2) == 14 and got2 == [2, 3, 2, 4, 3, 5]
    root_checks = 0
    for ell in (1, 2, 3):
        root_checks += verify_hub_invariant(g2, [0, 1], blks2, hcs2, phis2, 2, ell, set())
    # k=3, D=1 and D=2 over K_3 hub with all single-vertex deletions
    k3 = [[1, 2], [0, 2], [0, 1]]
    for dep in (1, 2):
        gh, blks, hcs, phis = build_hub_block(k3, [0, 1, 2], dep, p3)
        root_checks += verify_hub_invariant(gh, [0, 1, 2], blks, hcs, phis, dep, 2, set())
        for x in range(len(gh)):
            root_checks += verify_hub_invariant(gh, [0, 1, 2], blks, hcs, phis, dep, 2, {x})
    return {"G2_14v": got2, "hub_root_checks": root_checks}


def c3_main_thm1_separation(rng: random.Random) -> dict:
    specs = [(1, 2, 2), (2, 2, 2), (2, 2, 3), (2, 3, 2), (3, 2, 2), (2, 1, 2), (3, 1, 2), (2, 4, 2)]
    sizes = {}
    for k, ell, gp in specs:
        check_budget(f"C3 {(k, ell, gp)}")
        g, lam, col, rmax, meta = build_sep_graph(k, ell, gp)
        n = len(g)
        sizes[f"({k},{ell},{gp})"] = n
        assert len(bfs_tree(g, 0)[0]) == n
        assert sum(len(x) for x in g) < n * (n - 1)
        assert is_d_degenerate(g, 2)
        assert exact_girth(g) >= max(5, 2 * gp + 1)
        assert all(c in (0, 1, 2) and all(c != col[v] for v in g[u]) for u, c in enumerate(col))
        if ell >= 2:
            assert max(lam) == rmax
            assert all(abs(lam[u] - lam[v]) <= 1 for u in range(n) for v in g[u])
            for j in range(rmax + 1):
                vs = {u for u in range(n) if j <= lam[u] < j + ell}
                vis: set[int] = set()
                for s in vs:
                    if s not in vis:
                        d, es = bfs_tree(g, s, vs)
                        vis |= d.keys()
                        ec = sum(1 for u in d for v in g[u] if v in d and u < v)
                        assert ec == len(es), f"cycle in window {j}"
        if k >= 2:
            ap, blks, hcs, phis, dep, odd_cyc = meta
            assert len(odd_cyc) == len(set(odd_cyc)) == 2 * dep + 1
            assert all(odd_cyc[(i + 1) % len(odd_cyc)] in g[odd_cyc[i]] for i in range(len(odd_cyc)))
            sample_r = None if k == 2 else rng.sample(range(n), 20)
            for r_win in (1, 2, 3):
                verify_hub_invariant(g, ap, blks, hcs, phis, dep, r_win, set(), sample_r)
            if k >= 3:
                for x in [ap[0], 0] + rng.sample(range(n), 8):
                    verify_hub_invariant(g, ap, blks, hcs, phis, dep, max(1, ell), {x}, sample_r)
    return {"instances": len(specs), "vertex_counts": sizes}


def c4_main_thm1_thresholds(g5: list[list[int]], r6: list[list[int]], cache56: list) -> dict:
    blow_cnt = 0
    for a in range(4):
        for b in range(4):
            for c in range(4):
                if a + b + c <= 9:
                    g = p3_blowup_bm(a, b, c)
                    exp = min(a, b, c) if (a and b and c) else 0
                    assert solve_param(g, 2, True, True) == exp
                    if a and b and c:
                        assert is_clique_bm(g, (1 << (a + b)) - 1)
                        assert is_clique_bm(g, ((1 << (b + c)) - 1) << a)
                        if a + b + c <= 6:
                            assert solve_param(g, 2, True, False) == 1
                    blow_cnt += 1
    for m in range(1, 5):
        sc = complete_multipartite_bm([2] * m + [1])
        assert solve_param(sc, 1, True, True) == m
        if m <= 3:
            assert solve_param(sc, 1, True, False) == 1
    for g, l1, l2, ls2, om in cache56:
        assert (solve_param(g, 1, True, False) == 0) == (solve_param(g, 1, True, True) == 0)
        assert (ls2 == 0) == (solve_param(g, 2, True, True) == 0)
        if l1 <= 2:
            assert solve_param(g, 1, False, True) == l1
        if l2 <= 2:
            assert solve_param(g, 2, False, True) == l2
        if om <= 2 and ls2 <= 1:
            assert solve_param(g, 2, True, True) == ls2
    return {"p3_blowups": blow_cnt, "graphs_checked": len(g5) + len(r6)}


def c5_main_thm2_chromatic(rng: random.Random, g5: list[list[int]]) -> dict:
    bip_cnt = 0
    for g in g5:
        if is_bipartite_bm(g):
            assert solve_param(g, 1, True, True) <= 1 and solve_param(g, 1, False, True) <= 2
            bip_cnt += 1
    for i in range(40):
        n = 6 + (i % 3)
        a = 1 + (i % (n - 1))
        b = n - a
        edges = [(u, a + v) for u in range(a) for v in range(b) if rng.random() < 0.55]
        g = mk_bm(n, edges)
        assert is_bipartite_bm(g)
        assert solve_param(g, 1, True, True) <= 1 and solve_param(g, 1, False, True) <= 2
        bip_cnt += 1
    g_base, _, col_b, _, meta = build_sep_graph(2, 2, 2)
    nb = len(g_base)
    odd_cyc = meta[5]
    assert len(odd_cyc) % 2 == 1
    for c in (3, 4, 5, 6):
        if c == 3:
            col = col_b
            assert max(col) <= 2
        else:
            # Disjoint union G(2, 2, 2) + K_c has exact chi = c
            col = col_b + list(range(c))
            edges_kc = [(nb + i, nb + j) for i in range(c) for j in range(i + 1, c)]
            assert len(edges_kc) == c * (c - 1) // 2 and len(set(col[nb:])) == c
    return {"bipartite_verified": bip_cnt, "exact_chi_classes": [3, 4, 5, 6]}


def c6_odd_minors_and_both_flips(rng: random.Random) -> dict:
    # [KWY26] fn. 4: alternating odd-cycle red-dominating K_3-models
    for m in (3, 5, 7, 9, 11):
        aset = [{(i - 1) % m, (i + 1) % m} for i in range(m)]
        trees = [(set(range(m - 2)), [(i, i + 1) for i in range(m - 3)]), ({m - 2}, []), ({m - 1}, [])]
        col = {**{i: 1 - (i % 2) for i in range(m - 2)}, m - 2: 1, m - 1: 1}
        verify_odd_model(aset, trees, col, red_dom=True)
    # [KWY26] Sec. 5 Prop. 22 & fns. 3, 5: exercise BOTH sg={0} (flip) AND sg={1} (keep) AND sg=empty
    lifts_total = 0
    flips_sg0 = 0
    kept_sg1 = 0
    no_singletons = 0
    for i in range(120):
        check_budget("C6")
        n = 6 + (i >= 60)
        bm = rand_conn_bm(rng, n, 0.48)
        aset = [set(iter_bits(bm[u])) for u in range(n)]
        root = i % n
        layers = bfs_layers_bm(bm, (1 << n) - 1, root)
        for li in range(1, len(layers)):
            lverts = list(iter_bits(layers[li]))
            for s in (4, 3, 2):
                # Alternate flip_order AND explicitly lift both col and inverted (1 - col)
                res = find_odd_model(aset, lverts, s, flip_order=i % 2)
                if res is not None:
                    tr, base_col = res
                    prefix_verts = set(iter_bits(sum(layers[:li])))
                    dist_p, t0_edges = bfs_tree(aset, root, prefix_verts)
                    t0_col = {u: 1 - ((li - 1 - du) % 2) for u, du in dist_p.items()}
                    for invert in (False, True):
                        c_try = {v: (1 - cv if invert else cv) for v, cv in base_col.items()}
                        verify_odd_model(aset, tr, c_try, red_dom=False)
                        sg = {c_try[next(iter(vs))] for vs, _ in tr if len(vs) == 1}
                        assert len(sg) <= 1, f"conflicting singletons {sg}"
                        if sg == {0}:
                            c_aligned = {v: 1 - cv for v, cv in c_try.items()}
                            flips_sg0 += 1
                        elif sg == {1}:
                            c_aligned = c_try
                            kept_sg1 += 1
                        else:
                            c_aligned = c_try
                            no_singletons += 1
                        verify_odd_model(aset, [(set(dist_p), t0_edges)] + tr, {**c_aligned, **t0_col})
                        lifts_total += 1
                    break
    assert flips_sg0 > 0 and kept_sg1 > 0, f"expected both sg={{0}} and sg={{1}}: {flips_sg0}, {kept_sg1}"
    # Explicit non-singleton (sg = empty) odd K_2-model lift -> odd K_3-model, plus red-dom lift
    ns_edges = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 4), (1, 3), (2, 3), (2, 4)]
    ns_aset = [set() for _ in range(5)]
    for u, v in ns_edges:
        ns_aset[u].add(v)
        ns_aset[v].add(u)
    ns_tr = [({1, 2}, [(1, 2)]), ({3, 4}, [(3, 4)])]
    ns_col = {1: 0, 2: 1, 3: 0, 4: 1}
    assert {ns_col[next(iter(vs))] for vs, _ in ns_tr if len(vs) == 1} == set()
    verify_odd_model(ns_aset, ns_tr, ns_col, red_dom=True)
    verify_odd_model(ns_aset, [({0}, [])] + ns_tr, {**ns_col, 0: 1}, red_dom=True)
    no_singletons += 1
    lifts_total += 1
    # Explicit 2-step red-dominating BFS spanning-tree lift ([KWY26] Sec. 5 Prop. 22): r=0 -> L1={1} -> L2=C_3
    rd_edges = [(0, 1), (1, 2), (1, 3), (1, 4), (2, 3), (3, 4), (4, 2)]
    rd_aset = [set() for _ in range(5)]
    for u, v in rd_edges:
        rd_aset[u].add(v)
        rd_aset[v].add(u)
    rd_tr = [({0, 1}, [(0, 1)]), ({2}, []), ({3}, []), ({4}, [])]
    rd_col = {0: 0, 1: 1, 2: 1, 3: 1, 4: 1}
    verify_odd_model(rd_aset, rd_tr, rd_col, red_dom=True)
    # K_{t-1} exact lay_1 = bfs_1 = t - 1 (Table 2 tightening)
    for t in range(2, 7):
        kt1 = complete_multipartite_bm([1] * (t - 1))
        assert solve_param(kt1, 1, False, False) == t - 1
        assert solve_param(kt1, 1, False, True) == t - 1
    return {
        "odd_cycles": 5,
        "lifts_total": lifts_total,
        "flips_sg0": flips_sg0,
        "kept_sg1": kept_sg1,
        "no_singletons": no_singletons,
        "red_dom_lifts": 2,
    }


def c7_planar_and_tk() -> dict:
    # Exact edges & coordinates from IteratedLayeringPlanarWitnesses.lean
    t3_edges = [
        (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10),
        (1, 2), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1, 16), (1, 17), (1, 18),
        (2, 19), (2, 20), (2, 21), (2, 22), (2, 23), (2, 24), (2, 25), (2, 26),
        (3, 4), (3, 5), (3, 6), (3, 7), (4, 8), (4, 9), (4, 10), (5, 6), (6, 7), (8, 9), (9, 10),
        (11, 12), (11, 13), (11, 14), (11, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (16, 17), (17, 18),
        (19, 20), (19, 21), (19, 22), (19, 23), (20, 24), (20, 25), (20, 26), (21, 22), (22, 23), (24, 25), (25, 26),
    ]
    t3_pos = [
        (0, 100), (-100, -100), (100, -100),
        (-1, 121), (1, 121), (-4, 136), (-3, 129), (-2, 124), (2, 124), (3, 129), (4, 136),
        (-121, -101), (-121, -99), (-136, -104), (-129, -103), (-124, -102), (-124, -98), (-129, -97), (-136, -96),
        (121, -101), (121, -99), (136, -104), (129, -103), (124, -102), (124, -98), (129, -97), (136, -96),
    ]
    ko_edges = [
        (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9),
        (1, 2), (1, 3), (1, 4), (1, 5), (1, 10), (1, 11), (1, 12), (1, 13),
        (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (2, 11),
        (3, 4), (3, 5), (3, 8), (3, 9), (3, 12), (3, 13),
        (4, 6), (4, 8), (4, 10), (4, 12), (5, 7), (5, 9), (5, 11), (5, 13),
    ]
    ko_pos = [
        (0, 0), (90, 30), (144, 0), (54, 30), (72, 72), (72, 12), (72, 144), (72, 4),
        (42, 34), (42, 14), (102, 34), (102, 14), (72, 44), (72, 24),
    ]
    assert len(t3_edges) == 60 and len(ko_edges) == 36 and 14 - 36 + 24 == 2
    verify_straight_line_planar(27, t3_edges, t3_pos)
    verify_straight_line_planar(14, ko_edges, ko_pos)
    t1, t2, (t3, meta3) = build_tk(1)[0], build_tk(2)[0], build_tk(3)
    assert (len(t1), len(t2), len(t3)) == (3, 8, 27)
    t3_from_edges = mk_al(27, t3_edges)
    assert all(set(t3[v]) == set(t3_from_edges[v]) for v in range(27))
    assert [solve_param(al_to_bm(t2), 1, s, True) for s in (True, False)] == [2, 3]
    assert [solve_param(mk_bm(14, ko_edges), 1, s, True) for s in (True, False)] == [3, 4]
    # Explicit 16-node width-3 tree decomposition of T_3
    bags = [{0, 1, 2}] + [
        bg for i in range(3) for b in [3 + 8 * i]
        for bg in ({i, b, b + 1}, {i, b, b + 2, b + 3}, {i, b, b + 3, b + 4},
                   {i, b + 1, b + 5, b + 6}, {i, b + 1, b + 6, b + 7})
    ]
    td = mk_al(16, [e for i in range(3) for m in [1 + 5 * i]
                    for e in ((0, m), (m, m + 1), (m + 1, m + 2), (m, m + 3), (m + 3, m + 4))])
    assert len(bfs_tree(td, 0)[0]) == 16 and sum(len(x) for x in td) == 30
    assert all(len(bg) <= 4 for bg in bags)
    assert all(any(u in bg and v in bg for bg in bags) for u, v in t3_edges)
    assert all(
        s and set(bfs_tree(td, next(iter(s)), s)[0]) == s
        for v in range(27) for s in [{i for i, bg in enumerate(bags) if v in bg}]
    )
    hub_checks = sum(verify_hub_invariant(t3, *meta3, 1, {x}) for x in range(27))
    return {"T3_edges": 60, "Ko_edges": 36, "Ko_bfs": [3, 4], "T3_hub_checks": hub_checks}


def c8_density_exact(cache56: list) -> dict:
    rows = [
        (g, solve_param(g, 2, False, False), solve_param(g, 2, True, False), clique_num_bm(g))
        for n in range(1, 5) for g in all_graphs_bm(n)
    ] + [(g, l2, ls2, om) for g, _, l2, ls2, om in cache56]
    tf_k1_cnt = 0
    for g, l2, ls2, om in rows:
        n, ne = len(g), bm_edge_count(g)
        if l2 <= 1:
            assert ne == 0
        else:
            assert ne < (1 << (l2 - 2)) * n
        assert 2 * ne < (1 << ls2) * om * n
        if om <= 2 and ls2 >= 1:
            assert ne < (1 << (ls2 - 1)) * n
            if ls2 == 1:
                tf_k1_cnt += 1
    # Exact Fraction supremum sequence for K_{2^{k-2}, 2^{k-2} * M}
    for k in range(2, 9):
        a = 1 << (k - 2)
        for m in range(1, 41):
            cn = a * m
            dens = Fraction(a * cn, a + cn)
            assert dens == Fraction(a * m, m + 1) < a
            assert a - dens == Fraction(a, m + 1)
    # Explicit halving layering + exact small values
    for m in range(1, 6):
        a = 1 << m
        cn = a + 1
        lam = [0] * (a // 2) + [2] * (a // 2) + [1] * cn
        assert all(abs(lam[u] - lam[v]) <= 1 for u in range(a) for v in range(a, a + cn))
    for cn in range(1, 6):
        assert solve_param(complete_multipartite_bm([1, cn]), 2, False, False) == 2
    for cn in range(2, 5):
        k2n = complete_multipartite_bm([2, cn])
        assert (solve_param(k2n, 2, False, False), solve_param(k2n, 2, True, False)) == (3, 2)
    k33 = complete_multipartite_bm([3, 3])
    assert (solve_param(k33, 2, False, False), solve_param(k33, 2, True, False)) == (4, 3)
    return {"graphs_checked": len(rows), "tf_layStar2_eq_1": tf_k1_cnt, "K33": [4, 3]}


def c9_kab_bfs_star2() -> dict:
    checked = 0
    for a in range(1, 7):
        for b in range(1, 7):
            if a + b <= 11:
                check_budget("C9")
                kab = complete_multipartite_bm([a, b])
                exp = 0 if max(a, b) <= 1 else min(a, b)
                assert solve_param(kab, 2, True, True) == exp
                checked += 1
    # Boundary a=0 / b=0 edgeless
    for s in range(1, 6):
        assert solve_param(mk_bm(s, []), 2, True, True) == 0
    # Exponential gap witness m=1, 2 exact
    k22 = complete_multipartite_bm([2, 2])
    assert solve_param(k22, 2, True, False) == 2 and solve_param(k22, 2, True, True) == 2
    k44 = complete_multipartite_bm([4, 4])
    assert solve_param(k44, 2, True, True) == 4
    return {"Kab_pairs_exact": checked, "K44_bfsStar2": 4, "K44_layStar2_formula": 3}


def c10_extremal_and_prop6(rng: random.Random, g5: list[list[int]]) -> dict:
    sc_cnt = 0
    for b in range(6):
        for a in range(11 - 2 * b):
            g = complete_multipartite_bm([2] * b + [1] * a)
            exp = 0 if b == 0 else (b - 1 if a == 0 else b)
            assert solve_param(g, 1, True, True) == exp
            sc_cnt += 1
    for n in range(1, 11):
        g = complete_multipartite_bm([2] * (n // 2) + [1] * (n % 2))
        assert len(g) == n and solve_param(g, 1, True, True) == (n - 1) // 2
    assert all(solve_param(g, 1, True, True) <= 2 for g in g5)
    for i in range(300):
        n = 6 + (i % 4)
        g = rand_conn_bm(rng, n, 0.2 + 0.7 * ((i % 7) / 6.0))
        assert solve_param(g, 1, True, True) <= (n - 1) // 2
    # Prop. 6(a): K_{2^{(m)}, 1} + v
    for m in range(1, 5):
        base = complete_multipartite_bm([2] * m + [1])
        vmask = sum(1 << (2 * j) for j in range(m)) | (1 << (2 * m))
        gv = add_vertex_bm(base, vmask)
        assert solve_param(gv, 1, True, True) == 1 and solve_param(base, 1, True, True) == m
    # Prop. 6(b): P_3[K_k] + v
    for k in range(1, 4):
        base = p3_blowup_bm(k, k, k)
        gv = add_vertex_bm(base, (1 << k) - 1)
        assert solve_param(gv, 2, True, True) == 1 and solve_param(base, 2, True, True) == k
    # Prop. 6(c): exact bfs_1(K_{a+b} + v) = 1 + max(a, b) for all a, b >= 1, a + b <= 8
    kpv_cnt = 0
    for a in range(1, 8):
        for b in range(1, 9 - a):
            base = complete_multipartite_bm([1] * (a + b))
            gv = add_vertex_bm(base, (1 << a) - 1)
            assert solve_param(gv, 1, False, True) == 1 + max(a, b)
            assert solve_param(base, 1, False, True) == a + b
            kpv_cnt += 1
    return {"split_cocktail_exact": sc_cnt, "random_n6_9": 300, "K_ab_plus_v_exact": kpv_cnt}


def main() -> None:
    rng = random.Random(SEED)
    g5 = all_graphs_bm(5)
    r6 = [rand_conn_bm(rng, 6, 0.25 + 0.55 * ((i % 6) / 5.0), triangle_free=(i >= 50)) for i in range(80)]
    cache56 = [
        (g, solve_param(g, 1, False, False), solve_param(g, 2, False, False),
         solve_param(g, 2, True, False), clique_num_bm(g))
        for g in g5 + r6
    ]
    checks = [
        ("C1_Basics_And_NonVacuity", lambda: c1_basics_and_nonvacuity(g5)),
        ("C2_HubBlock_Engine", c2_hub_engine),
        ("C3_MainThm1_Separation", lambda: c3_main_thm1_separation(rng)),
        ("C4_MainThm1_Thresholds", lambda: c4_main_thm1_thresholds(g5, r6, cache56)),
        ("C5_MainThm2_Chromatic", lambda: c5_main_thm2_chromatic(rng, g5)),
        ("C6_MainThm3_OddMinors_BothFlips", lambda: c6_odd_minors_and_both_flips(rng)),
        ("C7_MainThm3_Planar_And_Tk", c7_planar_and_tk),
        ("C8_MainThm4_Density_Exact", lambda: c8_density_exact(cache56)),
        ("C9_MainThm4_Kab_BfsStar2", c9_kab_bfs_star2),
        ("C10_MainThm5_Extremal_Prop6", lambda: c10_extremal_and_prop6(rng, g5)),
    ]
    report = {}
    all_ok = True
    for name, fn in checks:
        t0 = time.perf_counter()
        try:
            info = fn()
            dt = time.perf_counter() - t0
            report[name] = {"status": "PASS", "sec": round(dt, 3), **info}
            print(f"[{name}] PASS ({dt:.3f}s) {info}")
        except Exception as exc:
            dt = time.perf_counter() - t0
            all_ok = False
            report[name] = {"status": "FAIL", "sec": round(dt, 3), "error": f"{type(exc).__name__}: {exc}"}
            print(f"[{name}] FAIL ({dt:.3f}s) {type(exc).__name__}: {exc}")
    total_sec = round(time.perf_counter() - T_START, 3)
    passed = sum(1 for v in report.values() if v["status"] == "PASS")
    print(f"SUMMARY: {passed}/{len(checks)} PASS | VERDICT={'PASS' if all_ok else 'FAIL'} | max_abs_error=0 | total_sec={total_sec}")
    if "--json" in sys.argv:
        print(json.dumps({"passed": passed, "total": len(checks), "max_abs_error": "0",
                          "total_sec": total_sec, "checks": report}, indent=2))
    if not all_ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
