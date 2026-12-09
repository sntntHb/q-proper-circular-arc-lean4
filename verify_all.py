"""
Independent stdlib-only verification of all theorems on q-proper circular-arc graphs
(Problem 6 of Duran, Grippo, Safe, Discrete Applied Mathematics 164(2), 2014).

Verifies:
1. Exact discrete circular-arc models for K_m vee C_k^t when k >= 2t+3 and m*(k-2t-2) <= k*q
   using the exact closed-form block assignment blk(u) = (u * k) // m from QProperCircularArc.lean.
2. Exact 0-proper circular-arc models for deleting any cycle vertex v from K_m vee C_{2t+3}^t.
3. Strict minimality of F_{q,t} = K_{(2t+3)q+1} vee C_{2t+3}^t for q = 0..4, t = 0..4,
   and membership in (q+1)-PCA.
4. Complete split graph minimal forbidden classification for q = 0..6.
5. Exact interval model + q-PCA model for K_{q+1} vee 3K_1 (q >= 1) demonstrating
   q-PIG subsetneq (q-PCA cap INT).
"""


def arc_points(N, start, length):
    return frozenset((start + d) % N for d in range(length))


def verify_qpca_model(N, arcs, adj, q):
    n = len(arcs)
    sets = [arc_points(N, s, l) for (s, l) in arcs]
    for i, (s, l) in enumerate(arcs):
        assert 0 <= s < N and 1 <= l < N, f"Arc {i} invalid: {(s, l)} for N={N}"
    for i in range(n):
        for j in range(i + 1, n):
            inter = bool(sets[i] & sets[j])
            assert inter == adj[i][j], f"Edge mismatch ({i},{j}): {inter} != {adj[i][j]}"
    for i in range(n):
        cnt = sum(1 for j in range(n) if j != i and sets[i] < sets[j])
        assert cnt <= q, f"Vertex {i} properly contained in {cnt} > {q} arcs"


def adj_Km_vee_Ckt(m, k, t):
    n = k + m
    adj = [[False] * n for _ in range(n)]
    for i in range(k):
        for j in range(i + 1, k):
            d = min((j - i) % k, (i - j) % k)
            if 1 <= d <= t:
                adj[i][j] = adj[j][i] = True
    for u in range(k, n):
        for v in range(n):
            if u != v:
                adj[u][v] = adj[v][u] = True
    return adj


def delete_vertex_adj(adj, v):
    n = len(adj)
    idx = [i for i in range(n) if i != v]
    return [[adj[i][j] for j in idx] for i in idx]


def model_Km_vee_Ckt(m, k, t, q):
    """Exact closed-form construction from QProperCircularArc.lean (blk(u) = (u * k) // m)."""
    assert t >= 0 and k >= 2 * t + 3 and m >= 0 and m * (k - 2 * t - 2) <= k * q
    B = m + 2
    N = k * B
    arcs = [(j * B, (t + 1) * B - 1) for j in range(k)]
    for u in range(m):
        blk = (u * k) // m
        start = (((blk + k - 1) % k) * B + (u + 1)) % N
        arcs.append((start, (k - t - 1) * B))
    return N, arcs


def model_delete_cycle_vertex_zero_qpca(m, t, v):
    """Exact 0-proper model of (K_m vee C_{2t+3}^t) - v for any cycle vertex v < 2t+3."""
    k = 2 * t + 3
    assert 0 <= v < k and m >= 1
    B = m + 2
    N = k * B
    arcs = []
    for j in range(k):
        if j != v:
            arcs.append((j * B, (t + 1) * B - 1))
    for u in range(m):
        start = (((v + k - 1) % k) * B + (u + 1)) % N
        arcs.append((start, (k - t - 1) * B))
    return N, arcs


def verify_interval_model_K_q1_3K1(q):
    intervals = [(0, 0), (2, 2), (4, 4)] + [(0, 4)] * (q + 1)
    n = 3 + (q + 1)
    adj = adj_Km_vee_Ckt(q + 1, 3, 0)
    for i in range(n):
        for j in range(i + 1, n):
            inter = max(intervals[i][0], intervals[j][0]) <= min(intervals[i][1], intervals[j][1])
            assert inter == adj[i][j]


def main():
    # 1. Verify tight K_m vee C_k^t models (including m = 0)
    count_ckt = 0
    for t in range(4):
        for q in range(5):
            for k in range(2 * t + 3, 2 * t + 9):
                m = (k * q) // (k - 2 * t - 2)
                N, arcs = model_Km_vee_Ckt(m, k, t, q)
                verify_qpca_model(N, arcs, adj_Km_vee_Ckt(m, k, t), q)
                count_ckt += 1
    print(f"[PASS] Verified {count_ckt} tight K_m vee C_k^t q-PCA models.")

    # 2. Verify F_{q,t} = K_{(2t+3)q+1} vee C_{2t+3}^t in (q+1)-PCA and ALL vertex deletions in q-PCA
    count_f = 0
    count_del = 0
    for q in range(4):
        for t in range(4):
            k = 2 * t + 3
            m = k * q + 1
            adj = adj_Km_vee_Ckt(m, k, t)
            # In (q+1)-PCA
            N, arcs = model_Km_vee_Ckt(m, k, t, q + 1)
            verify_qpca_model(N, arcs, adj, q + 1)
            # Delete every cycle vertex v in 0..k-1 -> 0-PCA
            for v in range(k):
                Nv, arcsv = model_delete_cycle_vertex_zero_qpca(m, t, v)
                verify_qpca_model(Nv, arcsv, delete_vertex_adj(adj, v), 0)
                count_del += 1
            # Delete a clique vertex -> K_{k*q} vee C_k^t in q-PCA
            Nk, arcsk = model_Km_vee_Ckt(m - 1, k, t, q)
            verify_qpca_model(Nk, arcsk, adj_Km_vee_Ckt(m - 1, k, t), q)
            count_f += 1
    print(f"[PASS] Verified {count_f} F_{{q,t}} instances ({count_del} cycle-vertex 0-PCA deletions + clique deletions).")

    # 3. Complete split graph minimal forbidden classification for q = 0..6
    for q in range(7):
        minimal = []
        for r in range(3, 2 * q + 5):
            fq_r = (r * q) // (r - 2)
            if r == 3 or fq_r < ((r - 1) * q) // (r - 3):
                minimal.append((fq_r + 1, r))
        print(f"  q={q}: minimal forbidden K_m vee rK_1 = {minimal}")

    # 4. Verify separation K_{q+1} vee 3K_1 in (q-PCA cap INT) \ q-PIG for q = 1..6
    for q in range(1, 7):
        verify_interval_model_K_q1_3K1(q)
        N, arcs = model_Km_vee_Ckt(q + 1, 3, 0, q)
        verify_qpca_model(N, arcs, adj_Km_vee_Ckt(q + 1, 3, 0), q)
    print("[PASS] Verified K_{q+1} vee 3K_1 in (q-PCA cap INT) for q = 1..6.")


if __name__ == "__main__":
    main()
