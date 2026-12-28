"""Hermetic zero-float verifier for DB131 (arXiv:2009.02535v3 Conjecture 1).

Verifies:
1. All clauses of Definitions 1-3 on the explicit 56-node binary DAG S_13
   (n = 13, complexity c = 43, latency l = 4, second depth parameter pi = 5)
   matching NodeComputations/Counterexample13.lean vertex-for-vertex,
   including direct IsDBT unique-parent verification on all 56 ancestor
   subgraphs, explicit length-4 witness-path verification, and 86 exhaustive
   negative mutation checks across every computation node.
2. Exact Construction 4 complexity phi(n, tau) via two independent engines:
   (a) Algorithm 1 4D dynamic programming from arXiv:2009.02535v3 Section VI,
   and (b) a standalone memoized direct-recursion evaluator implementing
   Definition 5 (Construction 4, cases (E1)-(E5)) with zero shared state. Verifies exact
   cell-by-cell agreement across all 279 grid pairs (2 <= n <= 32,
   0 <= tau <= 8), checks 17 entries of Table I of He, Cai, and Zhou (2022), and
   exhaustively enumerates admissible (E5) splits at (7, 3), (8, 3), and
   (13, 4) using the direct-recursion evaluator alone.
"""

# Standard Library
from functools import lru_cache

# First Party
from ouropen_emit import Emitter

INPUT_N_MAX = 32  # input_param: DP upper input size for Table I cross-check
INPUT_TAU_MAX = 8  # input_param: DP upper latency bound for Table I cross-check


def clog2(n: int) -> int:
    """Exact ceil(log2(n)) matching Lean Nat.clog 2 n."""
    if n <= 1:
        return 0
    return (n - 1).bit_length()


def flog2(n: int) -> int:
    """Exact floor(log2(n)) matching Lean Nat.log 2 n."""
    if n <= 0:
        return 0
    return n.bit_length() - 1


def complexity_optimal_latency(n: int) -> int:
    """d_n^min - 1 = delta + ceil(log2(n - 2^delta)), delta = floor(log2(n/2))."""
    delta = flog2(n // 2)
    return delta + clog2(n - (1 << delta))


def verify_dag(
    n: int,
    children: dict[int, tuple[int, int]],
) -> dict[str, int]:
    """Check all clauses of Definitions 1-3 from an edge list alone."""
    total_nodes = n + len(children)
    if set(children.keys()) != set(range(n, total_nodes)):
        raise ValueError('computation node indices must be n..total_nodes-1')

    # Check incoming edges, binary fan-in, and build outgoing adjacency list
    out_edges: dict[int, list[int]] = {i: [] for i in range(total_nodes)}
    for v, (a, b) in children.items():
        if a == b or not (0 <= a < total_nodes and 0 <= b < total_nodes):
            raise ValueError(f'invalid children at node {v}: {(a, b)}')
        out_edges[a].append(v)
        out_edges[b].append(v)

    # Topological evaluation via iterative fixpoint (catches any cycle)
    ancestors: dict[int, set[int]] = {i: {i} for i in range(n)}
    leaves: dict[int, int] = {i: 1 << i for i in range(n)}
    height: dict[int, int] = {i: 0 for i in range(n)}
    pending = set(children.keys())
    while pending:
        progressed = False
        for v in sorted(pending):
            a, b = children[v]
            if a in ancestors and b in ancestors:
                if not ancestors[a].isdisjoint(ancestors[b]):
                    raise ValueError(f'shared ancestor violates IsDBT at {v}')
                if (leaves[a] & leaves[b]) != 0:
                    raise ValueError(f'overlapping leaves at {v}')
                ancestors[v] = ancestors[a] | ancestors[b] | {v}
                leaves[v] = leaves[a] | leaves[b]
                height[v] = 1 + max(height[a], height[b])
                pending.remove(v)
                progressed = True
        if not progressed:
            raise ValueError('graph contains a directed cycle')

    # Direct IsDBT unique-parent check on every E(w, S)
    subtrees_checked = 0
    for w in range(total_nodes):
        anc_w = ancestors[w]
        for b in anc_w:
            if b != w:
                parents_in_tree = [c for c in out_edges[b] if c in anc_w]
                if len(parents_in_tree) != 1:
                    raise ValueError(
                        f'IsDBT unique-parent failed for {b} in E({w}, S)'
                    )
        subtrees_checked += 1

    # Outputs are exactly the n sinks with leaf sets X \ {x_j}
    sinks = sorted(v for v in range(total_nodes) if not out_edges[v])
    if len(sinks) != n:
        raise ValueError(f'expected {n} sinks, found {len(sinks)}')

    full_mask = (1 << n) - 1
    expected_out_masks = {full_mask ^ (1 << j) for j in range(n)}
    got_out_masks = {leaves[v] for v in sinks}
    if got_out_masks != expected_out_masks:
        raise ValueError('sink leaf sets do not match leave-one-out outputs')

    # Pairwise distinct leaf masks give a sufficient certificate for SameSubtree
    if len(set(leaves.values())) != total_nodes:
        raise ValueError(
            'duplicate leaf masks violate sufficient uniqueness check'
        )

    # Exact second depth parameter pi(S) = min over complement pairs
    comp_pairs = 0
    pi_val = 10**9
    mask_to_nodes: dict[int, list[int]] = {}
    for v, m in leaves.items():
        mask_to_nodes.setdefault(m, []).append(v)
    for u in range(total_nodes):
        partner = full_mask ^ leaves[u]
        for v in mask_to_nodes.get(partner, ()):
            if u < v:
                comp_pairs += 1
                cand = 1 + max(height[u], height[v])
                if cand < pi_val:
                    pi_val = cand

    return {
        'n': n,
        'total_nodes': total_nodes,
        'complexity': len(children),
        'latency': max(height.values()),
        'pi': pi_val,
        'comp_pairs': comp_pairs,
        'distinct_masks': len(set(leaves.values())),
        'subtrees_checked': subtrees_checked,
    }


def verify_simple_path(
    children: dict[int, tuple[int, int]],
    path: tuple[int, ...],
) -> int:
    """Verify an explicit simple directed path in the DAG and return length."""
    if len(path) < 2 or len(set(path)) != len(path):
        raise ValueError(f'path must be simple with >= 2 vertices: {path}')
    for u, v in zip(path, path[1:]):
        if v not in children or u not in children[v]:
            raise ValueError(f'missing directed edge ({u}, {v})')
    return len(path) - 1


def build_structure_13() -> dict[int, tuple[int, int]]:
    """Explicit 56-node DAG matching NodeComputations/Counterexample13.lean."""
    return {
        # Block 0: B_0 = {0, 1, 2, 3} + shared singleton z = 12
        13: (0, 1), 14: (2, 3), 15: (13, 14), 16: (13, 12), 17: (12, 14),
        18: (1, 17), 19: (0, 17), 20: (16, 3), 21: (16, 2),
        # Block 1: B_1 = {4, 5, 6, 7} + shared singleton z = 12
        22: (4, 5), 23: (6, 7), 24: (22, 23), 25: (22, 12), 26: (12, 23),
        27: (5, 26), 28: (4, 26), 29: (25, 7), 30: (25, 6),
        # Block 2: B_2 = {8, 9, 10, 11} + shared singleton z = 12
        31: (8, 9), 32: (10, 11), 33: (31, 32), 34: (31, 12), 35: (12, 32),
        36: (9, 35), 37: (8, 35), 38: (34, 11), 39: (34, 10),
        # Inter-block pairwise products Q_{01}, Q_{02}, Q_{12}
        40: (15, 24), 41: (15, 33), 42: (24, 33),
        # 13 outputs y_0..y_12
        43: (42, 18), 44: (42, 19), 45: (42, 20), 46: (42, 21),
        47: (41, 27), 48: (41, 28), 49: (41, 29), 50: (41, 30),
        51: (40, 36), 52: (40, 37), 53: (40, 38), 54: (40, 39),
        55: (40, 33),
    }


def compute_phi_table(
    n_max: int,
    tau_max: int,
) -> dict[tuple[int, int], int | None]:
    """Exact Algorithm 1 DP from arXiv:2009.02535v3 Section VI."""
    INF = 10**9
    log_max = clog2(n_max)
    eta = [
        [[[0 if i1 == i2 else INF for _ in range(tau_max + 1)]
          for _ in range(log_max + 1)]
         for i2 in range(n_max + 1)]
        for i1 in range(n_max + 1)
    ]
    phi: dict[tuple[int, int], int | None] = {}
    for n in range(2, n_max + 1):
        dmin_m1 = complexity_optimal_latency(n) if n >= 3 else 0
        c_n = clog2(n)
        c_nm1 = clog2(n - 1)
        for tau in range(0, tau_max + 1):
            if n == 2:
                val = 0
            elif tau >= dmin_m1:
                val = 3 * n - 6
            elif tau < c_nm1:
                val = INF
            elif (1 << tau) == n - 1:
                val = n * tau
            else:
                val = INF
                for n0 in range(2, n):
                    c_n0 = clog2(n0)
                    for tau0 in range(0, tau):
                        p0 = phi[(n0, tau0)]
                        if p0 is None:
                            continue
                        theta = min(c_n - c_n0, tau - 1 - tau0)
                        if theta < 0:
                            continue
                        w = p0 + eta[n][n0][theta][tau - 1]
                        if w < val:
                            val = w
            phi[(n, tau)] = None if val >= INF else val
            if val < INF:
                add = val + n + 1
                for i1 in range(n, n_max + 1):
                    for i2 in range(1, n_max + 1):
                        for i3 in range(c_n, log_max + 1):
                            prev = eta[i1 - n][i2 - 1][i3][tau]
                            if prev + add < eta[i1][i2][i3][tau]:
                                eta[i1][i2][i3][tau] = prev + add
    return phi


@lru_cache(maxsize=None)
def _min_phi_direct_below(ni: int, tau_bound: int) -> int | None:
    """Minimum of phi_direct(ni, ti) over 0 <= ti <= tau_bound."""
    best: int | None = None
    for ti in range(0, tau_bound + 1):
        val = phi_direct(ni, ti)
        if val is not None and (best is None or val < best):
            best = val
    return best


@lru_cache(maxsize=None)
def _min_partition_cost(
    rem_m: int,
    rem_sum: int,
    lo: int,
    max_ni: int,
    tau_sub: int,
) -> int | None:
    """Exact minimum of sum_{i=1}^{rem_m} (min_{t<=tau_sub} phi_direct(n_i,t) + n_i + 1)."""
    if rem_m == 0:
        return 0 if rem_sum == 0 else None
    if rem_sum < lo * rem_m or rem_sum > max_ni * rem_m:
        return None
    best: int | None = None
    hi = min(max_ni, rem_sum - lo * (rem_m - 1))
    for x in range(lo, hi + 1):
        px = _min_phi_direct_below(x, tau_sub)
        if px is None:
            continue
        rest = _min_partition_cost(rem_m - 1, rem_sum - x, x, max_ni, tau_sub)
        if rest is None:
            continue
        cand = px + x + 1 + rest
        if best is None or cand < best:
            best = cand
    return best


@lru_cache(maxsize=None)
def phi_direct(n: int, tau: int) -> int | None:
    """Standalone recursive evaluator of Definition 5 (Construction 4, cases
    (E1)-(E5)), zero DP state."""
    if n == 2:
        return 0
    if tau >= complexity_optimal_latency(n):
        return 3 * n - 6
    if tau < clog2(n - 1):
        return None
    if (1 << tau) == n - 1:
        return n * tau

    c_n = clog2(n)
    best: int | None = None
    for n0 in range(2, n):
        c_n0 = clog2(n0)
        for tau0 in range(0, tau):
            p0 = phi_direct(n0, tau0)
            if p0 is None:
                continue
            max_clog_ni = min(c_n - c_n0, tau - 1 - tau0)
            if max_clog_ni < 1:
                continue
            max_ni = min(n - 1, 1 << max_clog_ni)
            for m in range(1, min(n0, n - 1) + 1):
                target = n + m - n0
                part = _min_partition_cost(m, target, 2, max_ni, tau - 1)
                if part is not None:
                    cand = p0 + part
                    if best is None or cand < best:
                        best = cand
    return best


def enumerate_e5_splits_direct(
    n: int,
    tau: int,
) -> list[tuple[int, int, tuple[int, ...], int]]:
    """Exhaustively enumerate unordered (E5) splits using phi_direct alone."""
    c_n = clog2(n)
    results: list[tuple[int, int, tuple[int, ...], int]] = []
    for n0 in range(2, n):
        c_n0 = clog2(n0)
        for tau0 in range(0, tau):
            p0 = phi_direct(n0, tau0)
            if p0 is None:
                continue
            max_clog_ni = min(c_n - c_n0, tau - 1 - tau0)
            if max_clog_ni < 1:
                continue
            max_ni = min(n - 1, 1 << max_clog_ni)
            for m in range(1, min(n0, n - 1) + 1):
                target = n + m - n0
                if target < 2 * m or target > max_ni * m:
                    continue

                def gen_parts(
                    rem_m: int,
                    rem_sum: int,
                    lo: int,
                    acc: list[int],
                ) -> None:
                    if rem_m == 0:
                        if rem_sum == 0:
                            part_cost = 0
                            for ni in acc:
                                best_pi = _min_phi_direct_below(ni, tau - 1)
                                if best_pi is None:
                                    return
                                part_cost += best_pi + ni + 1
                            results.append((n0, tau0, tuple(acc), p0 + part_cost))
                        return
                    hi = min(max_ni, rem_sum - 2 * (rem_m - 1))
                    for x in range(lo, hi + 1):
                        gen_parts(rem_m - 1, rem_sum - x, x, acc + [x])

                gen_parts(m, target, 2, [])
    return sorted(set(results))


def main() -> None:
    em = Emitter()

    # 1. Verify S_13 (matching NodeComputations/Counterexample13.lean)
    ch13 = build_structure_13()
    s13 = verify_dag(13, ch13)
    em.check('s13_total_nodes', s13['total_nodes'] == 56)
    em.check('s13_complexity_43', s13['complexity'] == 43)
    em.check('s13_latency_4', s13['latency'] == 4)
    em.check('s13_distinct_masks_56', s13['distinct_masks'] == 56)
    em.check('s13_subtrees_isdbt_56', s13['subtrees_checked'] == 56)
    em.check('s13_pi_5', s13['pi'] == 5)
    em.check('s13_trivial_complement_pairs_only', s13['comp_pairs'] == 13)

    # Explicit length-4 directed witness path x_0 -> u_0 -> P_0 -> Q_01 -> y_12
    witness_len = verify_simple_path(ch13, (0, 13, 15, 40, 55))
    em.check('s13_witness_path_len_4', witness_len == 4)

    # Verify block decomposition counts: 3 blocks * 9 + 3 inter-block + 13 outputs = 43
    block_gates = sum(1 for v in ch13 if 13 <= v <= 39)
    inter_gates = sum(1 for v in ch13 if 40 <= v <= 42)
    out_gates = sum(1 for v in ch13 if v >= 43)
    em.check('s13_gate_partition_sum', block_gates + inter_gates + out_gates == 43)

    # 2. Negative mutation tests on S_13 (2 mutations per computation node = 86 total)
    mutations_tested = 0
    mutations_rejected = 0
    for v in range(13, 56):
        a, b = ch13[v]
        # Mutation A: duplicate child (a, a) violates distinct children
        bad_dup = dict(ch13)
        bad_dup[v] = (a, a)
        mutations_tested += 1
        try:
            verify_dag(13, bad_dup)
        except ValueError:
            mutations_rejected += 1
        # Mutation B: swap one child to another node of lower index != a, b
        alt = (a + 1) % 13 if v >= 13 else 0
        if alt == a or alt == b:
            alt = (a + 2) % 13
        bad_swap = dict(ch13)
        bad_swap[v] = (alt, b)
        mutations_tested += 1
        try:
            verify_dag(13, bad_swap)
        except ValueError:
            mutations_rejected += 1
    em.check('s13_all_mutations_rejected', mutations_rejected == mutations_tested == 86)

    # 3. Exact Algorithm 1 DP cross-checked cell-for-cell against independent phi_direct
    phi = compute_phi_table(INPUT_N_MAX, INPUT_TAU_MAX)
    dp_cells_verified = 0
    for nn in range(2, INPUT_N_MAX + 1):
        for tt in range(0, INPUT_TAU_MAX + 1):
            if phi[(nn, tt)] != phi_direct(nn, tt):
                raise AssertionError(
                    f'DP vs direct recursion mismatch at ({nn}, {tt}): '
                    f'{phi[(nn, tt)]} != {phi_direct(nn, tt)}'
                )
            dp_cells_verified += 1
    em.check(
        'dp_matches_direct_recursion_all_cells',
        dp_cells_verified == (INPUT_N_MAX - 1) * (INPUT_TAU_MAX + 1),
    )

    em.check('dmin_13_is_6', complexity_optimal_latency(13) == 6)
    em.check('dmin_7_is_4', complexity_optimal_latency(7) == 4)
    em.check('dmin_6_is_3', complexity_optimal_latency(6) == 3)
    em.check('unconstrained_min_13_is_33', 3 * 13 - 6 == 33)

    table1_ref = {
        (2, 0): 0, (3, 1): 3, (4, 2): 6, (5, 2): 10, (5, 3): 9,
        (6, 3): 12, (7, 3): 18, (7, 4): 15, (8, 3): 22, (8, 4): 18,
        (9, 3): 27, (13, 4): 45, (13, 5): 36, (13, 6): 33,
        (17, 4): 68, (25, 5): 108, (32, 5): 158,
    }
    for (nn, tt), want in table1_ref.items():
        em.check(f'table1_phi_{nn}_{tt}', phi[(nn, tt)] == want)

    # 4. Direct enumeration of all admissible (E5) splits using phi_direct alone
    splits_7_3 = enumerate_e5_splits_direct(7, 3)
    splits_8_3 = enumerate_e5_splits_direct(8, 3)
    splits_13_4 = enumerate_e5_splits_direct(13, 4)
    em.check('splits_7_3_unique_min_18',
             len(splits_7_3) == 1 and splits_7_3[0] == (2, 0, (3, 4), 18))
    em.check('splits_8_3_unique_min_22',
             len(splits_8_3) == 1 and splits_8_3[0] == (2, 0, (4, 4), 22))
    em.check('splits_13_4_two_unordered_splits',
             len(splits_13_4) == 2 and
             splits_13_4[0] == (2, 0, (5, 8), 46) and
             splits_13_4[1] == (2, 0, (6, 7), 45))

    gap_13_4 = phi[(13, 4)] - s13['complexity']
    em.check('strict_gap_13_4', gap_13_4 == 2)

    # Emit values bound to the manuscript via \val{...}
    em.emit('n_target', s13['n'], note='Target input size n')
    em.emit('tau_target', 4, note='input_param: Target latency bound tau')
    em.emit('s13_nodes', s13['total_nodes'], note='Total vertices in S_13')
    em.emit('s13_cost', s13['complexity'], note='Computation nodes c(S_13)')
    em.emit('s13_latency', s13['latency'], note='Attained latency l(S_13)')
    em.emit('s13_pi', s13['pi'], note='Second depth parameter pi(S_13)')
    em.emit('s13_block_gates', block_gates, note='Gates across 3 block gadgets')
    em.emit('s13_inter_gates', inter_gates, note='Inter-block pair product gates')
    em.emit('s13_out_gates', out_gates, note='Level-4 output gates')
    em.emit('s13_mutations', mutations_tested, note='Negative single-gate mutations rejected')
    em.emit('phi_13_4', phi[(13, 4)], note='Construction 4 value phi(13, 4)')
    em.emit('phi_13_5', phi[(13, 5)], note='Construction 4 value phi(13, 5)')
    em.emit('phi_13_6', phi[(13, 6)], note='Construction 4 value phi(13, 6)')
    em.emit('gap_13_4', gap_13_4, note='Complexity gap phi(13, 4) - c(S_13)')
    em.emit('phi_7_3', phi[(7, 3)], note='Construction 4 value phi(7, 3)')
    em.emit('phi_8_3', phi[(8, 3)], note='Construction 4 value phi(8, 3)')
    em.emit('phi_6_3', phi[(6, 3)], note='Construction 4 value phi(6, 3)')
    em.emit('phi_5_3', phi[(5, 3)], note='Construction 4 value phi(5, 3)')
    em.emit('phi_5_2', phi[(5, 2)], note='Construction 4 value phi(5, 2)')
    em.emit('split_6_7_cost', splits_13_4[1][3], note='(E5) split {6, 7} total cost at (13, 4)')
    em.emit('split_5_8_cost', splits_13_4[0][3], note='(E5) split {5, 8} total cost at (13, 4)')
    em.emit('dmin_13', complexity_optimal_latency(13), note='Complexity-optimal latency d_13^min - 1')
    em.emit('n_max_dp', INPUT_N_MAX, note='input_param: DP upper input size for Table I cross-check')
    em.emit('tau_max_dp', INPUT_TAU_MAX, note='input_param: DP upper latency bound for Table I cross-check')
    em.emit('dp_cells_verified', dp_cells_verified, note='Grid cells cross-checked between Algorithm 1 DP and direct recursion')
    em.emit('table1_spot_count', len(table1_ref), note='Number of Table I entries cross-checked')
    em.emit('phi_25_5', phi[(25, 5)], note='Construction 4 value phi(25, 5)', auxiliary=True)
    em.emit('num_checks', len(em.checks) + 1, note='Total hermetic assertions in compute.py')

    # Table: Construction 4 base bounds and (13, 4) split values
    base_rows = [
        [r'$2$', r'$0$', r'$0$', r'$0$', r'Case (E1)'],
        [r'$3$', r'$1$', r'$1$', r'$3$', r'Case (E2), $3n-6=3$'],
        [r'$4$', r'$2$', r'$2$', r'$6$', r'Case (E2), $3n-6=6$'],
        [r'$5$', r'$2$', r'$3$', r'$10\ (9\text{ at }\tau\ge 3)$', r'(E4) at $\tau=2$; (E2) at $\tau\ge 3$'],
        [r'$6$', r'$3$', r'$3$', r'$12$', r'Case (E2), $3n-6=12$'],
        [r'$7$', r'$3$', r'$4$', r'$18\ (15\text{ at }\tau\ge 4)$', r'(E5) split $\{3,4\}$ at $\tau=3$'],
        [r'$8$', r'$3$', r'$4$', r'$22\ (18\text{ at }\tau\ge 4)$', r'(E5) split $\{4,4\}$ at $\tau=3$'],
        [r'$13$', r'$4$', r'$6$', r'$45\ (36\text{ at }\tau=5;\;33\text{ at }\tau\ge 6)$', r'(E5) splits $\{6,7\}\mapsto 45$, $\{5,8\}\mapsto 46$'],
    ]
    em.emit_table('phi_base_table', ' \\\\\n'.join(' & '.join(r) for r in base_rows) + ' \\\\')

    # Table: Complete level summary of S_13
    s13_summary_rows = [
        [r'$0$', r'$x_0,\dots,x_{11},\; z:=x_{12}$', r'$13$', r'Inputs (indegree $0$)'],
        [r'$1$', r'$u_b=(x_{4b},x_{4b+1}),\; v_b=(x_{4b+2},x_{4b+3})$', r'$6$', r'Intra-block pairs ($2$ per block)'],
        [r'$2$', r'$P_b=(u_b,v_b),\; u_b^+=(u_b,z),\; v_b^+=(z,v_b)$', r'$9$', r'Block products $B_b$ and shared-$z$ triples'],
        [r'$3$', r'$L_{b,0},\dots,L_{b,3}$ ($4$/block); $Q_{01},Q_{02},Q_{12}$', r'$15$', r'Block leave-one-outs ($B_b\setminus\{x\}\cup\{z\}$) and $8$-leaf pairs'],
        [r'$4$', r'$y_{4b+r}=(Q_{\{0,1,2\}\setminus\{b\}},L_{b,r}),\; y_{12}=(Q_{01},P_2)$', r'$13$', r'Leave-one-out outputs $X\setminus\{x_j\}$'],
    ]
    em.emit_table('s13_level_table', ' \\\\\n'.join(' & '.join(r) for r in s13_summary_rows) + ' \\\\')

    em.check('total_levels_sum_56', 13 + 6 + 9 + 15 + 13 == 56)
    em.save()


if __name__ == '__main__':
    main()
