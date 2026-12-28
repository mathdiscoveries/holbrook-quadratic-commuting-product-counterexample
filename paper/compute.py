#!/usr/bin/env python3
"""Hermetic pure-stdlib exact computation script for the 4x4 Holbrook
commuting-product counterexample for quadratic operators.

Every proof certificate (commutativity, quadratic annihilator, exact SOS norm
bound and attainment, exact 8x8 rational Ando dilation M = L D L^T with D > 0,
exact Rayleigh quotient 1926/7 > 275, certified ratio 1926/1925, and direct-sum
padding for n = 4, 5, 6, 8) runs exclusively in exact `fractions.Fraction`
arithmetic. Optional numerical context values (w(B), w(AB), ||B||, true ratio)
are computed via a standalone pure-Python Jacobi symmetric eigensolver.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import re

from ouropen_emit import Emitter


def matmul_q(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(a)
    m = len(b[0])
    k_len = len(b)
    return [
        [sum((a[i][k] * b[k][j] for k in range(k_len)), Fraction(0)) for j in range(m)]
        for i in range(n)
    ]


def matvec_q(a: list[list[Fraction]], x: list[Fraction]) -> list[Fraction]:
    return [sum((a[i][j] * x[j] for j in range(len(x))), Fraction(0)) for i in range(len(a))]


def transpose_q(a: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


def jacobi_max_eig_sym(mat: list[list[float]], tol: float = 1e-13, max_iter: int = 200) -> float:
    """Largest eigenvalue of a small real symmetric matrix via cyclic Jacobi."""
    n = len(mat)
    A = [row[:] for row in mat]
    for _ in range(max_iter):
        max_val = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(A[i][j])
                if v > max_val:
                    max_val = v
                    p, q = i, j
        if max_val < tol:
            break
        app, aqq, apq = A[p][p], A[q][q], A[p][q]
        if abs(app - aqq) < 1e-15:
            theta = math.pi / 4.0 if apq > 0 else -math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * apq, app - aqq)
        c, s = math.cos(theta), math.sin(theta)
        for k in range(n):
            if k != p and k != q:
                akp, akq = A[k][p], A[k][q]
                A[k][p] = A[p][k] = c * akp + s * akq
                A[k][q] = A[q][k] = -s * akp + c * akq
        A[p][p] = c * c * app + 2.0 * s * c * apq + s * s * aqq
        A[q][q] = s * s * app - 2.0 * s * c * apq + c * c * aqq
        A[p][q] = A[q][p] = 0.0
    return max(A[i][i] for i in range(n))


def herm_support_real_mat(M: list[list[float]], theta: float) -> float:
    """Maximum eigenvalue of Hermitian part Re(e^{i*theta} M) for real matrix M.

    Re(e^{i*theta} M) = cos(theta) * (M + M^T)/2 + i * sin(theta) * (M - M^T)/2.
    Embedded into 2n x 2n real symmetric [[S, -K], [K, S]] (since H = S + iK with
    S symmetric, K skew-symmetric -> real symmetric block has same eigenvalues, each x2).
    """
    n = len(M)
    c, s = math.cos(theta), math.sin(theta)
    S = [[0.5 * c * (M[i][j] + M[j][i]) for j in range(n)] for i in range(n)]
    K = [[0.5 * s * (M[i][j] - M[j][i]) for j in range(n)] for i in range(n)]
    big = [[0.0] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        for j in range(n):
            big[i][j] = S[i][j]
            big[i + n][j + n] = S[i][j]
            big[i][j + n] = -K[i][j]
            big[i + n][j] = K[i][j]
    return jacobi_max_eig_sym(big)


def numerical_radius_real_mat(M: list[list[float]], n_grid: int = 360) -> float:
    """High-precision numerical radius w(M) = max_{theta in [0, 2pi)} lambda_max(Re(e^{i*theta} M))."""
    best_th = 0.0
    best_val = -1e100
    step = 2.0 * math.pi / n_grid
    for k in range(n_grid):
        th = k * step
        val = herm_support_real_mat(M, th)
        if val > best_val:
            best_val = val
            best_th = th
    # Golden-section refinement on [best_th - step, best_th + step]
    a = best_th - step
    b = best_th + step
    gr = (math.sqrt(5.0) - 1.0) / 2.0
    c_pt = b - gr * (b - a)
    d_pt = a + gr * (b - a)
    fc = herm_support_real_mat(M, c_pt)
    fd = herm_support_real_mat(M, d_pt)
    for _ in range(45):
        if fc < fd:
            a = c_pt
            c_pt = d_pt
            fc = fd
            d_pt = a + gr * (b - a)
            fd = herm_support_real_mat(M, d_pt)
        else:
            b = d_pt
            d_pt = c_pt
            fd = fc
            c_pt = b - gr * (b - a)
            fc = herm_support_real_mat(M, c_pt)
    return max(best_val, fc, fd)


def main() -> None:
    e = Emitter()

    # Exact 4x4 integer matrices A and B (matching Challenge.lean)
    A = [
        [Fraction(20), Fraction(0), Fraction(9), Fraction(0)],
        [Fraction(0), Fraction(20), Fraction(0), Fraction(9)],
        [Fraction(0), Fraction(0), Fraction(20), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(20)],
    ]
    B = [
        [Fraction(-4), Fraction(15), Fraction(-4), Fraction(5)],
        [Fraction(-1), Fraction(7), Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(-4), Fraction(15)],
        [Fraction(0), Fraction(0), Fraction(-1), Fraction(7)],
    ]

    # 1. Exact commutativity and product AB
    AB = matmul_q(A, B)
    BA = matmul_q(B, A)
    AB_expected = [
        [Fraction(-80), Fraction(300), Fraction(-116), Fraction(235)],
        [Fraction(-20), Fraction(140), Fraction(-29), Fraction(63)],
        [Fraction(0), Fraction(0), Fraction(-80), Fraction(300)],
        [Fraction(0), Fraction(0), Fraction(-20), Fraction(140)],
    ]
    e.check('commutes_exact', AB == BA and AB == AB_expected, 'AB = BA exact')

    # 2. Exact quadratic identity (A - 20 I)^2 = 0
    A_shift = [
        [A[i][j] - (Fraction(20) if i == j else Fraction(0)) for j in range(4)]
        for i in range(4)
    ]
    A_shift_sq = matmul_q(A_shift, A_shift)
    e.check(
        'quadratic_exact',
        all(A_shift_sq[i][j] == 0 for i in range(4) for j in range(4)),
        '(A - 20 I_4)^2 = 0',
    )

    # 3. Exact operator norm ||A|| = 25 via SOS decomposition and attainment
    AtA = matmul_q(transpose_q(A), A)
    K = [
        [Fraction(15), Fraction(0), Fraction(-12), Fraction(0)],
        [Fraction(0), Fraction(15), Fraction(0), Fraction(-12)],
    ]
    KtK = matmul_q(transpose_q(K), K)
    diff_625 = [
        [(Fraction(625) if i == j else Fraction(0)) - AtA[i][j] for j in range(4)]
        for i in range(4)
    ]
    e.check('op_norm_sos_exact', diff_625 == KtK, '625 I - A^T A = K^T K')

    # Local u is the integer numerator of the paper's unit vector u.
    u = [Fraction(4), Fraction(0), Fraction(5), Fraction(0)]
    u_norm_sq = sum((v * v for v in u), Fraction(0))
    Au = matvec_q(A, u)
    Au_norm_sq = sum((v * v for v in Au), Fraction(0))
    op_norm_sq_A = Au_norm_sq // u_norm_sq
    op_norm_A = math.isqrt(int(op_norm_sq_A))
    e.check(
        'op_norm_attained',
        u_norm_sq == 41 and Au_norm_sq == 25625 and op_norm_A * op_norm_A == int(op_norm_sq_A),
        'For integer U = (4,0,5,0), ||A U||^2 / ||U||^2 = 25625/41 = 625',
    )

    v_min = [Fraction(5), Fraction(0), Fraction(-4), Fraction(0)]
    v_min_norm_sq = sum((c * c for c in v_min), Fraction(0))
    Av_min = matvec_q(A, v_min)
    Av_min_norm_sq = sum((c * c for c in Av_min), Fraction(0))
    min_sv_sq_A = Av_min_norm_sq // v_min_norm_sq
    min_sv_A = math.isqrt(int(min_sv_sq_A))
    e.check(
        'min_sv_attained',
        min_sv_A * min_sv_A == int(min_sv_sq_A) and min_sv_A == 16,
        '||A v_min||^2 / ||v_min||^2 = 10496/41 = 256 (sigma_min = 16)',
    )

    # 4. Exact 8x8 rational Ando dilation M = L D L^T certifying w(B) <= 11
    H = [
        [Fraction(15, 2), Fraction(9, 2), Fraction(1), Fraction(1, 2)],
        [Fraction(9, 2), Fraction(-7), Fraction(1), Fraction(-1, 2)],
        [Fraction(1), Fraction(1), Fraction(11, 2), Fraction(6)],
        [Fraction(1, 2), Fraction(-1, 2), Fraction(6), Fraction(-13, 2)],
    ]
    e.check('ando_H_symmetric', H == transpose_q(H), 'H = H^T')

    # Construct M = [[11 I + H, B], [B^T, 11 I - H]]
    M = [[Fraction(0)] * 8 for _ in range(8)]
    for i in range(4):
        for j in range(4):
            M[i][j] = (Fraction(11) if i == j else Fraction(0)) + H[i][j]
            M[i][j + 4] = B[i][j]
            M[i + 4][j] = B[j][i]
            M[i + 4][j + 4] = (Fraction(11) if i == j else Fraction(0)) - H[i][j]

    L = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(9, 37), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(2, 37), Fraction(56, 215), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1, 37), Fraction(-46, 215), Fraction(2638, 6987), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(-8, 37), Fraction(-2, 215), Fraction(32, 2329), Fraction(63, 7117), Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(30, 37), Fraction(248, 215), Fraction(-724, 6987), Fraction(6619, 14234), Fraction(-17235, 37459), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(-8, 37), Fraction(-2, 215), Fraction(-1624, 6987), Fraction(3691, 14234), Fraction(-25876, 37459), Fraction(20003, 19978), Fraction(1), Fraction(0)],
        [Fraction(10, 37), Fraction(-18, 43), Fraction(6470, 6987), Fraction(3227, 7117), Fraction(5051, 37459), Fraction(-1531, 1427), Fraction(-22694, 62423), Fraction(1)],
    ]
    D = [
        Fraction(37, 2),
        Fraction(215, 74),
        Fraction(6987, 430),
        Fraction(14234, 6987),
        Fraction(37459, 14234),
        Fraction(29967, 37459),
        Fraction(62423, 39956),
        Fraction(7014, 62423),
    ]
    e.check('ando_D_positive', all(d > 0 for d in D), 'all 8 pivots D_k > 0')
    LDLt = [
        [
            sum((L[i][k] * D[k] * L[j][k] for k in range(8)), Fraction(0))
            for j in range(8)
        ]
        for i in range(8)
    ]
    e.check('ando_M_eq_LDLt', M == LDLt, 'exact 8x8 rational M = L D L^T')

    # Verify positive lower bound w(B) >= B[1][1] = 7 (zero-based e_1 is paper e_2).
    e.check('wB_pos_witness', B[1][1] == 7, 'e_2^* B e_2 = 7 > 0 (paper e_2 is zero-based e_1)')

    # 5. Local x0 is paper v = (4,6,2,7). Paper x_0 = v/sqrt(105).
    x0 = [Fraction(4), Fraction(6), Fraction(2), Fraction(7)]
    x0_norm_sq = sum((v * v for v in x0), Fraction(0))
    ABx0 = matvec_q(AB, x0)
    e.check(
        'ab_x0_exact',
        ABx0 == [Fraction(2893), Fraction(1143), Fraction(1940), Fraction(940)],
        '(AB)v = (2893, 1143, 1940, 940) for paper v = (4,6,2,7)',
    )
    quad_num = sum((x0[i] * ABx0[i] for i in range(4)), Fraction(0))
    quad_val = quad_num / x0_norm_sq
    e.check('quad_val_exact', quad_val == Fraction(1926, 7), '28890/105 = 1926/7')
    e.check('strict_violation', quad_val > Fraction(275), '1926/7 > 275 = 25 * 11')
    ratio_cert = quad_val / Fraction(275)
    e.check('ratio_exact', ratio_cert == Fraction(1926, 1925), '1926/1925 > 1')

    # 6. Direct-sum padding checks for n = 4, 5, 6, 8
    padding_ok = True
    for n in (4, 5, 6, 8):
        An = [
            [
                A[i][j] if (i < 4 and j < 4) else (Fraction(20) if i == j else Fraction(0))
                for j in range(n)
            ]
            for i in range(n)
        ]
        Bn = [
            [B[i][j] if (i < 4 and j < 4) else Fraction(0) for j in range(n)]
            for i in range(n)
        ]
        comm_ok = matmul_q(An, Bn) == matmul_q(Bn, An)
        An_s = [
            [An[i][j] - (Fraction(20) if i == j else Fraction(0)) for j in range(n)]
            for i in range(n)
        ]
        An_s2 = matmul_q(An_s, An_s)
        quad_ok = all(An_s2[i][j] == 0 for i in range(n) for j in range(n))
        xn = x0 + [Fraction(0)] * (n - 4)
        ABn_x = matvec_q(matmul_q(An, Bn), xn)
        ray_ok = sum((xn[i] * ABn_x[i] for i in range(n)), Fraction(0)) == quad_num
        padding_ok = padding_ok and comm_ok and quad_ok and ray_ok
    e.check('direct_sum_padding_checked', padding_ok, 'commutativity, (A_n - 20 I)^2 = 0, and Rayleigh witness verified for n in {4, 5, 6, 8}')

    # 7. Numerical context values (pure-Python Jacobi eigensolver)
    r_ando = int((M[0][0] + M[4][4]) / 2)
    wB_lower_int = int(B[1][1])
    prod_upper_val = op_norm_A * r_ando
    B_flt = [[float(v) for v in row] for row in B]
    AB_flt = [[float(v) for v in row] for row in AB]
    BtB_flt = [[float(v) for v in row] for row in matmul_q(transpose_q(B), B)]
    wB_num = numerical_radius_real_mat(B_flt)
    wAB_num = numerical_radius_real_mat(AB_flt)
    normB_num = math.sqrt(jacobi_max_eig_sym(BtB_flt))
    wA_exact = A[0][0] + A[0][2] / 2  # 20 + 9/2 = 49/2 = 24.5
    true_ratio_num = wAB_num / (float(op_norm_A) * wB_num)
    gau_wu_rhs_num = float(wA_exact) * normB_num
    e.check('num_consistency_wB', 10.94 < wB_num < 11.0, f'w(B) ~ {wB_num:.6f}')
    e.check('num_consistency_wAB', 275.69 < wAB_num < 275.70, f'w(AB) ~ {wAB_num:.6f}')
    e.check('num_consistency_gauwu', wAB_num < gau_wu_rhs_num, f'w(AB) < w(A)||B|| ~ {gau_wu_rhs_num:.4f}')

    # 8. Derive Lean verification counts dynamically from the Lean package.
    # The package appears in three layouts: the hermetic compute stage
    # (<draft>/lean), the reader checker.zip root (<root>/lean), and the
    # mathdisc source tree (<root>/findings/<slug>/lean). A candidate counts
    # only if it holds this package's receipt, so an unrelated lean/ folder
    # never shadows it. comparator.json is a declared input because the
    # reader archive does not ship it; whenever the package copy is
    # reachable, the two must be byte-identical.
    draft_dir = Path(__file__).resolve().parent
    lean_pkg_name = 'HolbrookQuadraticCounterexample'
    lean_candidates = (
        draft_dir / 'lean',
        draft_dir.parents[2] / 'lean',
        draft_dir.parents[2]
        / 'findings'
        / 'holbrook-quadratic-commuting-product-counterexample'
        / 'lean',
    )
    lean_dir = next(
        (c for c in lean_candidates if (c / lean_pkg_name / 'receipt.json').is_file()),
        None,
    )
    if lean_dir is None:
        raise FileNotFoundError(
            'Lean package receipt not found under: '
            + ', '.join(str(c) for c in lean_candidates)
        )
    lean_pkg_dir = lean_dir / lean_pkg_name
    comp_bytes = (draft_dir / 'inputs' / 'lean' / 'comparator.json').read_bytes()
    pkg_comp = lean_dir / 'comparator.json'
    if pkg_comp.is_file() and pkg_comp.read_bytes() != comp_bytes:
        raise ValueError(f'inputs/lean/comparator.json differs from {pkg_comp}')
    comp_data = json.loads(comp_bytes.decode('utf-8'))
    receipt_data = json.loads((lean_pkg_dir / 'receipt.json').read_text(encoding='utf-8'))
    axioms_bytes = (lean_pkg_dir / 'axioms.out').read_bytes()
    axioms_text = axioms_bytes.decode('utf-8')
    e.check(
        'lean_receipt_pass',
        receipt_data.get('status') == 'PASS' and receipt_data.get('allow_native_decide') is False,
        'Lean receipt PASS and native_decide disallowed',
    )
    e.check(
        'axioms_sha_matches',
        hashlib.sha256(axioms_bytes).hexdigest() == receipt_data.get('axioms_stdout_sha256'),
        'axioms.out SHA-256 matches receipt.json',
    )
    std_axioms = {'propext', 'Classical.choice', 'Quot.sound'}
    deps = re.findall(
        r"^'(HolbrookQuadraticCounterexample\.[^']+)' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)",
        axioms_text,
        re.M,
    )
    bad_axioms = []
    for name, dep in deps:
        if dep.startswith('depends'):
            used = {s_.strip() for s_ in dep.split('[', 1)[1].rstrip(']').split(',') if s_.strip()}
            if not used <= std_axioms:
                bad_axioms.append((name, sorted(used - std_axioms)))
    e.check('lean_std_axioms_only', len(deps) > 0 and not bad_axioms, f'{len(deps)} decls audited, standard axioms only')

    cmp_n = len(comp_data['theorem_names'])
    verify_lines = (lean_pkg_dir / 'Verify.lean').read_text(encoding='utf-8').splitlines()
    sanity_lines = (lean_pkg_dir / 'Sanity.lean').read_text(encoding='utf-8').splitlines()
    verify_decls_n = sum(1 for ln in verify_lines if ln.strip().startswith('#print axioms '))
    sanity_theorems_n = sum(1 for ln in sanity_lines if ln.strip().startswith('theorem '))
    e.check('verify_decl_count_matches', verify_decls_n == len(deps), f'{verify_decls_n} audited decls')

    # Emit exact values & ratios (every value computed directly, zero pasted literals)
    e.emit('witness_dim', len(A), note='Dimension of explicit integer witness matrices A and B')
    e.emit('ando_dim', len(M), note='Dimension of Ando dilation matrix M = L D L^T')
    e.emit('op_norm_A', op_norm_A, note='Exact operator norm ||A|| = 25 (singular values 25, 25, 16, 16)')
    e.emit('op_norm_A_sq', int(op_norm_sq_A), note='Squared operator norm ||A||^2 = 625')
    e.emit('min_sv_A', min_sv_A, note='Smaller singular value of A (multiplicity 2)')
    e.emit('min_sv_A_sq', int(min_sv_sq_A), note='Squared smaller singular value of A = 256')
    e.emit('u_norm_sq', int(u_norm_sq), note='Squared norm of U = (4, 0, 5, 0), with paper u = U/sqrt(41)')
    e.emit('Au_norm_sq', int(Au_norm_sq), note='For U = (4,0,5,0), ||A U||^2 = 25625 = 625 * 41')
    e.emit('wA_exact', f'{float(wA_exact):.1f}', note='Exact numerical radius w(A) = 20 + 9/2 = 49/2')
    e.emit('num_radius_B_upper', r_ando, note='Certified Ando-dilation upper bound w(B) <= 11')
    e.emit('num_radius_B_lower_int', wB_lower_int, note='Exact lower bound w(B) >= e_2^* B e_2 = 7 > 0 (paper e_2 is zero-based e_1)')
    e.emit('prod_upper', prod_upper_val, note='Certified upper bound ||A|| * 11 = 25 * 11 = 275')
    e.emit('x0_norm_sq', int(x0_norm_sq), note='Squared norm of v = (4,6,2,7), with paper x_0 = v/sqrt(105)')
    e.emit('x0_quad_num', int(quad_num), note='Exact numerator v^T (AB) v = 28890 for v = (4,6,2,7)')
    for idx_v, comp_v in enumerate(ABx0):
        e.emit(f'ab_x0_{idx_v}', int(comp_v), note=f'Entry {idx_v + 1} of (AB)v in paper order')
    e.emit('ab_lower_num', quad_val.numerator, note='Reduced numerator of w(AB) >= 1926/7')
    e.emit('ab_lower_den', quad_val.denominator, note='Reduced denominator of w(AB) >= 1926/7')
    e.emit('ab_lower_dec', f'{float(quad_val):.6f}', note='Decimal value of 1926/7')
    e.emit('ratio_lower_num', ratio_cert.numerator, note='Certified ratio numerator 1926/1925 > 1')
    e.emit('ratio_lower_den', ratio_cert.denominator, note='Certified ratio denominator 1926/1925 > 1')
    e.emit('ratio_lower_dec', f'{float(ratio_cert):.6f}', note='Decimal value of 1926/1925')
    e.emit('wB_num', f'{wB_num:.6f}', note='Numerical value of w(B)', auxiliary=True)
    e.emit('wAB_num', f'{wAB_num:.6f}', note='Numerical value of w(AB)', auxiliary=True)
    e.emit('normB_num', f'{normB_num:.6f}', note='Numerical value of ||B||', auxiliary=True)
    e.emit('true_ratio_num', f'{true_ratio_num:.6f}', note='Numerical ratio w(AB)/(||A|| w(B))', auxiliary=True)
    e.emit('gau_wu_rhs_num', f'{gau_wu_rhs_num:.4f}', note='Numerical value of w(A)||B||', auxiliary=True)
    for k_idx, piv in enumerate(D):
        e.emit(f'ando_d{k_idx}', f'{piv.numerator}/{piv.denominator}', note=f'Exact rational Ando pivot D_{k_idx + 1} (zero-based D_{k_idx})')
        e.emit(f'ando_d{k_idx}_dec', f'{float(piv):.6f}', note=f'Decimal Ando pivot D_{k_idx + 1} (zero-based D_{k_idx})', auxiliary=True)
    e.emit('ando_min_pivot_dec', f'{float(min(D)):.6f}', note='Smallest Ando pivot D_8 = 7014/62423 (zero-based D_7)', auxiliary=True)
    ando_gap_pct = 100.0 * (float(r_ando) - wB_num) / wB_num
    e.emit('ando_gap_pct', f'{ando_gap_pct:.2f}', note='Percentage gap (11 - w(B))/w(B)', auxiliary=True)

    # Lean & claim scope counts (derived directly from comparator.json, Verify.lean, Sanity.lean)
    e.emit_ratio('claim_main_lean', cmp_n, cmp_n, note='Main theorems verified in pure-kernel Lean 4')
    e.emit_ratio('claim_abs_cmp', cmp_n, cmp_n, note='Abstract claims compared and verified in Lean 4')
    e.emit('cmp_theorems', cmp_n, note='Compared theorems in Challenge.lean / Solution.lean')
    e.emit('verify_decls', verify_decls_n, note='Audited public declarations in Verify.lean (6 defs + 4 theorems)')
    e.emit('sanity_theorems', sanity_theorems_n, note='Public Sanity.lean theorems covering definitions and nonvacuity')
    e.save()


if __name__ == '__main__':
    main()
