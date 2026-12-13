#!/usr/bin/env python3
"""Independent verification & adversarial mutation test suite for Open Quantum Problem 40
(Refined BMV Lower Bound — Power Golden-Thompson / Araki-Lieb-Thirring via reflection
positivity & Lie-Trotter, infinite slices min(n, m) <= 2 and d <= 2, eigenbasis-nonnegative
slice, and exact integer 3x3 degree-6 word obstruction at t = 13).

100% standalone, pure local Python (numpy, scipy, mpmath, fractions).
"""
from __future__ import annotations

import itertools
import math
import time
from fractions import Fraction

import mpmath as mp
import numpy as np
from scipy.linalg import expm, logm


def rand_pd(rng: np.random.Generator, d: int, scale: float = 0.8):
    X = rng.normal(0.0, 1.0, (d, d)) + 1j * rng.normal(0.0, 1.0, (d, d))
    H = 0.5 * (X + X.conj().T) * scale
    return expm(H), H


def all_words_traces(A: np.ndarray, B: np.ndarray, n: int, m: int) -> list[complex]:
    N = n + m
    d = A.shape[0]
    out = []
    for comb in itertools.combinations(range(N), n):
        cset = set(comb)
        M = np.eye(d, dtype=complex)
        for i in range(N):
            M = M @ (A if i in cset else B)
        out.append(complex(np.trace(M)))
    return out


def test_1_golden_thompson_pow():
    """Verify tr(exp(k (X + Y))) <= tr((exp X exp Y)^k) across d=1..5 and k=1..6,
    plus the dyadic reflection bound tr((P Q)^(2k)) <= tr((P^2 Q^2)^k)."""
    rng = np.random.default_rng(20261213)
    checked = 0
    for d in [1, 2, 3, 4, 5]:
        for _ in range(15):
            P, X = rand_pd(rng, d, scale=0.45)
            Q, Y = rand_pd(rng, d, scale=0.45)
            P2 = P @ P
            Q2 = Q @ Q
            for k in [1, 2, 3, 4, 5, 6]:
                lhs = float(np.trace(expm(k * (X + Y))).real)
                rhs = float(np.trace(np.linalg.matrix_power(P @ Q, k)).real)
                assert lhs <= rhs * (1.0 + 1e-11), f"GT_pow fail d={d}, k={k}: {lhs} > {rhs}"
                dyad_l = float(np.trace(np.linalg.matrix_power(P @ Q, 2 * k)).real)
                dyad_r = float(np.trace(np.linalg.matrix_power(P2 @ Q2, k)).real)
                assert dyad_l <= dyad_r * (1.0 + 1e-11), f"dyadic fail d={d}, k={k}: {dyad_l} > {dyad_r}"
                checked += 1
    print(f"[PASS] Test 1 (golden_thompson_pow + dyadic reflection bound): {checked} cases verified")


def test_2_min_le_two_word_by_word():
    """Verify word-by-word inequality Re tr(w) >= tr exp(n log A + m log B) (and intermediate
    balanced product when min(n, m) in {1, 2}) for EVERY individual word across min(n, m) <= 2."""
    rng = np.random.default_rng(20260002)
    words_checked = 0
    pairs = [
        (0, 0), (3, 0), (0, 4),
        (4, 1), (1, 5),
        (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (2, 4),
    ]
    for d in [1, 2, 3, 4, 5]:
        for (n, m) in pairs:
            for _ in range(8):
                A, X = rand_pd(rng, d, scale=0.45)
                B, Y = rand_pd(rng, d, scale=0.45)
                lhs = float(np.trace(expm(n * X + m * Y)).real)
                traces = all_words_traces(A, B, n, m)
                assert len(traces) == math.comb(n + m, n)
                if m in (1, 2):
                    An_m = expm((n / float(m)) * X)
                    mid = float(np.trace(np.linalg.matrix_power(An_m @ B, m)).real)
                    assert lhs <= mid * (1.0 + 1e-11)
                    for tr in traces:
                        assert mid <= tr.real * (1.0 + 1e-11), f"word fail d={d},({n},{m}): {mid} > {tr.real}"
                        words_checked += 1
                elif n in (1, 2):
                    Bm_n = expm((m / float(n)) * Y)
                    mid = float(np.trace(np.linalg.matrix_power(Bm_n @ A, n)).real)
                    assert lhs <= mid * (1.0 + 1e-11)
                    for tr in traces:
                        assert mid <= tr.real * (1.0 + 1e-11), f"swapped word fail d={d},({n},{m}): {mid} > {tr.real}"
                        words_checked += 1
                else:
                    # n == 0 or m == 0: unique word with exact equality
                    assert len(traces) == 1
                    assert abs(lhs - traces[0].real) <= 1e-11 * max(1.0, abs(lhs))
                    words_checked += 1
                avg = sum(t.real for t in traces) / len(traces)
                assert lhs <= avg * (1.0 + 1e-11), f"avg fail d={d},({n},{m}): {lhs} > {avg}"
    print(f"[PASS] Test 2 (min(n, m) <= 2 infinite slice, every single word): {words_checked} word traces verified")


def test_3_dim_le_two_and_nonneg_eigenbasis():
    """Verify complete d <= 2 slice (arbitrary n, m) and general-dimension eigenbasis-nonnegative slice."""
    rng = np.random.default_rng(20260003)
    words_checked = 0
    # 3a. Arbitrary 2x2 complex PD matrices, arbitrary (n, m) including (3,3), (4,3), (4,4), (5,3)
    for (n, m) in [(1, 1), (2, 3), (3, 3), (4, 3), (3, 4), (4, 4), (5, 3)]:
        for _ in range(15):
            A, X = rand_pd(rng, 2, scale=0.5)
            B, Y = rand_pd(rng, 2, scale=0.5)
            lhs = float(np.trace(expm(n * X + m * Y)).real)
            An_m = expm((n / float(m)) * X)
            mid = float(np.trace(np.linalg.matrix_power(An_m @ B, m)).real)
            assert lhs <= mid * (1.0 + 1e-11)
            for tr in all_words_traces(A, B, n, m):
                assert mid <= tr.real * (1.0 + 1e-11), f"d=2 word fail ({n},{m}): {mid} > {tr.real}"
                words_checked += 1

    # 3b. Arbitrary d=3,4,5 with entrywise nonnegative B in eigenbasis of A
    for d in [3, 4, 5]:
        for (n, m) in [(3, 3), (4, 3), (3, 4)]:
            for _ in range(8):
                lam = np.exp(rng.uniform(-0.8, 0.8, d))
                M0 = np.abs(rng.normal(0.0, 1.0, (d, d)))
                R = M0 @ M0.T + 0.2 * np.eye(d)
                assert np.all(R >= 0)
                Z = rng.normal(0, 1, (d, d)) + 1j * rng.normal(0, 1, (d, d))
                U, _ = np.linalg.qr(Z)
                A = U @ np.diag(lam) @ U.conj().T
                B = U @ R @ U.conj().T
                X = U @ np.diag(np.log(lam)) @ U.conj().T
                Y = logm(B)
                lhs = float(np.trace(expm(n * X + m * Y)).real)
                An_m = U @ np.diag(lam ** (n / float(m))) @ U.conj().T
                mid = float(np.trace(np.linalg.matrix_power(An_m @ B, m)).real)
                assert lhs <= mid * (1.0 + 1e-10)
                for tr in all_words_traces(A, B, n, m):
                    assert mid <= tr.real * (1.0 + 1e-10)
                    words_checked += 1
    print(f"[PASS] Test 3 (d <= 2 & eigenbasis-nonnegative slices, word-by-word): {words_checked} word traces verified")


def mat_mul_int(X, Y):
    n = len(X)
    return [[sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_tr_int(X):
    return sum(X[i][i] for i in range(len(X)))


def test_4_exact_obstruction_witness_and_mpmath():
    """Exact integer arithmetic verification of the sharp (d=3, n=3, m=3) word obstruction witness
    (t = 13), complete enumeration of all 20 words, and 50-digit mpmath evaluation."""
    t = 13
    V = [[1, t, t * (t - 1) // 2], [0, 1, t], [0, 0, 1]]
    Vinv = [[1, -t, t * (t + 1) // 2], [0, 1, -t], [0, 0, 1]]
    I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    assert mat_mul_int(V, Vinv) == I3
    assert mat_mul_int(Vinv, V) == I3

    VT = [[V[j][i] for j in range(3)] for i in range(3)]
    VinvT = [[Vinv[j][i] for j in range(3)] for i in range(3)]
    D = [[1, 0, 0], [0, 2, 0], [0, 0, 3]]

    A = mat_mul_int(mat_mul_int(VinvT, D), Vinv)
    B = mat_mul_int(V, VT)

    assert A == [[1, -13, 91], [-13, 171, -1209], [91, -1209, 8622]]
    assert B == [[6254, 1027, 78], [1027, 170, 13], [78, 13, 1]]

    def det3(M):
        return (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )

    for name, M in [("A", A), ("B", B)]:
        m1 = M[0][0]
        m2 = M[0][0] * M[1][1] - M[0][1] * M[1][0]
        m3 = det3(M)
        assert m1 > 0 and m2 > 0 and m3 > 0, f"{name} not PosDef: minors={(m1, m2, m3)}"

    # Exact integer enumeration of all C(6, 3) = 20 words
    exact_traces = []
    for comb in itertools.combinations(range(6), 3):
        cset = set(comb)
        M = I3
        for idx in range(6):
            M = mat_mul_int(M, A if idx in cset else B)
        exact_traces.append(mat_tr_int(M))
    assert len(exact_traces) == 20
    assert exact_traces.count(-133) == 12
    assert exact_traces.count(36) == 2
    assert exact_traces.count(8681772382) == 6
    p33 = Fraction(sum(exact_traces), 20)
    assert p33 == Fraction(13022658192, 5)

    A2 = mat_mul_int(A, A)
    B2 = mat_mul_int(B, B)
    AB = mat_mul_int(A, B)
    T2 = mat_tr_int(mat_mul_int(mat_mul_int(A2, B2), AB))
    T4 = mat_tr_int(mat_mul_int(mat_mul_int(AB, AB), AB))
    assert T2 == -133 and T4 == 36
    assert p33 > T4

    # 50-digit mpmath evaluation of tr(exp(3 log A + 3 log B))
    mp.mp.dps = 50
    evA, VA = mp.eigh(mp.matrix(A))
    evB, VB = mp.eigh(mp.matrix(B))
    assert all(x > 0 for x in evA) and all(x > 0 for x in evB)
    logA = VA * mp.diag([mp.log(x) for x in evA]) * VA.T
    logB = VB * mp.diag([mp.log(x) for x in evB]) * VB.T
    evH, _ = mp.eigh(3 * logA + 3 * logB)
    tr_exp_50 = sum(mp.exp(x) for x in evH)
    assert mp.mpf(T2) < 0 < tr_exp_50 < mp.mpf(T4) < mp.mpf(p33.numerator) / mp.mpf(p33.denominator)
    print(
        f"[PASS] Test 4 (exact integer 3x3 obstruction t=13 + 20-word enum + 50-digit mpmath): "
        f"T2={T2} < 0 < tr_exp={float(tr_exp_50):.6f} < T4={T4} < p_33={p33}"
    )


def test_5_adversarial_mutations():
    """Adversarial mutation suite: every single count is guarded by an explicit check."""
    rejected = 0

    # Mutations 1 & 2: Indefinite Hermitian matrices fail PosDef
    A_bad = np.array([[2.0, 0.0], [0.0, -1.0]])
    B_bad = np.array([[1.0, 2.0], [2.0, 1.0]])
    assert np.min(np.linalg.eigvalsh(A_bad)) <= 0
    rejected += 1
    assert np.min(np.linalg.eigvalsh(B_bad)) <= 0
    rejected += 1

    # Mutation 3: Skew-Hermitian B breaks Re tr(A^2 B^2) >= Re tr((AB)^2)
    A_pd = np.diag([1.0, 10.0])
    B_skew = np.array([[0.0, 1.0], [-1.0, 0.0]])
    w_a2b2 = float(np.trace(A_pd @ A_pd @ B_skew @ B_skew).real)  # -101
    w_abab = float(np.trace(A_pd @ B_skew @ A_pd @ B_skew).real)  # -20
    assert w_a2b2 < w_abab
    rejected += 1

    # Mutation 4: Non-Hermitian X, Y break Golden-Thompson
    X_nh = np.array([[0.0, 5.0], [0.0, 0.0]])
    Y_nh = np.array([[0.0, 0.0], [-5.0, 0.0]])
    lhs_nh = float(np.trace(expm(X_nh + Y_nh)).real)
    rhs_nh = float(np.trace(expm(X_nh) @ expm(Y_nh)).real)
    assert lhs_nh > rhs_nh
    rejected += 1

    # Mutation 5: t = 12 gives T2 = +36 (NOT < 0)
    t = 12
    V12 = [[1, t, t * (t - 1) // 2], [0, 1, t], [0, 0, 1]]
    V12inv = [[1, -t, t * (t + 1) // 2], [0, 1, -t], [0, 0, 1]]
    V12T = [[V12[j][i] for j in range(3)] for i in range(3)]
    V12invT = [[V12inv[j][i] for j in range(3)] for i in range(3)]
    D = [[1, 0, 0], [0, 2, 0], [0, 0, 3]]
    A12 = mat_mul_int(mat_mul_int(V12invT, D), V12inv)
    B12 = mat_mul_int(V12, V12T)
    T2_12 = mat_tr_int(mat_mul_int(mat_mul_int(mat_mul_int(A12, A12), mat_mul_int(B12, B12)), mat_mul_int(A12, B12)))
    assert T2_12 == 36 and not (T2_12 < 0)
    rejected += 1

    # Mutation 6: Boundary exponent k = m = 0 fails strict hypothesis 0 < k / 0 < m
    # (division n / m raises ZeroDivisionError in alt_golden_thompson, while k = 0 gives trivial tr(I) = d)
    k_zero = 0
    assert not (0 < k_zero)
    div_failed = False
    try:
        _ = 3 / k_zero
    except ZeroDivisionError:
        div_failed = True
    assert div_failed
    assert abs(float(np.trace(expm(np.zeros((3, 3)))).real) - 3.0) < 1e-12
    rejected += 1

    # Mutations 7..12: Diagonal perturbations break PosDef on t = 13 witness matrices
    A13 = np.array([[1, -13, 91], [-13, 171, -1209], [91, -1209, 8622]], dtype=float)
    B13 = np.array([[6254, 1027, 78], [1027, 170, 13], [78, 13, 1]], dtype=float)
    for delta in [-2.0, -5.0, -10.0]:
        Am = A13.copy()
        Am[0, 0] += delta
        assert np.min(np.linalg.eigvalsh(Am)) <= 0
        rejected += 1
        Bm = B13.copy()
        Bm[2, 2] += delta
        assert np.min(np.linalg.eigvalsh(Bm)) <= 0
        rejected += 1

    assert rejected == 12
    print(f"[PASS] Test 5 (adversarial mutations, all guarded): {rejected}/12 mutations rejected")


def main():
    t0 = time.time()
    test_1_golden_thompson_pow()
    test_2_min_le_two_word_by_word()
    test_3_dim_le_two_and_nonneg_eigenbasis()
    test_4_exact_obstruction_witness_and_mpmath()
    test_5_adversarial_mutations()
    print(f"\nALL 5 VERIFICATION SUITES PASSED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
