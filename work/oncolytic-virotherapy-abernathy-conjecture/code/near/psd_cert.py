"""PSD certificates for exact integer symmetric matrices, matching NHMat.lean (`NHPoly.psdCheck`).

psd_cert(M) -> (s, K, D) with s > 0 (int), K (n x n int, row major), D (list of nonneg ints) such that
    E = s*M - K diag(D) K^T   satisfies   sum_j |E_ij| + sum_j |E_ji| <= 4 E_ii   for all i,
which is exactly what `psdCheck M s K D` verifies in the Lean kernel.

Method: Jacobi-scaled smallest eigenvalue lam of M (mpmath); shift M' = M - (lam/2) diag(M);
LDL^T of M' in high precision; K = round(2^p L), D = round(t d_k), s = 4^p t (t = 2^q chosen so that
D keeps >= p significant bits).  Then E ~ s*(lam/2)*diag(M) + O(2^-p) and is diagonally dominant.
p is increased automatically until the exact integer check passes.
"""
import mpmath
from mpmath import mp, mpf


def check(M, s, K, D):
    """Exact re-implementation of the Lean checker (n x n data assumed)."""
    n = len(M)
    if s <= 0 or any(d < 0 for d in D):
        return False
    E = [[s * M[i][j] - sum(D[k] * K[i][k] * K[j][k] for k in range(len(D)))
          for j in range(n)] for i in range(n)]
    for i in range(n):
        ra = sum(abs(E[i][j]) for j in range(n))
        ca = sum(abs(E[j][i]) for j in range(n))
        if ra + ca > 4 * E[i][i]:
            return False
    return True


def _ldl(A, n):
    L = [[mpf(0)] * n for _ in range(n)]
    d = [mpf(0)] * n
    for j in range(n):
        v = A[j][j] - sum(L[j][k] ** 2 * d[k] for k in range(j))
        if v <= 0:
            return None, None
        d[j] = v
        L[j][j] = mpf(1)
        for i in range(j + 1, n):
            L[i][j] = (A[i][j] - sum(L[i][k] * L[j][k] * d[k] for k in range(j))) / v
    return L, d


def psd_cert(M_int, p0=64, pmax=4096, verbose=False):
    n = len(M_int)
    assert all(len(r) == n for r in M_int)
    assert all(M_int[i][j] == M_int[j][i] for i in range(n) for j in range(n)), "not symmetric"
    assert all(M_int[i][i] > 0 for i in range(n)), "nonpositive diagonal: not PD"
    p = p0
    while p <= pmax:
        mp.prec = 2 * p + 128
        A = [[mpf(M_int[i][j]) for j in range(n)] for i in range(n)]
        sq = [mpmath.sqrt(A[i][i]) for i in range(n)]
        J = mpmath.matrix([[A[i][j] / (sq[i] * sq[j]) for j in range(n)] for i in range(n)])
        ev = mpmath.eigsy(J, eigvals_only=True)
        lam = min(ev[i] for i in range(n))
        if lam <= 0:
            raise ValueError("matrix not positive definite (lambda_min of Jacobi-scaled M = %s)"
                             % mpmath.nstr(lam, 5))
        delta = lam / 2
        Ap = [[A[i][j] - (delta * A[i][i] if i == j else 0) for j in range(n)] for i in range(n)]
        L, d = _ldl(Ap, n)
        if L is None:
            raise ValueError("LDL of shifted matrix failed")
        K = [[int(mpmath.nint(L[i][j] * mpf(2) ** p)) for j in range(n)] for i in range(n)]
        dmin = min(d)
        q = max(0, p + 8 - int(mpmath.floor(mpmath.log(dmin, 2))))
        t = 2 ** q
        D = [int(mpmath.nint(dk * t)) for dk in d]
        s = 4 ** p * t
        if all(x > 0 for x in D) and check(M_int, s, K, D):
            if verbose:
                print("psd_cert: n=%d p=%d q=%d lam_min(J)=%s" % (n, p, q, mpmath.nstr(lam, 5)))
            return s, K, D
        p = p + 64 if p < 512 else 2 * p
    raise ValueError("no certificate found up to p=%d" % pmax)


def lean_list(v):
    return "[" + ", ".join(str(a) for a in v) + "]"


def lean_mat(M):
    return "[" + ",\n  ".join(lean_list(r) for r in M) + "]"


if __name__ == "__main__":
    import random
    random.seed(1)
    n = 12
    from fractions import Fraction
    Lf = [[random.gauss(0, 1) for _ in range(n)] for _ in range(n)]
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            x = sum(Fraction(Lf[i][k]) * Fraction(Lf[j][k]) for k in range(n)) + (Fraction(1, 100) if i == j else 0)
            M[i][j] = M[j][i] = round(x * 10 ** 3000)
    s, K, D = psd_cert(M, verbose=True)
    print(check(M, s, K, D))
