import random
import time
import numpy as np

# Fast GF(q) arithmetic for q in {2, 3, 4, 5, 7}
class GF:
    def __init__(self, q):
        self.q = q
        if q in (2, 3, 5, 7):
            self.add = np.array([[(i + j) % q for j in range(q)] for i in range(q)], dtype=np.int32)
            self.sub = np.array([[(i - j) % q for j in range(q)] for i in range(q)], dtype=np.int32)
            self.mul = np.array([[(i * j) % q for j in range(q)] for i in range(q)], dtype=np.int32)
            self.inv = np.zeros(q, dtype=np.int32)
            for i in range(1, q):
                for j in range(1, q):
                    if (i * j) % q == 1:
                        self.inv[i] = j
        elif q == 4:
            # 0, 1, 2=a, 3=a+1 with a^2 = a + 1
            self.add = np.array([[i ^ j for j in range(4)] for i in range(4)], dtype=np.int32)
            self.sub = self.add
            mul = [
                [0, 0, 0, 0],
                [0, 1, 2, 3],
                [0, 2, 3, 1],
                [0, 3, 1, 2],
            ]
            self.mul = np.array(mul, dtype=np.int32)
            self.inv = np.array([0, 1, 3, 2], dtype=np.int32)

    def matmul(self, A, B):
        s = A.shape[0]
        m = B.shape[1]
        C = np.zeros((s, m), dtype=np.int32)
        for k in range(A.shape[1]):
            C = self.add[C, self.mul[A[:, k:k+1], B[k:k+1, :]]]
        return C

    def matvec(self, A, v):
        res = np.zeros(A.shape[0], dtype=np.int32)
        for k in range(A.shape[1]):
            res = self.add[res, self.mul[A[:, k], v[k]]]
        return res

    def inv_mat(self, A):
        s = A.shape[0]
        M = np.hstack([A.copy(), np.eye(s, dtype=np.int32)])
        for c in range(s):
            piv = -1
            for r in range(c, s):
                if M[r, c] != 0:
                    piv = r
                    break
            if piv == -1:
                return None
            if piv != c:
                M[[c, piv]] = M[[piv, c]]
            inv_p = self.inv[M[c, c]]
            M[c] = self.mul[inv_p, M[c]]
            for r in range(s):
                if r != c and M[r, c] != 0:
                    f = M[r, c]
                    M[r] = self.sub[M[r], self.mul[f, M[c]]]
        return M[:, s:]

    def det_nonzero(self, M_in):
        s = M_in.shape[0]
        M = M_in.copy()
        for c in range(s):
            piv = -1
            for r in range(c, s):
                if M[r, c] != 0:
                    piv = r
                    break
            if piv == -1:
                return False
            if piv != c:
                M[[c, piv]] = M[[piv, c]]
            inv_p = self.inv[M[c, c]]
            for r in range(c + 1, s):
                if M[r, c] != 0:
                    f = self.mul[M[r, c], inv_p]
                    M[r, c:] = self.sub[M[r, c:], self.mul[f, M[c, c:]]]
        return True


def gen_reduced_words(sinv, s_len):
    rho = len(sinv)
    words = []
    def rec(w):
        if len(w) == s_len:
            words.append(tuple(w))
            return
        for sym in range(rho):
            if not w or sym != sinv[w[-1]]:
                w.append(sym)
                rec(w)
                w.pop()
    rec([])
    return words


def count_singular_words(gf, A_list, B_list, words, s_len):
    # Fast suffix tree evaluation!
    rho = len(A_list)
    bad = 0
    for w in words:
        cols = np.zeros((s_len, s_len), dtype=np.int32)
        cols[:, s_len - 1] = B_list[w[-1]]
        suff = A_list[w[-1]].copy()
        for idx in range(s_len - 2, -1, -1):
            sym = w[idx]
            cols[:, idx] = gf.matvec(suff, B_list[sym])
            if idx > 0:
                suff = gf.matmul(suff, A_list[sym])
        if not gf.det_nonzero(cols):
            bad += 1
    return bad


def rand_invertible(gf, s):
    while True:
        A = np.random.randint(0, gf.q, size=(s, s), dtype=np.int32)
        Ai = gf.inv_mat(A)
        if Ai is not None:
            return A, Ai


def rand_self_inverse_quasi(gf, s, rank1=True):
    # Construct (A, b) with A b = alpha * b and A^2 = I + b r^T (where 1 + r^T b = alpha^2)
    # In basis where b = P e_0:
    # Let P in GL_s(q), b = P[:, 0].
    # On standard basis, A_0 has first column [alpha, 0, ..., 0]^T!
    # Wait: check A_0^2 = I + e_0 u^T with A_0 e_0 = alpha e_0:
    # Write A_0 = [[alpha, w^T], [0, Q_sub]] where Q_sub in GL_{s-1}(q) satisfies Q_sub^2 = I_{s-1}!!
    # Let's check! A_0^2 = [[alpha^2, (alpha I + Q_sub^T?) -> alpha w^T + w^T Q_sub], [0, Q_sub^2]]!
    # YES!! Look at A_0 = [[alpha, w^T], [0, Q_sub]] when Q_sub^2 = I_{s-1}:
    # A_0^2 = [[alpha^2, w^T (alpha I + Q_sub)], [0, I_{s-1}]] = I_s + e_0 [alpha^2 - 1, w^T (alpha I + Q_sub)]!!
    # HOLD EVERYTHING! THAT PARAMETERIZES *EVERY* RANK-1 QUASI-INVOLUTION IN CLOSED FORM!!
    P, Pi = rand_invertible(gf, s)
    # Random involution Q_sub of size s-1: conjugate diag(+-1) or block [[0,1],[1,0]] (works even in char 2!)
    T, Ti = rand_invertible(gf, s - 1)
    D = np.eye(s - 1, dtype=np.int32)
    if gf.q == 2 or gf.q == 4:
        # In char 2, involutions have Jordan blocks [[0,1],[1,0]] and [1]
        k_blocks = random.randint(0, (s - 1) // 2)
        for b_i in range(k_blocks):
            D[2*b_i, 2*b_i] = 0
            D[2*b_i+1, 2*b_i+1] = 0
            D[2*b_i, 2*b_i+1] = 1
            D[2*b_i+1, 2*b_i] = 1
    else:
        for i in range(s - 1):
            if random.random() < 0.5:
                D[i, i] = gf.sub[0, 1] # -1
    Q_sub = gf.matmul(T, gf.matmul(D, Ti))
    alpha = random.randint(1, gf.q - 1) if rank1 else (1 if gf.q in (2, 4) else random.choice([1, gf.q - 1]))
    w = np.random.randint(0, gf.q, size=(s - 1,), dtype=np.int32) if rank1 else np.zeros(s - 1, dtype=np.int32)
    A0 = np.zeros((s, s), dtype=np.int32)
    A0[0, 0] = alpha
    A0[0, 1:] = w
    A0[1:, 1:] = Q_sub
    A = gf.matmul(P, gf.matmul(A0, Pi))
    b = P[:, 0].copy()
    return A, b


def hill_climb_chart(q, s, sinv, rank1=True, max_steps=1500):
    gf = GF(q)
    words = gen_reduced_words(sinv, s)
    rho = len(sinv)
    # Group symbols into pairs (t < sinv[t]) and fixed points (t == sinv[t])
    pairs = [(t, sinv[t]) for t in range(rho) if t < sinv[t]]
    fixed = [t for t in range(rho) if t == sinv[t]]

    def sample_pair():
        A, Ai = rand_invertible(gf, s)
        while True:
            b = np.random.randint(0, q, size=(s,), dtype=np.int32)
            if np.any(b != 0):
                break
        b_inv = gf.matvec(Ai, b)
        if rank1:
            while True:
                r = np.random.randint(0, q, size=(s,), dtype=np.int32)
                # 1 + r^T b_inv != 0
                dot = 0
                for k in range(s):
                    dot = gf.add[dot, gf.mul[r[k], b_inv[k]]]
                if gf.add[1, dot] != 0:
                    break
            # A_inv = (I + b_inv r^T) A^-1
            I_plus = np.eye(s, dtype=np.int32)
            for i in range(s):
                for j in range(s):
                    I_plus[i, j] = gf.add[I_plus[i, j], gf.mul[b_inv[i], r[j]]]
            A_inv = gf.matmul(I_plus, Ai)
        else:
            A_inv = Ai
        return A, b, A_inv, b_inv

    best_global = len(words)
    for restart in range(8):
        A_list = [None] * rho
        B_list = [None] * rho
        for t1, t2 in pairs:
            A, b, Ai, bi = sample_pair()
            A_list[t1], B_list[t1] = A, b
            A_list[t2], B_list[t2] = Ai, bi
        for t in fixed:
            A_list[t], B_list[t] = rand_self_inverse_quasi(gf, s, rank1=rank1)

        cur_bad = count_singular_words(gf, A_list, B_list, words, s)
        best_global = min(best_global, cur_bad)
        if cur_bad == 0:
            return 0, len(words), A_list, B_list

        for step in range(max_steps // 8):
            # Mutate one generator
            choice = random.randrange(len(pairs) + len(fixed))
            if choice < len(pairs):
                t1, t2 = pairs[choice]
                old = (A_list[t1], B_list[t1], A_list[t2], B_list[t2])
                A_list[t1], B_list[t1], A_list[t2], B_list[t2] = sample_pair()
                nb = count_singular_words(gf, A_list, B_list, words, s)
                if nb <= cur_bad:
                    cur_bad = nb
                    best_global = min(best_global, cur_bad)
                    if cur_bad == 0:
                        return 0, len(words), A_list, B_list
                else:
                    A_list[t1], B_list[t1], A_list[t2], B_list[t2] = old
            else:
                t = fixed[choice - len(pairs)]
                old = (A_list[t], B_list[t])
                A_list[t], B_list[t] = rand_self_inverse_quasi(gf, s, rank1=rank1)
                nb = count_singular_words(gf, A_list, B_list, words, s)
                if nb <= cur_bad:
                    cur_bad = nb
                    best_global = min(best_global, cur_bad)
                    if cur_bad == 0:
                        return 0, len(words), A_list, B_list
                else:
                    A_list[t], B_list[t] = old
    return best_global, len(words), None, None


if __name__ == "__main__":
    np.random.seed(42)
    random.seed(42)
    tests = [
        # Test 1: ODD rho = 3 (1 pair + 1 fixed point: sinv = [1, 0, 2]) AND (3 fixed points: [0, 1, 2])!
        ("rho=3 (2-fac+1-fac) q=3 s=4", 3, 4, [1, 0, 2], True),
        ("rho=3 (2-fac+1-fac) q=3 s=5", 3, 5, [1, 0, 2], True),
        ("rho=3 (all 1-fac, r=0) q=3 s=5", 3, 5, [0, 1, 2], False),
        ("rho=3 (all 1-fac, rank1) q=3 s=5", 3, 5, [0, 1, 2], True),
        ("rho=3 (2-fac+1-fac) q=4 s=5", 4, 5, [1, 0, 2], True),
        ("rho=3 (2-fac+1-fac) q=5 s=5", 5, 5, [1, 0, 2], True),
        # Test 2: ODD rho = 5 (2 pairs + 1 fixed point: [1, 0, 3, 2, 4]) over q=3, s=4, 5!
        ("rho=5 (2x2-fac+1-fac, r=0) q=3 s=4", 3, 4, [1, 0, 3, 2, 4], False),
        ("rho=5 (2x2-fac+1-fac, rank1) q=3 s=4", 3, 4, [1, 0, 3, 2, 4], True),
        ("rho=5 (2x2-fac+1-fac, rank1) q=3 s=5", 3, 5, [1, 0, 3, 2, 4], True),
        # Test 3: GF(2)! Does q=2 work for rho=3 or rho=4?
        ("rho=3 (2-fac+1-fac, rank1) q=2 s=4", 2, 4, [1, 0, 2], True),
        ("rho=4 (2x2-fac, r=0) q=2 s=4", 2, 4, [1, 0, 3, 2], False),
        ("rho=4 (2x2-fac, rank1) q=2 s=4", 2, 4, [1, 0, 3, 2], True),
        ("rho=4 (2x2-fac, rank1) q=2 s=5", 2, 5, [1, 0, 3, 2], True),
    ]
    for name, q, s, sinv, r1 in tests:
        t0 = time.time()
        bad, tot, A_l, B_l = hill_climb_chart(q, s, sinv, rank1=r1, max_steps=600)
        dt = time.time() - t0
        status = "UNIVERSAL FOUND!" if bad == 0 else f"min_bad={bad}/{tot}"
        print(f"{name:<40} -> {status:<22} ({dt:.2f}s)")
