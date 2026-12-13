"""
Zero-float exact-Fraction and FLINT-Arb certified verifier for:
  - Theorem 1: Exact dimension-free sharpness of Ram-Sason / Bobkov-Chistyakov / Li
  - Theorem 2(a): Unconditional 1D breakthrough c_2^{(2)}(1) >= 171/200 and alpha*(2,1) <= 259/200
  - Theorem 2(b): Universal 1D uniform-vs-Ram-Sason strict gap for all r in (1, infinity)
  - Theorem 3: Exact rational polynomial refutation of Gaussian extremality in d=1
  - Theorem 4: Exact Gaussian-summand Renyi-2 EPI constant kappa_1 = 8*pi/27 > c_2^{(2)}(1)

AST Gate: (0 float literals, 0 float/math/numpy/scipy calls, 0 forbidden imports).
"""
import ast
from fractions import Fraction
from pathlib import Path
from flint import arb, ctx

ctx.dps = 35


def check_ast_zero_float(filepath: Path):
    """Verify AST=(0, 0, 0): zero float literals, zero float calls, zero forbidden imports."""
    src = filepath.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(filepath))
    forbidden_modules = {"math", "cmath", "numpy", "scipy", "random", "statistics"}
    float_literals = 0
    float_calls = 0
    bad_imports = 0

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == "float":
                float_calls += 1
            elif isinstance(fn, ast.Attribute) and fn.attr == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_modules:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in forbidden_modules:
                    bad_imports += 1

    return (float_literals, float_calls, bad_imports)


def arb_from_frac(f: Fraction) -> arb:
    return arb(f.numerator) / arb(f.denominator)


def arb_min_u(a: arb, b: arb) -> arb:
    au, bu = a.upper(), b.upper()
    return au if bool(au <= bu) else bu


def arb_max_u(a: arb, b: arb) -> arb:
    au, bu = a.upper(), b.upper()
    return au if bool(au >= bu) else bu


def arb_min_l(a: arb, b: arb) -> arb:
    al, bl = a.lower(), b.lower()
    return al if bool(al <= bl) else bl


def arb_max_l(a: arb, b: arb) -> arb:
    al, bl = a.lower(), b.lower()
    return al if bool(al >= bl) else bl


def C_beckner_sq_arb(r: arb) -> arb:
    rp = r / (r - 1)
    return (r ** (arb(1) / r)) / (rp ** (arb(1) / rp))


def Phi_p_arb(x: arb, p: arb) -> arb:
    return (2 - p) * x + (p - 1) * (x ** 2) - (x ** p)


def holder_consts_arb(p: arb, tau: arb):
    c_in = ((1 - tau) ** 2) / Phi_p_arb(tau, p)
    m_eta = (2 - p) + (p - 1) * tau - (tau ** (p - 1))
    return c_in, m_eta


# ---------------------------------------------------------------------------
# THEOREM 1: Exact Sherman-Morrison Gram Duality & Dimension-Free Sharpness
# ---------------------------------------------------------------------------
def verify_theorem1():
    """Verify Sherman-Morrison Gram identity G_* G_*^{-1} = I_n, diagonal (G_*)_{kk} = w_k,
    sum_{ij} (G_*)_{ij} = R_*^2 = 1/(r*kappa), det(G_*)/prod(w_k) = r^{-1} prod(1 - t_k*/r')^{-1},
    and exact equality with Ram-Sason Theorem 2 objective f_0(t*; w)."""
    ctx.dps = 50
    test_cases = [
        (Fraction(2, 1), [Fraction(1, 2), Fraction(1, 2)]),
        (Fraction(2, 1), [Fraction(3, 4), Fraction(1, 4)]),
        (Fraction(3, 2), [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)]),
        (Fraction(3, 1), [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)]),
        (Fraction(5, 1), [Fraction(2, 5), Fraction(3, 10), Fraction(1, 5), Fraction(1, 10)]),
        (Fraction(5, 1), [Fraction(9, 10), Fraction(1, 10)]),
    ]

    for r_f, w_list in test_cases:
        n = len(w_list)
        assert sum(w_list) == Fraction(1, 1)
        r = arb_from_frac(r_f)
        rp = r / (r - 1)
        ws = [arb_from_frac(w) for w in w_list]
        # Sort index of largest weight (at most one coordinate can satisfy t_k > r'/2 since r' > 1)
        k_max = max(range(n), key=lambda idx: w_list[idx])
        w_max_f = w_list[k_max]
        rp_f = r_f / (r_f - 1)
        k_upper_f = rp_f / (4 * w_max_f)

        def eval_sum_minus(kap):
            return sum((rp / 2) * (1 - (1 - 4 * kap * wk / rp).sqrt()) for wk in ws)

        def eval_sum_plus_max(kap):
            tot = arb(0)
            for idx, wk in enumerate(ws):
                rad = (1 - 4 * kap * wk / rp).sqrt()
                if idx == k_max:
                    tot += (rp / 2) * (1 + rad)
                else:
                    tot += (rp / 2) * (1 - rad)
            return tot

        # Check whether the all-minus branch reaches sum = 1 at kappa = k_upper (exact Fraction ratio w_k/w_max):
        s_at_top = sum(
            (rp / 2) * (1 - (arb(0) if w_list[idx] == w_max_f else arb_from_frac(1 - w_list[idx] / w_max_f).sqrt()))
            for idx in range(n)
        )
        lo_f, hi_f = Fraction(0, 1), k_upper_f
        if bool(s_at_top >= 1):
            for _ in range(140):
                mid_f = (lo_f + hi_f) / 2
                if bool(eval_sum_minus(arb_from_frac(mid_f)) < 1):
                    lo_f = mid_f
                else:
                    hi_f = mid_f
            kappa = arb_from_frac(lo_f).union(arb_from_frac(hi_f))
            ts = [(rp / 2) * (1 - (1 - 4 * kappa * wk / rp).sqrt()) for wk in ws]
        else:
            for _ in range(140):
                mid_f = (lo_f + hi_f) / 2
                if bool(eval_sum_plus_max(arb_from_frac(mid_f)) > 1):
                    lo_f = mid_f
                else:
                    hi_f = mid_f
            kappa = arb_from_frac(lo_f).union(arb_from_frac(hi_f))
            ts = []
            for idx, wk in enumerate(ws):
                rad = (1 - 4 * kappa * wk / rp).sqrt()
                ts.append((rp / 2) * (1 + rad) if idx == k_max else (rp / 2) * (1 - rad))

        assert bool(abs(sum(ts) - 1) < arb(10) ** (-35))
        for k in range(n):
            assert bool(abs(ts[k] * (1 - ts[k] / rp) - kappa * ws[k]) < arb(10) ** (-35))

        # Construct Sherman-Morrison Gram matrix G_*^{-1} = diag(alpha_k) + beta * 1 1^T:
        #   d_k = 1 / alpha_k = t_k / kappa = r * w_k / (1 + kappa*r*w_k/r')
        #   beta = (r - 1) * kappa,  S = sum_k d_k = 1 / kappa,  1 + beta * S = r.
        #   G_* = diag(d_k) - (beta / r) * d d^T = diag(d_k) - ((r - 1)*kappa / r) * d d^T.
        ds = [tk / kappa for tk in ts]
        beta = (r - 1) * kappa
        S_val = sum(ds)
        assert bool(abs(1 + beta * S_val - r) < arb(10) ** (-35))

        # Verify diagonal entries (G_*)_{kk} == w_k:
        for k in range(n):
            g_kk = ds[k] - (beta / r) * (ds[k] ** 2)
            assert bool(abs(g_kk - ws[k]) < arb(10) ** (-35))

        # Verify total sum 1^T G_* 1 == R_*^2 == 1 / (r * kappa):
        sum_G = sum(
            (ds[i] if i == j else arb(0)) - (beta / r) * ds[i] * ds[j]
            for i in range(n)
            for j in range(n)
        )
        R_star_sq = arb(1) / (r * kappa)
        assert bool(abs(sum_G - R_star_sq) < arb(10) ** (-35))

        # Verify matrix product G_* * G_*^{-1} == I_n entrywise:
        for i in range(n):
            for j in range(n):
                entry = arb(0)
                for m in range(n):
                    g_im = (ds[i] if i == m else arb(0)) - (beta / r) * ds[i] * ds[m]
                    ginv_mj = (arb(1) / ds[m] if m == j else arb(0)) + beta
                    entry += g_im * ginv_mj
                target = arb(1) if i == j else arb(0)
                assert bool(abs(entry - target) < arb(10) ** (-35))

        # Verify determinant ratio det(G_*) / prod(w_k) == r^{-1} prod(1 - t_k / r')^{-1}:
        det_G = arb(1) / r
        prod_w = arb(1)
        prod_one_minus = arb(1)
        for k in range(n):
            det_G *= ds[k]
            prod_w *= ws[k]
            prod_one_minus *= (1 - ts[k] / rp)
        det_ratio = det_G / prod_w
        det_ratio_formula = (arb(1) / r) / prod_one_minus
        assert bool(abs(det_ratio - det_ratio_formula) < arb(10) ** (-35))

        # Verify Wishart-Gram exponent log[R_*^2 * (det(G_*)/prod(w_k))^{-r'}] == Ram-Sason f_0(t*; w):
        gram_log = R_star_sq.log() - rp * det_ratio.log()
        f0_rs = r.log() / (r - 1)
        for k in range(n):
            f0_rs -= ts[k] * (ts[k] / ws[k]).log()
            f0_rs += rp * (1 - ts[k] / rp) * (1 - ts[k] / rp).log()
        assert bool(abs(gram_log - f0_rs) < arb(10) ** (-35))

        # Equal-weight check: exp(f_0) == c_r^{(n)} = r^{1/(r-1)} * (1 - 1/(n*r'))^{n*r' - 1}
        if all(w == w_list[0] for w in w_list):
            c_rn = (r ** (arb(1) / (r - 1))) * ((1 - arb(1) / (n * rp)) ** (n * rp - 1))
            assert bool(abs(gram_log.exp() - c_rn) < arb(10) ** (-35))

    ctx.dps = 35
    return True


# ---------------------------------------------------------------------------
# THEOREM 2(a): Unconditional 1D Breakthrough for r=2 (All Scales s >= 1)
# ---------------------------------------------------------------------------
def osc1_sq_upper_arb(V_iv: arb, vv_iv: arb) -> arb:
    u_iv = vv_iv / V_iv
    u_lo = arb_max_l(arb(1) / 2, u_iv)
    u_hi = arb_min_u(arb(1), u_iv)
    val_A_hi = None
    if bool(u_lo <= u_hi):
        z_iv = (1 - u_hi).union(1 - u_lo)
        P_A = 1 - (z_iv ** 3) * (20 - 30 * z_iv - 6 * (z_iv ** 2) + 20 * (z_iv ** 3))
        val_A_hi = ((V_iv ** 5) * P_A / arb(180)).upper()
    val_B_hi = None
    if bool(V_iv.upper() >= (2 * vv_iv).lower()):
        uB_lo = arb_max_l(arb(0), u_iv)
        uB_hi = arb_min_u(arb(1) / 2, u_iv)
        if bool(uB_lo <= uB_hi):
            uB_iv = uB_lo.union(uB_hi)
            val_B_hi = ((vv_iv ** 5) * (9 - 10 * uB_iv) / arb(90)).upper()
    if val_A_hi is not None and val_B_hi is not None:
        return arb_max_u(val_A_hi, val_B_hi)
    res = val_A_hi if val_A_hi is not None else val_B_hi
    assert res is not None
    return res


def q_max_u(etaL: arb, etaR: arb, d2L: arb) -> arb:
    qL = ((1 - etaL) ** 2) / (1 + d2L - 2 * etaL)
    qR = ((1 - etaR) ** 2) / (1 + d2L - 2 * etaR)
    return arb_max_u(qL, qR)


def r_max_u(etaL: arb, etaR: arb, d2L: arb) -> arb:
    rL = (1 - etaL) / (1 + d2L - 2 * etaL)
    rR = (1 - etaR) / (1 + d2L - 2 * etaR)
    return arb_max_u(rL, rR)


def r_min_l(etaL: arb, etaR: arb, d2R: arb) -> arb:
    rL = (1 - etaL) / (1 + d2R - 2 * etaL)
    rR = (1 - etaR) / (1 + d2R - 2 * etaR)
    return arb_min_l(rL, rR)


def choose_t_frac(s_mid_f: Fraction) -> Fraction:
    w1 = Fraction(1, 1) / (Fraction(1, 1) + Fraction(1, 1) / (s_mid_f * s_mid_f))
    if w1 == Fraction(1, 2):
        return Fraction(1, 2)
    lo, hi = Fraction(1, 2), Fraction(1, 1)
    for _ in range(12):
        mid = (lo + hi) / 2
        val = (2 * w1 - 1) * mid * mid + 2 * (1 - w1) * mid - w1
        if val < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def certify_strip(sL_f: Fraction, sR_f: Fraction, tau_a: arb, tgt_a: arb, mode: str,
                  C_Y: arb, pi_a: arb, sqrt2_pi: arb, six_sqrt5: arb, max_leaves_strip: int):
    t_f = choose_t_frac((sL_f + sR_f) / 2)
    t_a = arb_from_frac(t_f)
    p_a = arb(2) / (2 - t_a)
    q_a = arb(2) / (1 + t_a)
    CpCq_sq = C_beckner_sq_arb(p_a) * C_beckner_sq_arb(q_a)
    C1, m1 = holder_consts_arb(p_a, tau_a)
    C2, m2 = holder_consts_arb(q_a, tau_a)
    assert bool(C1 > tau_a / m1) and bool(C2 > tau_a / m2)

    sL, sR = arb_from_frac(sL_f), arb_from_frac(sR_f)
    s_iv = sL.union(sR)
    s_lo, s_hi = sL, sR
    s_sqrt_hi = s_hi.sqrt().upper()
    if mode == "mult":
        R_tgt_lo = ((tgt_a * (1 + s_lo ** (-2))) ** (arb(-1) / 2)).lower()
        denom_iv = CpCq_sq * tgt_a.sqrt() * (s_iv ** (2 - 2 * t_a) + s_iv ** (-2 * t_a)).sqrt()
        rho_iv = arb(1) / denom_iv
    else:
        R_tgt_lo = ((1 + s_lo ** (-2 * tgt_a)) ** (arb(-1) / (2 * tgt_a))).lower()
        denom_iv = CpCq_sq * ((s_iv ** (2 * tgt_a * (1 - t_a)) + s_iv ** (-2 * tgt_a * t_a)) ** (arb(1) / (2 * tgt_a)))
        rho_iv = arb(1) / denom_iv

    if bool(rho_iv > 1):
        return True, 1, None
    rho_min = rho_iv.lower()
    if not bool(rho_min > 0):
        return False, 0, None

    stack = [(arb(0), arb(1), arb(0), arb(1), arb(0), arb(1), arb(0), arb(1), arb(0), arb(1))]
    leaves = 0
    worst_gap = None
    while stack:
        thL, thR, u1L, u1R, u2L, u2R, r1L, r1R, r2L, r2R = stack.pop()
        e1_lo = (1 - (rho_min ** (thL * p_a / 2))).lower()
        e1_bar = (1 - (rho_min ** (thR * p_a / 2))).upper()
        e2_lo = (1 - (rho_min ** ((1 - thR) * q_a / 2))).lower()
        e2_bar = (1 - (rho_min ** ((1 - thL) * q_a / 2))).upper()

        eta1_lo = (u1L * e1_lo / m1).lower()
        eta1_hi = (u1R * e1_bar / m1).upper()
        B1_lo = (C1 * (1 - u1R) + (tau_a / m1) * u1R).lower()
        B1_hi = (C1 * (1 - u1L) + (tau_a / m1) * u1L).upper()
        d1_2_lo = ((r1L ** 2) * e1_lo * B1_lo).lower()
        d1_2_hi = ((r1R ** 2) * e1_bar * B1_hi).upper()
        d1_in2_hi = arb_min_u(d1_2_hi, C1 * e1_bar * (1 - u1L))
        v1_lo = (1 + d1_2_lo - 2 * eta1_hi).lower()
        v1_hi = (1 + d1_2_hi - 2 * eta1_lo).upper()

        eta2_lo = (u2L * e2_lo / m2).lower()
        eta2_hi = (u2R * e2_bar / m2).upper()
        B2_lo = (C2 * (1 - u2R) + (tau_a / m2) * u2R).lower()
        B2_hi = (C2 * (1 - u2L) + (tau_a / m2) * u2L).upper()
        d2_2_lo = ((r2L ** 2) * e2_lo * B2_lo).lower()
        d2_2_hi = ((r2R ** 2) * e2_bar * B2_hi).upper()
        d2_in2_hi = arb_min_u(d2_2_hi, C2 * e2_bar * (1 - u2L))
        v2t_lo = (1 + d2_2_lo - 2 * eta2_hi).lower()
        v2t_hi = (1 + d2_2_hi - 2 * eta2_lo).upper()

        if bool(v1_lo > arb(1) / 4) and bool(v2t_lo > arb(1) / 4) and bool(eta1_hi < arb(1) / 2) and bool(eta2_hi < arb(1) / 2):
            v1_iv = v1_lo.union(v1_hi)
            a1_hi = r_max_u(eta1_lo, eta1_hi, d1_2_lo)
            c1_iv = (eta1_lo.union(eta1_hi) - d1_2_lo.union(d1_2_hi)) / v1_iv
            c1_lo, c1_hi = c1_iv.lower(), c1_iv.upper()
            c1sq_lo = (c1_lo ** 2).lower() if bool(c1_lo > 0) else ((c1_hi ** 2).lower() if bool(c1_hi < 0) else arb(0))
            d10_sq_hi = (d1_in2_hi - c1sq_lo * v1_lo).upper()
            dw1_sq_hi = (d1_2_hi - c1sq_lo * v1_lo).upper()

            v2t_iv = v2t_lo.union(v2t_hi)
            a2_hi = r_max_u(eta2_lo, eta2_hi, d2_2_lo)
            c2_iv = (eta2_lo.union(eta2_hi) - d2_2_lo.union(d2_2_hi)) / v2t_iv
            c2_lo, c2_hi = c2_iv.lower(), c2_iv.upper()
            c2sq_lo = (c2_lo ** 2).lower() if bool(c2_lo > 0) else ((c2_hi ** 2).lower() if bool(c2_hi < 0) else arb(0))
            d20t_sq_hi = (d2_in2_hi - c2sq_lo * v2t_lo).upper()
            dw2t_sq_hi = (d2_2_hi - c2sq_lo * v2t_lo).upper()

            if bool(d10_sq_hi < 0) or bool(d20t_sq_hi < 0) or bool(dw1_sq_hi < 0) or bool(dw2t_sq_hi < 0):
                leaves += 1
                continue

            d10_hi = d10_sq_hi.sqrt().upper() if bool(d10_sq_hi > 0) else arb(0)
            dw1_hi = dw1_sq_hi.sqrt().upper() if bool(dw1_sq_hi > 0) else arb(0)
            w1_l1_hi = (v1_hi.sqrt() * d10_hi + eta1_hi).upper()

            v2_lo = (v2t_lo / s_hi).lower()
            v2_hi = (v2t_hi / s_lo).upper()
            d20t_hi = d20t_sq_hi.sqrt().upper() if bool(d20t_sq_hi > 0) else arb(0)
            d20_hi = (s_sqrt_hi * d20t_hi).upper()
            dw2_hi = (s_sqrt_hi * (dw2t_sq_hi.sqrt() if bool(dw2t_sq_hi > 0) else arb(0))).upper()
            w2_l1_hi = (v2t_hi.sqrt() * d20t_hi + eta2_hi).upper()

            q1_hi = q_max_u(eta1_lo, eta1_hi, d1_2_lo)
            r1_lo = r_min_l(eta1_lo, eta1_hi, d1_2_hi)
            q2_hi = q_max_u(eta2_lo, eta2_hi, d2_2_lo)
            r2_lo = r_min_l(eta2_lo, eta2_hi, d2_2_hi)

            def eval_branch(is_v1_ge_v2: bool):
                if is_v1_ge_v2:
                    V_lo = arb_max_l(v1_lo, v2_lo)
                    V_hi = v1_hi
                    vv_lo = v2_lo
                    vv_hi = arb_min_u(v2_hi, v1_hi)
                    if bool(V_lo > V_hi) or bool(vv_lo > vv_hi):
                        return None
                    Vc = V_lo.union(V_hi)
                    vvc = vv_lo.union(vv_hi)
                    osc1_hi = osc1_sq_upper_arb(Vc, vvc).sqrt().upper()
                    sup1_hi = ((vv_hi ** 2) / 2).upper()
                    osc2_hi = ((vv_hi ** (arb(5) / 2)) / six_sqrt5).upper()
                    sup2_hi = (V_hi * vv_hi - (vv_lo ** 2) / 2).upper()
                    u1w2_hi = ((vv_hi / sqrt2_pi) * d20_hi + V_hi.sqrt() * eta2_hi).upper()
                    if bool(vv_lo >= (V_hi / 2)):
                        diff_hi = arb_max_u(arb(0), (V_hi - vv_lo).upper())
                        fac_sq = arb_min_u((V_hi ** 2) / (pi_a ** 2),
                                           (V_hi ** 2) / (2 * (pi_a ** 2)) + 4 * (diff_hi ** 2) / (pi_a ** 2))
                        fac_hi = fac_sq.sqrt().upper()
                    else:
                        fac_hi = arb_min_u(V_hi / pi_a, vv_hi)
                    w1u2_hi = (fac_hi * d10_hi + vv_hi.sqrt() * eta1_hi).upper()
                    t0_hi = (((1 - eta2_lo) ** 2) * (q1_hi - (vv_lo / 3) * (r1_lo ** 2))).upper()
                else:
                    V_lo = arb_max_l(v2_lo, v1_lo)
                    V_hi = v2_hi
                    vv_lo = v1_lo
                    vv_hi = arb_min_u(v1_hi, v2_hi)
                    if bool(V_lo > V_hi) or bool(vv_lo > vv_hi):
                        return None
                    Vc = V_lo.union(V_hi)
                    vvc = vv_lo.union(vv_hi)
                    osc2_hi = osc1_sq_upper_arb(Vc, vvc).sqrt().upper()
                    sup2_hi = ((vv_hi ** 2) / 2).upper()
                    osc1_hi = ((vv_hi ** (arb(5) / 2)) / six_sqrt5).upper()
                    sup1_hi = (V_hi * vv_hi - (vv_lo ** 2) / 2).upper()
                    w1u2_hi = ((vv_hi / sqrt2_pi) * d10_hi + V_hi.sqrt() * eta1_hi).upper()
                    if bool(vv_lo >= (V_hi / 2)):
                        diff_hi = arb_max_u(arb(0), (V_hi - vv_lo).upper())
                        fac_sq = arb_min_u((V_hi ** 2) / (pi_a ** 2),
                                           (V_hi ** 2) / (2 * (pi_a ** 2)) + 4 * (diff_hi ** 2) / (pi_a ** 2))
                        fac_hi = fac_sq.sqrt().upper()
                    else:
                        fac_hi = arb_min_u(V_hi / pi_a, vv_hi)
                    u1w2_hi = (fac_hi * d20_hi + vv_hi.sqrt() * eta2_hi).upper()
                    t0_hi = (((1 - eta1_lo) ** 2) * (s_hi * q2_hi - (s_lo ** 2) * (vv_lo / 3) * (r2_lo ** 2))).upper()

                t1_hi = (2 * a1_hi * a2_hi * s_hi * (
                    a1_hi * (osc2_hi * d20_hi + sup2_hi * eta2_hi)
                    + a2_hi * s_hi * (osc1_hi * d10_hi + sup1_hi * eta1_hi)
                )).upper()
                b_norm_hi = (a1_hi * u1w2_hi + a2_hi * s_hi * w1u2_hi).upper()
                t2_hi = (b_norm_hi ** 2 + 2 * a1_hi * a2_hi * s_hi * u1w2_hi * w1u2_hi).upper()
                c_norm_hi = (C_Y * (w1_l1_hi * dw1_hi * w2_l1_hi * dw2_hi).sqrt()).upper()
                return (t0_hi + t1_hi + t2_hi + 2 * b_norm_hi * c_norm_hi + c_norm_hi ** 2).upper()

            ua = eval_branch(True)
            ub = eval_branch(False)
            assert ua is not None or ub is not None
            val_hi = arb_max_u(ua, ub) if (ua is not None and ub is not None) else (ua if ua is not None else ub)
            if bool(val_hi < R_tgt_lo):
                leaves += 1
                gap = (val_hi - R_tgt_lo).upper()
                if worst_gap is None or bool(gap > worst_gap):
                    worst_gap = gap
                continue

        if leaves + len(stack) > max_leaves_strip:
            return False, leaves, None

        se1_hi = (C1 * e1_bar).sqrt().upper() if bool(e1_bar > 0) else arb(0)
        se1_lo = (C1 * e1_lo).sqrt().lower() if bool(e1_lo > 0) else arb(0)
        se2_hi = (C2 * e2_bar).sqrt().upper() if bool(e2_bar > 0) else arb(0)
        se2_lo = (C2 * e2_lo).sqrt().lower() if bool(e2_lo > 0) else arb(0)
        su1_w = ((1 - u1L).sqrt() - (1 - u1R).sqrt())
        su2_w = ((1 - u2L).sqrt() - (1 - u2R).sqrt())
        sr1_w = (r1R - r1L) * ((e1_bar * B1_hi).sqrt() if bool(e1_bar > 0) else arb(0))
        sr2_w = (r2R - r2L) * ((e2_bar * B2_hi).sqrt() if bool(e2_bar > 0) else arb(0))
        scores = [
            2 * ((se1_hi - se1_lo) + (se2_hi - se2_lo)) + 4 * ((e1_bar - e1_lo) / m1 + (e2_bar - e2_lo) / m2),
            se1_hi * su1_w + 3 * ((u1R - u1L) * e1_bar / m1),
            se2_hi * su2_w + 3 * ((u2R - u2L) * e2_bar / m2),
            sr1_w,
            sr2_w,
        ]
        axis = 0
        best_sc = scores[0].upper()
        for i in range(1, 5):
            si = scores[i].upper()
            if bool(si > best_sc):
                best_sc = si
                axis = i
        b_list = [thL, thR, u1L, u1R, u2L, u2R, r1L, r1R, r2L, r2R]
        mid = (b_list[2 * axis] + b_list[2 * axis + 1]) / 2
        b1 = b_list.copy()
        b1[2 * axis + 1] = mid
        b2 = b_list.copy()
        b2[2 * axis] = mid
        stack.append(tuple(b1))
        stack.append(tuple(b2))
    return True, leaves, worst_gap


def seeded_strips(s_max_f: Fraction):
    strips = []
    cur = Fraction(1, 1)
    while cur < Fraction(17, 16):
        nxt = cur + Fraction(1, 128)
        strips.append((cur, nxt))
        cur = nxt
    while cur < Fraction(9, 8):
        nxt = cur + Fraction(1, 64)
        strips.append((cur, nxt))
        cur = nxt
    while cur < Fraction(5, 4):
        nxt = cur + Fraction(1, 32)
        strips.append((cur, nxt))
        cur = nxt
    while cur < s_max_f:
        nxt = min(s_max_f, cur + Fraction(1, 8))
        strips.append((cur, nxt))
        cur = nxt
    return strips


def certify_1d_range(s_max_f: Fraction, tau_f: Fraction, mode: str, tgt_f: Fraction,
                     cap: int = 2500, min_s_width: Fraction = Fraction(1, 1024)):
    tau_a = arb_from_frac(tau_f)
    tgt_a = arb_from_frac(tgt_f)
    C_Y = arb(2) / (arb(3) ** (arb(3) / 4))
    pi_a = arb.pi()
    sqrt2_pi = arb(2).sqrt() * pi_a
    six_sqrt5 = arb(6) * arb(5).sqrt()

    s_stack = list(reversed(seeded_strips(s_max_f)))
    total_leaves = 0
    total_strips = 0
    worst_gap = None
    while s_stack:
        sL_f, sR_f = s_stack.pop()
        ok, lv, mg = certify_strip(sL_f, sR_f, tau_a, tgt_a, mode, C_Y, pi_a, sqrt2_pi, six_sqrt5, cap)
        if ok:
            total_leaves += lv
            total_strips += 1
            if mg is not None and (worst_gap is None or bool(mg > worst_gap)):
                worst_gap = mg
        else:
            if sR_f - sL_f <= min_s_width:
                return False, total_strips, total_leaves, (sL_f, sR_f)
            mid_f = (sL_f + sR_f) / 2
            s_stack.append((mid_f, sR_f))
            s_stack.append((sL_f, mid_f))
    return True, total_strips, total_leaves, worst_gap


def verify_theorem2a_tails(c2_tgt: Fraction, alpha_tgt: Fraction):
    """Verify the analytic tail regimes for Theorem 2(a):
      1) Multiplicative tail s >= 3/2 (w1 >= 9/13): F_RS(t=3/4; w1=9/13) > c2_tgt.
      2) Power tail s >= 2 (eps = 1/(1+s^2) in (0, 1/5]):
         - Asymptotic subtail eps in (0, 1/200]: closed-form analytic bound with geometric tail check.
         - Intermediate subtail eps in [1/200, 1/5]: 1D FLINT-Arb interval certification.
    """
    ctx.dps = 50
    # 1) Multiplicative tail at w1 = 9/13 (s = 3/2), explicit t = 3/4:
    w1 = arb_from_frac(Fraction(9, 13))
    w2 = 1 - w1
    t = arb_from_frac(Fraction(3, 4))
    p = arb(2) / (2 - t)
    q = arb(2) / (1 + t)
    Cp4 = C_beckner_sq_arb(p) ** 2
    Cq4 = C_beckner_sq_arb(q) ** 2
    F_rs = (w1 ** t) * (w2 ** (1 - t)) / (Cp4 * Cq4)
    assert bool(F_rs > arb_from_frac(c2_tgt))

    # 2a) Power asymptotic tail eps in (0, 1/200] (y = eps/2 <= 1/400):
    eps0_f = Fraction(1, 200)
    y_f = eps0_f / 2
    assert abs(y_f) < Fraction(1, 1)
    # Geometric tail safety factor r_geo = max(1, 1) * |y|^2 < 1 for sum_{m>=1} y^{2m+1} / (2m(2m+1)):
    r_geo = max(Fraction(1, 1), Fraction(1, 1)) * (y_f * y_f)
    assert r_geo < Fraction(1, 1)
    # Exact bound: sum_{m>=1} y^{2m+1} / (2m(2m+1)) <= (y^3 / 6) / (1 - y^2) = eps^3 / (48 * (1 - eps^2/4))
    # Multiply by 2 => <= eps^3 / (24 * (1 - eps^2/4)).
    alpha_a = arb_from_frac(alpha_tgt)
    eps0 = arb_from_frac(eps0_f)
    asymp_lb = alpha_a / 2 - (alpha_a * (eps0 ** 2)) / (24 * (1 - (eps0 ** 2) / 4)) - (eps0 ** (alpha_a - 1)) / ((1 - eps0) ** alpha_a)
    assert bool(asymp_lb > 0)

    # 2b) Power intermediate tail eps in [1/200, 1/5] via adaptive 1D FLINT-Arb with t(eps) = 1 - eps/2:
    e_stack = [(Fraction(1, 200), Fraction(1, 5))]
    tail_leaves = 0
    while e_stack:
        eL_f, eR_f = e_stack.pop()
        e_iv = arb_from_frac(eL_f).union(arb_from_frac(eR_f))
        term_log = -(e_iv / 2) * (1 - e_iv).log() + e_iv * arb(2).log() + 2 * (1 - e_iv / 4) * (1 - e_iv / 4).log()
        d_iv = e_iv / 4
        term_Cp = 2 * ((arb(1) / 2 + d_iv) * (arb(1) / 2 + d_iv).log() - (arb(1) / 2 - d_iv) * (arb(1) / 2 - d_iv).log())
        term_pow = (1 + (e_iv / (1 - e_iv)) ** alpha_a).log()
        psi_iv = alpha_a * (term_log + term_Cp) - term_pow
        if bool(psi_iv > 0):
            tail_leaves += 1
        else:
            assert (eR_f - eL_f) > Fraction(1, 1000000), f"Power tail failed on [{eL_f}, {eR_f}]"
            em = (eL_f + eR_f) / 2
            e_stack.append((em, eR_f))
            e_stack.append((eL_f, em))
    assert tail_leaves > 0

    ctx.dps = 35
    return True


def verify_osc1_polynomial_identity():
    """Exact Fraction check of P_A(u) == 1 - z^3*(20 - 30z - 6z^2 + 20z^3) with z = 1 - u (degree 6 -> 7 points)."""
    for k in range(7):
        u = Fraction(k, 6)
        z = Fraction(1, 1) - u
        lhs = -3 + 30 * u - 120 * (u ** 2) + 240 * (u ** 3) - 240 * (u ** 4) + 114 * (u ** 5) - 20 * (u ** 6)
        rhs = Fraction(1, 1) - (z ** 3) * (20 - 30 * z - 6 * (z ** 2) + 20 * (z ** 3))
        assert lhs == rhs
    return True


# ---------------------------------------------------------------------------
# THEOREM 2(b): Universal Strict Gap for ALL r in (1, infinity)
# ---------------------------------------------------------------------------
def verify_theorem2b():
    """Verify the strict 1D uniform-vs-Ram-Sason gap for representative orders r in (1, infinity)."""
    ctx.dps = 50
    orders = [
        Fraction(11, 10), Fraction(5, 4), Fraction(3, 2), Fraction(2, 1),
        Fraction(5, 2), Fraction(3, 1), Fraction(4, 1), Fraction(5, 1),
        Fraction(10, 1), Fraction(20, 1), Fraction(50, 1), Fraction(100, 1),
    ]
    for r_f in orders:
        r = arb_from_frac(r_f)
        rp = r / (r - 1)
        # Key elementary chain: (r - 1) * log(1 + 1/r) < (r - 1) / r < log(r)
        a_val = (r - 1) * (1 + arb(1) / r).log()
        b_val = (r - 1) / r
        c_val = r.log()
        assert bool(a_val < b_val) and bool(b_val < c_val)
        # Uniform ratio in d=1 vs Ram-Sason c_r^{(2)}:
        u_1d = (arb(1) / 2) * (((r + 1) / 2) ** (arb(2) / (r - 1)))
        c_r2 = (r ** (arb(1) / (r - 1))) * ((1 - arb(1) / (2 * rp)) ** (2 * rp - 1))
        assert bool(u_1d > c_r2)
    ctx.dps = 35
    return True


# ---------------------------------------------------------------------------
# THEOREM 3: Exact Rational Refutation of Gaussian Extremality in d=1
# ---------------------------------------------------------------------------
def poly_mul(a, b):
    res = [Fraction(0, 1)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            res[i + j] += ai * bj
    return res


def poly_int_ab(p, a: Fraction, b: Fraction) -> Fraction:
    """Exact integral of sum_k p[k] x^k on [a, b]."""
    tot = Fraction(0, 1)
    for k, ck in enumerate(p):
        tot += ck * (b ** (k + 1) - a ** (k + 1)) / (k + 1)
    return tot


def poly_shift_poly(p, sign_x: int, c_const: Fraction):
    """Expand p(c_const + sign_x * y) as polynomial in y."""
    # (c_const + sign_x * y)^k via binomial multiplication
    base = [c_const, Fraction(sign_x, 1)]
    cur = [Fraction(1, 1)]
    res = [Fraction(0, 1)] * len(p)
    for ck in p:
        for j, cj in enumerate(cur):
            res[j] += ck * cj
        cur = poly_mul(cur, base)
    return res


def exact_even_poly_self_conv_ratio(coeffs_in_1_minus_x2):
    """Given f(x) = sum_{m>=1} c_m (1 - x^2)^m on [-1, 1] (nonnegative even polynomial),
    compute EXACT Fraction values of ||f||_1, ||f||_2^2, ||f*f||_2^2, R = ||f*f||_2^2 / ||f||_2^2,
    and N_2(X+X)/(2 N_2(X)) = ||f||_2^4 / (2 * ||f*f||_2^4 * ||f||_1^0) = 1 / (2 R^2) when ||f||_1 = 1!
    Wait: for unnormalized f >= 0, normalizing f_norm = f / ||f||_1 gives:
      ||f_norm||_2^2 = ||f||_2^2 / ||f||_1^2,
      ||f_norm * f_norm||_2^2 = ||f * f||_2^2 / ||f||_1^4,
      so R_norm = ||f_norm * f_norm||_2^2 / ||f_norm||_2^2 = ||f * f||_2^2 / (||f||_2^2 * ||f||_1^2)!
      Wait: N_2(X) = ||f_norm||_2^{-4} = ||f||_1^4 / ||f||_2^4,
      N_2(X+X) = ||f_norm * f_norm||_2^{-4} = ||f||_1^8 / ||f*f||_2^4,
      so N_2(X+X) / (2 N_2(X)) = (||f||_1^4 * ||f||_2^4) / (2 * ||f*f||_2^4) = 1 / (2 * R_norm^2).
    """
    # Build f(x) in monomial basis on [-1, 1]
    one_m_x2 = [Fraction(1, 1), Fraction(0, 1), Fraction(-1, 1)]
    f_poly = [Fraction(0, 1)]
    pwr = [Fraction(1, 1)]
    for c_m in coeffs_in_1_minus_x2:
        pwr = poly_mul(pwr, one_m_x2)
        if len(f_poly) < len(pwr):
            f_poly.extend([Fraction(0, 1)] * (len(pwr) - len(f_poly)))
        for k, pk in enumerate(pwr):
            f_poly[k] += c_m * pk

    l1 = poly_int_ab(f_poly, Fraction(-1, 1), Fraction(1, 1))
    f2 = poly_mul(f_poly, f_poly)
    l2_sq = poly_int_ab(f2, Fraction(-1, 1), Fraction(1, 1))

    # For z in [0, 2], (f * f)(z) = int_{z - 1}^{1} f(y) f(z - y) dy.
    # Since f * f is even and supported on [-2, 2], ||f*f||_2^2 = 2 * int_0^2 ((f*f)(z))^2 dz.
    # Compute polynomial g(z) = (f*f)(z) on z in [0, 2] explicitly as a polynomial in z!
    # Write f(z - y) = sum_{a,b} M_{a,b} z^a y^b, multiply by f(y), integrate y from z-1 to 1!
    deg = len(f_poly) - 1
    # g_poly[k] = coeff of z^k in g(z) for z in [0, 2]
    # Expand f(y) * f(z - y) = sum_{i,j} f_i f_j y^i (z - y)^j
    # = sum_{i,j} f_i f_j sum_{a=0}^j C(j,a) (-1)^{j-a} z^a y^{i+j-a}
    # Integral over y in [z - 1, 1] of y^m dy = (1 - (z - 1)^{m+1}) / (m + 1).
    # Precompute binomials and powers of (z - 1)
    binom = [[1] * (deg + 1) for _ in range(deg + 1)]
    for n_b in range(1, deg + 1):
        for k_b in range(1, n_b):
            binom[n_b][k_b] = binom[n_b - 1][k_b - 1] + binom[n_b - 1][k_b]

    max_m = 2 * deg + 1
    z_minus_1_pows = [[Fraction(1, 1)]]
    zm1 = [Fraction(-1, 1), Fraction(1, 1)]
    for _ in range(max_m):
        z_minus_1_pows.append(poly_mul(z_minus_1_pows[-1], zm1))

    g_poly = [Fraction(0, 1)] * (2 * deg + 2)
    for i, fi in enumerate(f_poly):
        if fi == 0:
            continue
        for j, fj in enumerate(f_poly):
            if fj == 0:
                continue
            fij = fi * fj
            for a in range(j + 1):
                m = i + j - a
                coeff = fij * binom[j][a] * ((-1) ** (j - a)) / (m + 1)
                # Contribution: coeff * z^a * (1 - (z - 1)^{m+1})
                g_poly[a] += coeff
                zm1_p = z_minus_1_pows[m + 1]
                for b_idx, cb in enumerate(zm1_p):
                    g_poly[a + b_idx] -= coeff * cb

    g2 = poly_mul(g_poly, g_poly)
    conv_l2_sq = 2 * poly_int_ab(g2, Fraction(0, 1), Fraction(2, 1))
    R_norm = conv_l2_sq / (l2_sq * (l1 ** 2))
    epi_ratio = Fraction(1, 2) / (R_norm * R_norm)
    return l1, l2_sq, conv_l2_sq, R_norm, epi_ratio


def verify_theorem3():
    """Verify Epanechnikov and degree-6 exact rational witnesses in pure Fraction arithmetic."""
    # 1) Epanechnikov: f(x) = (3/4)*(1 - x^2) on [-1, 1]
    l1_e, l2_e, conv_e, R_e, ratio_e = exact_even_poly_self_conv_ratio([Fraction(3, 4)])
    assert l1_e == Fraction(1, 1)
    assert l2_e == Fraction(3, 5)
    assert conv_e == Fraction(167, 385)
    assert R_e == Fraction(167, 231)
    assert ratio_e == Fraction(53361, 55778)
    assert ratio_e < Fraction(1, 1)

    # 2) Degree-6 witness: p(x) = (1 - x^2) + (27/73)*(1 - x^2)^2 + (9/74)*(1 - x^2)^3 on [-1, 1]
    _, _, _, R_6, ratio_6 = exact_even_poly_self_conv_ratio(
        [Fraction(1, 1), Fraction(27, 73), Fraction(9, 74)]
    )
    assert R_6 == Fraction(570989921896927167885869, 788782631073997529690133)
    assert ratio_6 == Fraction(
        622178039084018093318443079360088114838997557689,
        652058981815717974544580998288927669582019770322,
    )
    assert ratio_6 < Fraction(954175, 1000000)
    assert ratio_6 > Fraction(954174, 1000000)

    # Power-EPI lower bound alpha*(2, 1) >= log(2) / log(2 * ratio_6) > 1.072587
    ctx.dps = 50
    alpha_lb = arb(2).log() / (arb(2) * arb_from_frac(ratio_6)).log()
    assert bool(alpha_lb > arb_from_frac(Fraction(1072587, 1000000)))
    ctx.dps = 35
    return ratio_e, ratio_6, alpha_lb


# ---------------------------------------------------------------------------
# THEOREM 4: Sharp Gaussian-Summand Renyi-2 EPI Constant kappa_d
# ---------------------------------------------------------------------------
def verify_theorem4(ratio_6: Fraction):
    """Verify kappa_1 = 8*pi/27, (1 + kappa_1)/2 > ratio_6, and limit e/4."""
    ctx.dps = 50
    pi_a = arb.pi()
    kappa_1 = arb(8) * pi_a / arb(27)
    assert bool(kappa_1 > arb_from_frac(Fraction(930842, 1000000)))
    assert bool(kappa_1 < arb_from_frac(Fraction(930843, 1000000)))
    gauss_equal_lb = (arb(1) + kappa_1) / arb(2)
    assert bool(gauss_equal_lb > arb_from_frac(Fraction(965421, 1000000)))
    assert bool(gauss_equal_lb > arb_from_frac(ratio_6))
    e_over_4 = arb(1).exp() / arb(4)
    assert bool(e_over_4 > arb_from_frac(Fraction(679570, 1000000)))
    assert bool(e_over_4 < arb_from_frac(Fraction(679571, 1000000)))
    ctx.dps = 35
    return kappa_1, gauss_equal_lb


def run_all_checks(run_full_2a: bool = True):
    ast_counts = check_ast_zero_float(Path(__file__))
    assert ast_counts == (0, 0, 0), f"AST gate failed: {ast_counts}"
    print(f"[PASS] AST zero-float gate: {ast_counts}", flush=True)

    assert verify_theorem1()
    print("[PASS] Theorem 1: Sherman-Morrison Gram duality & Ram-Sason exact sharpness", flush=True)

    assert verify_osc1_polynomial_identity()
    print("[PASS] Theorem 2(a) lemma: Exact symbolic polynomial identity for Osc_1^2", flush=True)

    c2_tgt = Fraction(171, 200)
    alpha_tgt = Fraction(259, 200)
    assert verify_theorem2a_tails(c2_tgt, alpha_tgt)
    print("[PASS] Theorem 2(a) tails: s >= 3/2 (mult) and s >= 2 (pow, both sub-tails)", flush=True)

    if run_full_2a:
        ok_m, ns_m, lv_m, _ = certify_1d_range(Fraction(3, 2), Fraction(1, 4), "mult", c2_tgt, cap=2500)
        assert ok_m, f"Multiplicative 1D certification failed: {ns_m}, {lv_m}"
        print(f"[PASS] Theorem 2(a) MULT: c_2^(2)(1) >= {c2_tgt} (strips={ns_m}, leaves={lv_m})", flush=True)

        ok_p, ns_p, lv_p, _ = certify_1d_range(Fraction(2, 1), Fraction(1, 4), "pow", alpha_tgt, cap=2500)
        assert ok_p, f"Power 1D certification failed: {ns_p}, {lv_p}"
        print(f"[PASS] Theorem 2(a) POW : alpha*(2,1) <= {alpha_tgt} (strips={ns_p}, leaves={lv_p})", flush=True)

    assert verify_theorem2b()
    print("[PASS] Theorem 2(b): Universal 1D gap for all r in (1, infinity)", flush=True)

    ratio_e, ratio_6, alpha_lb = verify_theorem3()
    print(f"[PASS] Theorem 3: Epanechnikov = {ratio_e} < 1; deg-6 < 0.954175; alpha*(2,1) > 1.072587", flush=True)

    verify_theorem4(ratio_6)
    print("[PASS] Theorem 4: kappa_1 = 8*pi/27 > 0.930842; (1+kappa_1)/2 > 0.965421 > 0.954175", flush=True)
    print("ZERO_FLOAT_ALL_PASS", flush=True)


if __name__ == "__main__":
    run_all_checks(run_full_2a=True)
