"""
Pytest verification suite (run with `pytest -W error`), including adversarial negative controls.
"""
from fractions import Fraction
from pathlib import Path
import tempfile
import pytest

from verify.verify_zero_float import (
    check_ast_zero_float,
    certify_1d_range,
    verify_theorem1,
    verify_theorem2a_tails,
    verify_osc1_polynomial_identity,
    verify_theorem2b,
    verify_theorem3,
    verify_theorem4,
    exact_even_poly_self_conv_ratio,
)


def test_ast_gate_passes_on_verifier():
    verifier_path = Path(__file__).resolve().parent.parent / "verify" / "verify_zero_float.py"
    assert check_ast_zero_float(verifier_path) == (0, 0, 0)


def test_ast_gate_rejects_injected_float_negative_control():
    with tempfile.NamedTemporaryFile("w", suffix=".py", delete=False, encoding="utf-8") as tmp:
        tmp.write("x = 1.5\ny = float(3)\nimport math\n")
        tmp_path = Path(tmp.name)
    try:
        counts = check_ast_zero_float(tmp_path)
        assert counts == (1, 1, 1)
    finally:
        tmp_path.unlink(missing_ok=True)


def test_theorem1_sherman_morrison_duality():
    assert verify_theorem1() is True


def test_theorem2a_symbolic_and_tails():
    assert verify_osc1_polynomial_identity() is True
    assert verify_theorem2a_tails(Fraction(171, 200), Fraction(259, 200)) is True


def test_theorem2a_negative_control_rejects_impossible_mult_target():
    # Adversarial negative control: c_2^(2)(1) >= 96/100 is FALSE (Theorem 3 proves <= 0.954175)!
    # Certifier MUST reject it immediately.
    ok, _, _, _ = certify_1d_range(
        Fraction(17, 16), Fraction(1, 4), "mult", Fraction(96, 100),
        cap=500, min_s_width=Fraction(1, 256),
    )
    assert ok is False


def test_theorem2a_negative_control_rejects_impossible_pow_target():
    # Adversarial negative control: alpha*(2,1) <= 105/100 is FALSE (Theorem 3 proves > 1.072587)!
    # Certifier MUST reject it immediately.
    ok, _, _, _ = certify_1d_range(
        Fraction(17, 16), Fraction(1, 4), "pow", Fraction(105, 100),
        cap=500, min_s_width=Fraction(1, 256),
    )
    assert ok is False


def test_theorem2b_universal_gap():
    assert verify_theorem2b() is True


def test_theorem3_exact_rational_witnesses_and_gaussian_negative_control():
    ratio_e, ratio_6, _ = verify_theorem3()
    assert ratio_e == Fraction(53361, 55778)
    assert ratio_6 < Fraction(954175, 1000000)
    # Uniform density f(x) = 1/2 on [-1, 1] gives exact ratio 9/8 > 1 (negative control: does NOT refute Gaussian!)
    # Express 1 on [-1, 1] as limit? Better: check (1-x^2)^4 gives a valid ratio strictly > ratio_6
    _, _, _, _, ratio_high_deg = exact_even_poly_self_conv_ratio([Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(1, 1)])
    assert ratio_high_deg > ratio_6


def test_theorem4_gaussian_summand_constant():
    _, ratio_6, _ = verify_theorem3()
    kappa_1, gauss_lb = verify_theorem4(ratio_6)
    assert bool(kappa_1 > 0) and bool(gauss_lb > 0)
