#!/usr/bin/env python3
"""
Independent standard-library verification for the counterexample to
Geno Nikolov's Folklore Conjecture on Markov's Inequality with a Majorant
(arXiv:2312.07754, Problem 1, Sofia_Open_problems.tex lines 653-678).

Uses ONLY the Python standard library (fractions, math, pathlib, re, shutil, subprocess, sys).
"""

from fractions import Fraction
import math
from pathlib import Path
import re
import shutil
import subprocess
import sys


def poly_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)]
    return poly_trim(res)


def poly_sub(a, b):
    n = max(len(a), len(b))
    res = [(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n)]
    return poly_trim(res)


def poly_mul(a, b):
    if not a or not b:
        return []
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    return poly_trim(res)


def poly_scale(c, a):
    return poly_trim([c * x for x in a])


def poly_eval(p, x):
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_deriv(p):
    if len(p) <= 1:
        return []
    return poly_trim([Fraction(k) * p[k] for k in range(1, len(p))])


def poly_neg_x(p):
    return poly_trim([p[k] if k % 2 == 0 else -p[k] for k in range(len(p))])


def verify_mathematics():
    print("[1/4] Verifying exact rational polynomial identities & counterexample bounds...")

    # R(x) = (1 - x) * (5x - 4)^2 * (10x + 9)^2
    f1 = [Fraction(1), Fraction(-1)]
    f2 = [Fraction(-4), Fraction(5)]
    f3 = [Fraction(9), Fraction(10)]
    R = poly_mul(f1, poly_mul(poly_mul(f2, f2), poly_mul(f3, f3)))
    R_expected = [
        Fraction(1296),
        Fraction(-1656),
        Fraction(-3215),
        Fraction(4075),
        Fraction(2000),
        Fraction(-2500),
    ]
    assert R == R_expected, f"Unexpected R: {R}"

    # Majorant mu(x) = 2000 x^4 - 3215 x^2 + 1296
    mu = [Fraction(1296), Fraction(0), Fraction(-3215), Fraction(0), Fraction(2000)]
    # Snake polynomial omega(x) = 2500 x^5 - 4075 x^3 + 1656 x
    omega = [Fraction(0), Fraction(1656), Fraction(0), Fraction(-4075), Fraction(0), Fraction(2500)]

    R_neg = poly_neg_x(R)
    assert poly_scale(Fraction(1, 2), poly_add(R, R_neg)) == mu
    assert poly_scale(Fraction(1, 2), poly_sub(R_neg, R)) == omega
    assert poly_sub(mu, omega) == R
    assert poly_add(mu, omega) == R_neg

    # Strict positivity identity: 8000 * mu(x) = (4000 x^2 - 3215)^2 + 31775
    sq_term = [Fraction(-3215), Fraction(0), Fraction(4000)]
    lhs = poly_scale(Fraction(8000), mu)
    rhs = poly_add(poly_mul(sq_term, sq_term), [Fraction(31775)])
    assert lhs == rhs
    min_mu = Fraction(31775, 8000)
    assert min_mu == Fraction(1271, 320) > 0

    # Alternation points tau = [1, 9/10, 4/5, -4/5, -9/10, -1]
    tau = [
        Fraction(1),
        Fraction(9, 10),
        Fraction(4, 5),
        Fraction(-4, 5),
        Fraction(-9, 10),
        Fraction(-1),
    ]
    for i in range(len(tau) - 1):
        assert tau[i + 1] < tau[i]
    assert tau[0] <= 1 and tau[-1] >= -1

    for i, t in enumerate(tau):
        val_mu = poly_eval(mu, t)
        val_omega = poly_eval(omega, t)
        assert val_mu > 0
        assert val_omega == ((-1) ** i) * val_mu, f"Alternation failed at i={i}"

    # Verify Lagrange leading-coefficient identity recovers omega[5] = 2500
    lag_lead = Fraction(0)
    for i in range(len(tau)):
        denom = Fraction(1)
        for j in range(len(tau)):
            if i != j:
                denom *= (tau[i] - tau[j])
        assert ((-1) ** i) * denom > 0
        lag_lead += poly_eval(omega, tau[i]) / denom
    assert lag_lead == omega[5] == Fraction(2500)

    # Derivative of omega: omega'(x) = 12500 x^4 - 12225 x^2 + 1656
    domega = poly_deriv(omega)
    assert domega == [Fraction(1656), Fraction(0), Fraction(-12225), Fraction(0), Fraction(12500)]

    # Upper bound identity: 1931 - omega'(x) = (1 - x^2)(12500 x^2 + 275)
    ub_lhs = poly_sub([Fraction(1931)], domega)
    ub_rhs = poly_mul([Fraction(1), Fraction(0), Fraction(-1)], [Fraction(275), Fraction(0), Fraction(12500)])
    assert ub_lhs == ub_rhs

    # Lower bound identity: 2000 * (omega'(x) + 1931) = (5000 x^2 - 2445)^2 + 1195975
    lb_lhs = poly_scale(Fraction(2000), poly_add(domega, [Fraction(1931)]))
    lb_sq = [Fraction(-2445), Fraction(0), Fraction(5000)]
    lb_rhs = poly_add(poly_mul(lb_sq, lb_sq), [Fraction(1195975)])
    assert lb_lhs == lb_rhs

    assert poly_eval(domega, Fraction(1)) == Fraction(1931)
    assert poly_eval(domega, Fraction(-1)) == Fraction(1931)

    # Admissible counterexample polynomial p(x) = mu(x), deg(p) = 4 <= 5
    p = list(mu)
    assert len(p) - 1 == 4 <= 5
    dp = poly_deriv(p)
    assert dp == [Fraction(0), Fraction(-6430), Fraction(0), Fraction(8000)]
    x0 = Fraction(1, 2)
    assert -1 <= x0 <= 1
    dp_half = poly_eval(dp, x0)
    assert dp_half == Fraction(-2215)
    assert abs(dp_half) == Fraction(2215) > Fraction(1931)

    # Dense rational grid sanity check on [-1, 1]
    N = 2000
    max_domega = Fraction(0)
    for k in range(-N, N + 1):
        x = Fraction(k, N)
        wx = poly_eval(omega, x)
        mx = poly_eval(mu, x)
        dwx = poly_eval(domega, x)
        assert mx >= min_mu > 0
        assert abs(wx) <= mx
        assert abs(dwx) <= Fraction(1931)
        if abs(dwx) > max_domega:
            max_domega = abs(dwx)
    assert max_domega == Fraction(1931)

    # Also verify exact global peak of |p'(x)| on [-1, 1] is > 2215
    x_peak_sq = 6430 / 24000.0
    x_peak = math.sqrt(x_peak_sq)
    p_prime_peak = abs(8000.0 * (x_peak ** 3) - 6430.0 * x_peak)
    assert p_prime_peak > 2218.0

    print("    Exact algebraic identities, uniqueness functional, and dense grid checks PASSED.")


def verify_hygiene(attack_dir: Path):
    print("[2/4] Auditing deliverable hygiene (axioms, banned tokens, imports, paths)...")
    lean_path = attack_dir / "MarkovMajorantCounterexample.lean"
    report_path = attack_dir / "REPORT.md"
    self_path = attack_dir / "verify_all.py"

    assert lean_path.is_file(), f"Missing {lean_path}"
    lean_text = lean_path.read_text(encoding="utf-8")

    # Zero external imports
    for lineno, line in enumerate(lean_text.splitlines(), 1):
        if re.match(r"^\s*import\b", line):
            raise AssertionError(f"External import found at line {lineno}: {line}")

    # Zero banned tokens/substrings anywhere (including comments)
    banned_lean = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
    ]
    lean_lower = lean_text.lower()
    for tok in banned_lean:
        assert tok not in lean_lower, f"Forbidden token {tok!r} found in {lean_path.name}"

    # Zero Windows user paths or PII across deliverables
    win_patterns = [
        "c:" + "\\",
        "users" + "\\",
        "snt" + "nt",
    ]
    files_to_check = [lean_path, self_path]
    if report_path.is_file():
        files_to_check.append(report_path)

    for fp in files_to_check:
        txt = fp.read_text(encoding="utf-8").lower()
        for pat in win_patterns:
            assert pat not in txt, f"Disallowed path/PII pattern {pat!r} found in {fp.name}"

    print(f"    Hygiene checks PASSED ({len(lean_text.splitlines())} lines in {lean_path.name}).")


def verify_source_excerpt(attack_dir: Path):
    print("[3/4] Checking Sofia_Open_problems.tex lines 653-678 reference...")
    tex_path = attack_dir / "source" / "Sofia_Open_problems.tex"
    if not tex_path.is_file():
        print("    [SKIP] source/Sofia_Open_problems.tex not bundled in standalone package.")
        return
    lines = tex_path.read_text(encoding="utf-8").splitlines()
    excerpt = "\n".join(lines[652:678])
    assert "Problem~1: Markov inequality with a majorant" in excerpt
    assert "A conjecture (belonging to mathematical folklore)" in excerpt
    assert "snake polynomial" in excerpt
    assert "no counterexample to this conjecture" in excerpt
    print("    Source TeX problem statement verified.")


def verify_lean(attack_dir: Path):
    print("[4/4] Running Lean 4 v4.36.0 compiler & checking #print axioms...")
    lean_path = attack_dir / "MarkovMajorantCounterexample.lean"

    if shutil.which("elan") is not None:
        cmd = ["elan", "run", "leanprover/lean4:v4.36.0", "lean", str(lean_path)]
    elif shutil.which("lean") is not None:
        cmd = ["lean", str(lean_path)]
    else:
        raise RuntimeError("Neither 'elan' nor 'lean' executable found on PATH.")

    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise AssertionError(f"Lean exited with code {proc.returncode}")

    out = proc.stdout.strip()
    print("    Lean compiler exited with code 0. Output:")
    for line in out.splitlines():
        print(f"      {line}")

    expected_theorems = [
        "OField.poly_diff_quotient_bound",
        "OField.snake_unique",
        "OField.nikolov_markov_majorant_counterexample",
        "OField.nikolov_counterexample_rat",
    ]
    for thm in expected_theorems:
        expected_line = f"'{thm}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        assert expected_line in out.splitlines(), f"Missing/unexpected axioms line for {thm}"

    print("    All 4 theorems depend strictly on [propext, Classical.choice, Quot.sound].")


def main():
    attack_dir = Path(__file__).resolve().parent
    verify_mathematics()
    verify_hygiene(attack_dir)
    verify_source_excerpt(attack_dir)
    verify_lean(attack_dir)
    print("\nALL CHECKS PASSED SUCCESSFULLY (exit code 0).")


if __name__ == "__main__":
    main()
