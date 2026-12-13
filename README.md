# Exact High-Dimensional Sharpness and Fixed-Dimension Gap of the Renyi Entropy Power Inequalities

Complete reproducible verification package (exact rational arithmetic, FLINT-Arb interval arithmetic, 50-digit `mpmath` checks, `pytest` with adversarial negative controls, Lean 4.36.0 `Init`-only formalization, and clean LaTeX manuscript) accompanying the paper:

> **Exact High-Dimensional Sharpness, Universal Fixed-Dimension Gap, and Non-Gaussian Extremality in the Renyi Entropy Power Inequalities**

## Summary of Main Results

| Result | Statement | Verification Layer |
| :--- | :--- | :--- |
| **Theorem 1** | For every $r \in (1, \infty)$, $n \ge 2$, and positive weights $w \in \Delta_{n-1}$, independent uniform distributions on centered Euclidean balls in $\mathbb{R}^d$ achieve the Ram-Sason (2016) Theorem 2 bound identically as $d \to \infty$, proving exact dimension-free sharpness of Bobkov-Chistyakov (2015), Ram-Sason (2016), and the Bobkov-Marsiglietti (2017) / Li (2018) exponent $\alpha_{\mathrm{Li}}(r) = \frac{\log 2}{\log(2 c_r^{(2)})}$. | Analytic Wishart-Gram + Sherman-Morrison proof; `verify_zero_float.py`; `hp_check.py`; `lean/RenyiEPI.lean` |
| **Theorem 2(a)** | Certified strict improvement past the Young-Holder barrier in $d = 1$ for $r = 2$: $c_2^{(2)}(1) \ge \frac{171}{200} = 0.855 > \frac{27}{32} = 0.84375$ and $\alpha^*(2, 1) \le \frac{259}{200} = 1.295 < \frac{\log 2}{\log(27/16)} \approx 1.32470$ for all independent real random variables of arbitrary scales. | Rearrangement + Holder stability + Dirichlet-Poincare + zero-float FLINT-Arb (`verify_zero_float.py`) + algebraic identities in `lean/RenyiEPI.lean` |
| **Theorem 2(b)** | Universal strict fixed-dimension gap in $d = 1$: $c_r^{(2)}(1) > c_r^{(2)}$ and $\alpha^*(r, 1) < \alpha_{\mathrm{Li}}(r)$ for every $r \in (1, \infty)$. | Analytic stability proof + `verify_zero_float.py` + `hp_check.py` |
| **Theorem 3** | Exact rational bounds in $d = 1$: quantifies the Epanechnikov counterexample noted in Bobkov-Marsiglietti (2017) as $N_2(X+X)/(2N_2(X)) = \frac{53361}{55778} < 1$, and constructs a degree-6 rational polynomial certifying $c_2^{(2)}(1) < 0.954175$ and $\alpha^*(2, 1) > 1.072587$. | Exact `Fraction` polynomial convolution (`verify_zero_float.py`), 50-digit quadrature (`hp_check.py`), `lean/RenyiEPI.lean` |
| **Theorem 4** | Exact sharp Gaussian-summand Renyi-2 EPI in every dimension $d \ge 1$: $N_2(X + Y) \ge N_2(X) + \kappa_d N_2(Y)$ with $\kappa_d = \frac{j_{d/2,1}^2 |B_d|^{2/d}}{4\pi (1 + d/2)^{1 + 2/d}} \to \frac{e}{4}$, $\kappa_1 = \frac{8\pi}{27}$, excluding any Gaussian summand with weight $w_Y \in (0, 0.662] \cup [0.955, 1)$ (including equal scales, $(1+\kappa_1)/2 > 0.965421 > 0.954175$) from attaining $c_2^{(2)}(1)$. | Carlen-Loss sharp Nash heat-flow proof + `verify_zero_float.py` + `hp_check.py` + integer certificate in `lean/RenyiEPI.lean` |

## Reproducing All 5 Verification Layers

```bash
./run_all.sh
```

Individual commands:

```bash
python verify/verify_zero_float.py   # AST (0,0,0) zero-float + FLINT-Arb certification
python verify/hp_check.py            # 50-digit mpmath independent checks (HP_ALL_PASS)
pytest -W error -v                   # Unit tests + adversarial negative controls
(cd lean && lake build && lake env lean AuditAxioms.lean)
(cd paper && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex)
```
