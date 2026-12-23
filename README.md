# Handelman's Integrability Conjecture — Pure-Mathlib Lean 4 Formalization

Self-contained, first-party, clean-room **Lean 4 (`v4.34.1`)** formalization of Brian Simanek's proof (`arXiv:2402.10970v1`, Theorem 2) of **Handelman's 1996 integrability conjecture for log-convex functions** ([MathDB `df9f9ff3185e` / `#361902`](https://mathdb.com/p/df9f9ff3185e/handelman-s-integrability-conjecture-for-log-convex-function), `AHandelmanIntegrability`), depending **solely on Mathlib** (`d13f23b723b8a846827a245b89c10fc7d3f11612`).

## Mathematical Statement

Let $h : (0, \infty) \to (0, \infty)$ be a positive log-convex function ($\log \circ h$ convex on $(0, \infty)$) satisfying

$$\lim_{n \to \infty} \frac{h(n + 1)}{h(n + 2)} = 1 \qquad \text{and} \qquad \int_0^\infty \frac{h(x)^2}{h(2x)}\,dx < \infty.$$

Handelman (1996) conjectured that $h$ must be Lebesgue integrable on $(0, \infty)$, where $h(x)^2 / h(2x) = h(x) H_h(x)$ arises from Handelman's maximal function $H_h(a) = \sup_{b \ge a} h(b)/h(a+b)$. Brian Simanek (2024) proved this conjecture affirmatively.

## Main Formalized Theorems

Verified in [`Proof.lean`](Proof.lean) with **0 `sorry`, 0 `admit`, 0 warnings (`lake build --wfail`), 0 custom axioms**, and strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

| Declaration | Statement |
| :--- | :--- |
| `Submission.solution` / `HandelmanIntegrability.handelman_integrability` | Exact match to `Problem.Target` (`AHandelmanIntegrability`): `(∀ x ∈ Ioi 0, 0 < h x) → ConvexOn ℝ (Ioi 0) (log ∘ h) → Tendsto (fun n => h(n+1)/h(n+2)) atTop (nhds 1) → IntegrableOn (fun x => h x ^ 2 / h (2 * x)) (Ioi 0) volume → IntegrableOn h (Ioi 0) volume` |
| `HandelmanIntegrability.antitoneOn_of_log_convex_of_ratio_tendsto_one` | Monotonicity of convex secant slopes + $h(n+1)/h(n+2) \to 1$ forces $h$ to be antitone on $(0, \infty)$ |
| `HandelmanIntegrability.continuousOn_of_log_convex` | Open-domain convexity implies continuity (and hence Lebesgue measurability) of $h$ on $(0, \infty)$ |
| `HandelmanIntegrability.handelman_maximal_ratio_le` | Handelman's maximal-function identity: $h(b)/h(a+b) \le h(a)/h(2a)$ for all $0 < a \le b$ |

## Verification

```bash
lake exe cache get
lake build --wfail
lake env lean Proof.lean
```

## Attribution

- **Original conjecture**: David Handelman, *Eventual positivity for analytic functions*, *Math. Ann.* **304** (1996), 315–338.
- **Mathematical proof**: Brian Simanek, *On Some Convexity Questions of Handelman*, `arXiv:2402.10970v1` (2024), Theorem 2.
- **Lean 4 formalization**: Qin Zhao (`@Drag0ndddd1118`), 100% original pure-Mathlib formalization.
