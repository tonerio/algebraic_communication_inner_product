# Exact 2n Algebraic Communication Complexity of Inner Product

**Author:** tonerio  
**License:** Apache-2.0  
**Toolchain:** Lean 4 `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

## Overview

This standalone Lean 4 repository resolves the open question posed by Blanc, Dwivedi, Hansen,
Limaye, and Mahajan (*Tight Lower Bounds for Algebraic Communication and Applications*,
[arXiv:2609.17082v2](https://arxiv.org/abs/2609.17082), Sections 1.3, 2.2, and 6.3, Theorem 6.10):
can one improve the $2n - 4$ lower bound for the bounded-error probabilistic algebraic
communication complexity of the real inner-product threshold
$S(\mathsf{IP}_n) = \{(X, Y) \in \mathbb{R}^n \times \mathbb{R}^n : \sum_{i=1}^n X_i Y_i \le 0\}$
and the complex inner-product variety
$V(\mathsf{IP}_n) = \{(X, Y) \in \mathbb{C}^n \times \mathbb{C}^n : \sum_{i=1}^n X_i Y_i = 0\}$
to the tight bound $2n$?

We prove the exact answer for every dimension $n$:

1. **`AlgCommIP.real_ip_lower_bound`**: For every $n \ge 1$, every bounded-error ($\le 1/3$)
   finite-support probabilistic algebraic protocol recognizing $S(\mathsf{IP}_n)$ over
   $\mathbb{R}$ has cost at least $2n$.
2. **`AlgCommIP.complex_ip_lower_bound`**: For every $n \ge 2$, every bounded-error ($\le 1/3$)
   finite-support probabilistic algebraic protocol recognizing $V(\mathsf{IP}_n)$ over
   $\mathbb{C}$ has cost at least $2n$.
3. **`AlgCommIP.complex_ip_n1_cost_one`** (sharpness at $n = 1$): Over $\mathbb{C}$, $V(\mathsf{IP}_1)$
   admits an explicit bounded-error ($\le 1/3$) probabilistic algebraic protocol of cost $1 < 2$,
   mixing an Alice-only zero test (weight $1/3$), a Bob-only zero test (weight $1/3$), and a
   constant accepting leaf (weight $1/3$). Thus the threshold $n \ge 2$, which corresponds to the
   irreducibility of $\mathsf{IP}_n$, is sharp.
4. **`AlgCommIP.real_ip_upper_bound`** and **`AlgCommIP.complex_ip_upper_bound`** (matching upper
   bounds and non-vacuity): For every $n \in \mathbb{N}$, both $S(\mathsf{IP}_n)$ and $V(\mathsf{IP}_n)$
   admit explicit deterministic (hence valid probabilistic) algebraic protocols of cost exactly $2n$.

## Proof Summary

For $n \ge 2$ over any characteristic-zero field $K \in \{\mathbb{R}, \mathbb{C}\}$:

- **Univariate decomposition and primality (`innerProdPoly_prime`, `innerProdPoly_dvd_of_vanish`).**
  Treating $K[X, Y]$ as $A[Y_0]$ where $A = K[X_0, \dots, X_{n-1}, Y_1, \dots, Y_{n-1}]$, we write
  $\mathsf{IP}_n = X_0 Y_0 + L$ with $L = \sum_{i \ge 1} X_i Y_i \ne 0$. Evaluating at $X_0 = 0$
  shows $\mathsf{IP}_n \mid X_0 g \implies \mathsf{IP}_n \mid g$. Homogenized pseudo-remaindering
  modulo $X_0 Y_0 + L$ then yields both primality of $\mathsf{IP}_n$ and divisibility of every
  polynomial vanishing on $\{\mathsf{IP}_n = 0\}$, without invoking general UFD machinery.
- **Derivation obstruction (`not_dvd_of_short_transcript`).**
  At any internal node of depth $< 2n$, the transcript has $r < 2n$ entries, so either Alice sent
  $a < n$ messages or Bob sent $b < n$ messages. By $X \leftrightarrow Y$ symmetry, suppose Alice
  sent $a < n$ messages $p_0, \dots, p_{a-1} \in K[X]$. Either Euler's identity in characteristic
  zero forces every $p_k$ to be constant (take $c = e_0$), or the $a \times n$ Jacobian matrix over
  $\mathrm{Frac}(K[X])$ has a nonzero kernel vector; clearing denominators gives $c \in K[X]^n$
  annihilating every $p_k$ and not proportional to $X$. The derivation $D = \sum_i c_i \partial / \partial X_i$
  annihilates every transcript entry and hence the node test polynomial $\Phi$, while
  $\mathsf{IP}_n \nmid D(\mathsf{IP}_n)$. Extracting the maximal power $\mathsf{IP}_n^m \mid \Phi$
  (bounded by the $Y_0$-degree of $\Phi$) forces $\Phi = 0$ whenever $\mathsf{IP}_n \mid \Phi$.
- **Witness point and one-dimensional perturbation.**
  If every tree in the protocol's support has depth $< 2n$, primality gives
  $\mathsf{IP}_n \nmid X_0 \prod_{\Phi \ne 0} \Phi$, yielding $(x, y)$ with $\mathsf{IP}_n(x, y) = 0$,
  $x_0 \ne 0$, and $\Phi(x, y) \ne 0$ for every nonzero test polynomial $\Phi$. Along the line
  $t \mapsto (x, y + t e_0)$, continuity over $\mathbb{R}$ preserves all test signs on a small
  interval $(-\delta, \delta)$, while over $\mathbb{C}$ finiteness of univariate polynomial root
  sets yields $t \ne 0$ preserving all zero/nonzero outcomes. In both cases acceptance probability
  is unchanged while $\mathsf{IP}_n(x, y + t e_0) = x_0 t$ exits the target set, contradicting
  bounded error $1/3$.
- **Real base case $n = 1$ (`real_ip_lower_bound_one`).**
  Every tree of depth $\le 1$ depends solely on $x$ or solely on $y$, so its indicator satisfies
  the four-point rectangle identity on $\{(\pm 1, \pm 1)\}$, contradicting $2/3 + 2/3 \le 1/3 + 1/3$.

## Model Fidelity

The formalization in `AlgCommIP/Model.lean` directly encodes Definitions 2.8 and 2.9 of
arXiv:2609.17082v2:

- Messages are arbitrary-degree elements of `MvPolynomial (Fin n) ℝ` (respectively `ℂ`).
- Tests are elements of `MvPolynomial (Fin (r + 1)) ℝ` (respectively `ℂ`) applied to the
  transcript via `Fin.snoc`, branching 3-way on `< 0`, `= 0`, `> 0` over `ℝ` and 2-way on
  `= 0`, `≠ 0` over `ℂ`.
- Probabilistic protocols are finite-support distributions (`List` of positive real weights summing
  to `1`) over deterministic trees, with worst-case depth cost and error bound `<= 1/3`.

## Verification

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env leanchecker AlgCommIP.Model AlgCommIP.Proof Solution
./scripts/verify-comparator.sh --paranoid
```

All five named theorems depend strictly on `[propext, Classical.choice, Quot.sound]`, and
`Challenge.lean` contains the only `sorry` placeholders (isolated as the Comparator specification).
