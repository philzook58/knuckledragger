# Ordinary differential equations

Run each module from the repository root with Knuckledragger installed. Running
a module checks the proofs and prints its main theorems.

| Command | Initial value problem |
| --- | --- |
| `python -m examples.ode.sho` | Simple harmonic oscillator with four uniqueness proofs |
| `python -m examples.ode.forced_sho` | Forced harmonic oscillator and its sine-kernel integral |
| `python -m examples.ode.constant_acceleration` | Free particle and free fall under constant downward gravity |
| `python -m examples.ode.exponential` | Exponential growth and decay for a signed rate |
| `python -m examples.ode.integrating_factor` | A first-order linear equation with continuous coefficients |

All examples take initial data at an arbitrary time $t_0$ and prove a unique
solution on the real line. In the free-fall example, the vertical coordinate
points up, so a positive gravitational magnitude $g$ gives acceleration $-g$.

For $y' + p(t)y = q(t)$, let $P$ be the integral of $p$ from $t_0$
and let $Q$ be the integral of $e^P q$ from $t_0$. Then
$y(t)=e^{-P(t)}(y_0+Q(t))$. The example constructs the normalized primitives
using the Darboux integral and verifies the formula by the product rule. It also
works out the solution of $y' + y = 1$.

The reusable integrating-factor theorems live in
[`kdrag.contrib.analysis.linear_ode`](../../src/kdrag/contrib/analysis/linear_ode.py).

## Forced oscillator in three steps

Start from rest. A unit velocity kick at time $u$ produces position
$K(t-u)=\sin(\omega(t-u))/\omega$ at time $t$. A continuous force adds up
these kicks, each weighted by $f(u)\,du$.

1. **Accumulate in the rotating basis.** Let $c(t)=\cos(\omega(t-t_0))$ and
   $s(t)=\sin(\omega(t-t_0))$. At time $t$, a unit velocity kick has coordinates
   $(c(t),s(t))$ in this basis. Accumulate the two components of the force with
   $C'=cf$ and $S'=sf$, starting both at zero.
2. **Rotate back.** In `particular_solution`, the position is $(sC-cS)/\omega$
   and the velocity is $cC+sS$. The product rule verifies the forced equation.
3. **Read off the kernel.** In `particular_solution_is_convolution`, the sine
   difference identity combines the two primitives into
   $\int_{t_0}^t K(t-u)f(u)\,du$. Superposition adds the motion from the initial
   data and gives uniqueness by taking the difference of two solutions.

`constant_force_from_rest` checks the concrete case $\omega=1$, $f=1$, $t_0=0$
where the position is $1-\cos t$.

### Reading

- For the general method, read Teschl §3.4 from the variation-of-constants
  ansatz (3.93) through Theorem 3.12. The matrix $\Pi$ there plays the role of
  the sine–cosine rotation here. [Ordinary Differential Equations and Dynamical Systems](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=95)
- For the kick-and-add picture, start with §1 of MIT's *Green's Formula* and
  then read Example 1, which works out this same constant-force case.
  [MIT 18.03SC Green’s Formula](https://ocw.mit.edu/courses/18-03sc-differential-equations-fall-2011/d817b6b281c287ac6f99ad2ee2ddc0d8_MIT18_03SCF11_s26_2text.pdf)
