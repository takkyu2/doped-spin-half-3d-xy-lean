# Bose–Einstein Condensation and Superfluid Stiffness of the Three-Dimensional Spin-1/2 XY Model in a Longitudinal Field

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves
Bose–Einstein condensation (BEC), off-diagonal long-range order (ODLRO),
strictly positive periodic superfluid stiffness (helicity modulus), and a
strictly positive optical Drude weight in the nearest-neighbor spin-1/2
quantum XY model (equivalently, hard-core bosons with zero density–density
interaction) on every three-dimensional simple cubic torus
$\Lambda_\ell = (\mathbb{Z}/\ell\mathbb{Z})^3$ of arbitrary integer side
$\ell = L + 4 \ge 4$, including all odd side lengths, without using reflection
positivity.

The results cover the entire unsaturated longitudinal field band
$-3J < h < 3J$ (equivalently $-6t < \mu < 6t$ with $t = J/2 > 0$ and
$\mu = h$) and every non-saturated particle density $0 < \rho < 1$, both at
zero temperature (taking the finite ground space first, including arbitrary
superpositions at sector crossings) and at every fixed temperature $T$ in
explicit positive intervals. At fixed density $0 < \rho < 1$, every conclusion
holds along **every** admissible sequence of single particle-number sectors
$0 \le N_\ell \le \ell^3$ with $N_\ell / \ell^3 \to \rho$, without parity,
rounding, or rate restrictions.

| Ensemble | Parameter range | Sufficient positive-temperature window | Condensate lower bound |
| --- | --- | --- | --- |
| Grand canonical | $-3J < h < 3J$, $\xi = 1 - \lvert h \rvert / (3J)$ | $0 < T / t \le \xi^2 / 25000$ | $m > \xi / 1200$ |
| Canonical | $0 < \rho < 1$, $r = \min(\rho, 1 - \rho)$ | $0 < T / t \le r^2 / 1000$ | $m > r / 300$ |

In both ensembles and in both temperature regimes, the condensate density $m$
is simultaneously recovered from the infinite-volume cofinite limit of the
one-body correlator $\langle b_0^\dagger b_x \rangle$, the normalized complex
row sum $V^{-1} \sum_x \langle b_0^\dagger b_x \rangle_\ell$, correlations at
arbitrary pairs of sites with diverging periodic graph distance, and the
minimum off-diagonal correlation $\min_{x \ne y} \langle b_x^\dagger b_y \rangle_\ell$,
while the operator norm on the zero-sum subspace (induced by $\ell^\infty$) is
$o(V)$, establishing that the $k = 0$ constant mode is the unique macroscopic
eigenvalue. Along each coordinate axis $k \in \{1, 2, 3\}$, the periodic
helicity modulus $\Upsilon_\ell$ (with equivalent per-bond phase $a$ and total
twist $\phi = \ell a$ conventions) and the contact-inclusive optical Drude
weight $D$ (volume limit at each imaginary frequency $\nu > 0$ taken before
$\nu \downarrow 0$) satisfy

$$
0 < \liminf_{\ell \to \infty} \Upsilon_\ell
\le \limsup_{\ell \to \infty} \Upsilon_\ell
\le D
\le 2 t G,
$$

with a single common positive $D$ across all three axes and matching
grand-canonical and canonical ensembles (and explicit zero-temperature lower
bound $\liminf_{\ell \to \infty} \Upsilon_\ell \ge 2 t (m / 6)^4 > 0$).

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Module inventory](docs/Modules.md) ·
[Verification](docs/Verification.md) · [Metadata](formalization.yaml) ·
[Citation](CITATION.cff)

## Model and conventions

Let $\Lambda_\ell = (\mathbb{Z}/\ell\mathbb{Z})^3$ with $\ell = L + 4 \ge 4$
($L \in \mathbb{N}$) and volume $V = \ell^3$. Because $\ell \ge 4$, every
undirected nearest-neighbor edge $\{x, x + e_a\}$ ($a \in \{1, 2, 3\}$) is
distinct and counted once. On each site $x$, hard-core bosonic ladder
operators $b_x = S_x^-$, $b_x^\dagger = S_x^+$, and occupation
$n_x = b_x^\dagger b_x = S_x^z + \frac{1}{2}$ act on the two-dimensional local
space $\{0, 1\}$. Setting hopping $t = J/2 > 0$ and chemical potential
$\mu = h$ (with $\hbar = k_B = 1$ and unit lattice spacing), the finite-volume
Hamiltonian is

$$
H_\ell = -t \sum_{x \in \Lambda_\ell} \sum_{a = 1}^3 \bigl(b_x^\dagger b_{x + e_a} + b_{x + e_a}^\dagger b_x\bigr) - \mu \sum_{x \in \Lambda_\ell} n_x,
$$

which differs from the spin-1/2 XY Hamiltonian
$-J \sum_{\langle x, y \rangle} (S_x^x S_y^x + S_x^y S_y^y) - h \sum_x S_x^z$
only by the additive constant $-\frac{h}{2} V$, leaving ground spaces, Gibbs
states, correlation functions, helicity moduli, and Drude weights unchanged
while shifting pressure by $\frac{h}{2}$ so that $\partial_\mu p = \rho = \langle S_0^z \rangle + \frac{1}{2}$.
The open unsaturated field band is $(-6t, 6t) = (-3J, 3J)$.

For a translation-invariant infinite-volume state $\omega$ (locally a density
matrix on every finite subset), we set $\rho = \omega(n_0)$,
$r = \min(\rho, 1 - \rho)$, $g(x) = \omega(b_0^\dagger b_x)$,
$G = \mathrm{Re}\, g(e_1)$, and define the window condensate density by

$$
m(\omega) = \inf_{0 < \lvert F \rvert < \infty}
  \frac{1}{\lvert F \rvert^2} \sum_{x, y \in F} \mathrm{Re}\,\omega(b_x^\dagger b_y).
$$

Adding a uniform Peierls phase $a \in \mathbb{R}$ on positive $k$-axis bonds
($b_x^\dagger b_{x + e_k} \mapsto e^{\mathrm{i} a} b_x^\dagger b_{x + e_k}$)
gives the twisted Hamiltonian
$H_\ell^{(k)}(a) = H_\ell + (1 - \cos a) C_k - \sin a\, J_k$, where
$C_k = t \sum_x (b_x^\dagger b_{x + e_k} + b_{x + e_k}^\dagger b_x)$ is the
axial stress (contact operator) and
$J_k = \mathrm{i} t \sum_x (b_x^\dagger b_{x + e_k} - b_{x + e_k}^\dagger b_x)$
is the total current along axis $k$. For either the grand-canonical ensemble
or a single particle-number projection $P_N$, the periodic helicity modulus is
$\Upsilon_\ell = V^{-1} F_\ell''(0) = \ell^{-1} \partial_\phi^2 F_\ell(\phi/\ell)\rvert_{\phi=0}$
where $F_\ell(a)$ is the total finite-volume ground energy ($T = 0$) or
Helmholtz free energy $-T \log \mathrm{Tr}(P e^{-H_\ell^{(k)}(a)/T})$ ($T > 0$).
At imaginary frequency $\nu > 0$, the contact-inclusive Kubo response is
$K_\ell(i\nu) = V^{-1} \mathrm{Re}\bigl(\langle C_k \rangle - 2 \langle J_k Y_\nu \rangle\bigr)$,
where $Y_\nu$ is the unique solution of $((\mathrm{ad}\, H)^2 + \nu^2) Y_\nu = [H, J_k]$
(reducing at $T = 0$ to the ground-state resolvent $Q(Q^2 + \nu^2)^{-1} J_k \psi$
with $Q = H - E_0$). The optical Drude weight $D = \lim_{\nu \downarrow 0} \lim_{\ell \to \infty} K_\ell(i\nu)$
always takes the thermodynamic limit first at each fixed $\nu > 0$.

## Verified theorems

[comparator.json](comparator.json) names all 37 comparison targets in the
`CubicXY` namespace. [Challenge.lean](Challenge.lean) (903 physical lines,
47,060 bytes) imports only `Mathlib`, reproduces the model definitions from
[CubicXY/Statement.lean](CubicXY/Statement.lean) and the seven model extension
modules verbatim, and places one `private axiom spec_*` slot at each target.
[Solution.lean](Solution.lean) and its 247 imported modules under
[CubicXY/](CubicXY/) never import `Challenge.lean`, contain zero `sorry`
placeholders, and depend exclusively on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

### Simple-cubic walks and scalar thermal duality

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`CubicXY.six_returns`](Challenge.lean#L378) | Exact rational evaluation of the first six simple-cubic return fractions $R_0, \dots, R_5$. | [CubicXY/Series.lean](CubicXY/Series.lean#L16) |
| [`CubicXY.walk_decay`](Challenge.lean#L387) | Polynomial return decay $9 n^3 R_n^2 < 1$ for all $n \ge 2$. | [Solution.lean](Solution.lean#L32) |
| [`CubicXY.walk_tail`](Challenge.lean#L395) | Summability of $R_n$ and uniform truncation bound $\sum_{n < N} R_n \le \frac{27413}{20736} + \frac{3}{10}$. | [Solution.lean](Solution.lean#L37) |
| [`CubicXY.dispersion_returns`](Challenge.lean#L405) | Exact identification of discrete cubic harmonic moments $[\gamma(dp)^{2n}] = R_n$ whenever $2nd < \ell$. | [Solution.lean](Solution.lean#L42) |
| [`CubicXY.thermal_dual`](Challenge.lean#L418) | Scalar Young-type thermal duality bound $f a \le k B + v / \sqrt{w} + \theta f^2 / (2 k w)$ from $(w a^2)^2 \le C a w B + 4 \theta^2 B^2$ and $4 f^3 C \le 27 k v^2$. | [Solution.lean](Solution.lean#L51) |

### Zero-temperature grand-canonical thermodynamics, BEC, and optical response

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`CubicXY.nonvacuity`](Challenge.lean#L429) | Existence of finite-volume ground vectors and infinite-volume bulk cluster states for all $t, \mu \in \mathbb{R}$. | [Solution.lean](Solution.lean#L59) |
| [`CubicXY.thermodynamic`](Challenge.lean#L439) | Convergence of finite-box ground pressure to the variational pressure $p(t, \mu)$ and attainment by translation-invariant minimizers. | [Solution.lean](Solution.lean#L64) |
| [`CubicXY.periodic`](Challenge.lean#L449) | For $t > 0$, every periodic bulk cluster state minimizes the infinite-volume energy density. | [Solution.lean](Solution.lean#L71) |
| [`CubicXY.interior`](Challenge.lean#L459) | Strict exclusion of saturation ($0 < \rho < 1$, $r > 0$) in all finite ground states and infinite minimizers for $\lvert \mu \rvert < 6t$. | [Solution.lean](Solution.lean#L76) |
| [`CubicXY.neutral`](Challenge.lean#L472) | Agreement of all minimizers on every charge-neutral local word, with uniform convergence over all finite ground vectors (including crossings). | [Solution.lean](Solution.lean#L83) |
| [`CubicXY.cooling`](Challenge.lean#L487) | Unique $U(1)$-symmetric minimizer, joint large-volume and zero-temperature Gibbs limit, and iterated fixed-box cooling limit. | [Solution.lean](Solution.lean#L92) |
| [`CubicXY.smooth_pressure`](Challenge.lean#L503) | Continuous differentiability of $p(t, \cdot)$, derivative $\partial_\mu p = \rho$, and saturation limits $\rho \to 0, 1$ at $\mu \to \pm 6t$. | [Solution.lean](Solution.lean#L103) |
| [`CubicXY.optical_limit`](Challenge.lean#L518) | Isotropy $g(e_a) = G \in (0, r]$ and common volume-first optical Drude weight $2 t m^2 / G \le D \le 2 t G$ across all three axes. | [Solution.lean](Solution.lean#L113) |
| [`CubicXY.equation_of_state`](Challenge.lean#L532) | Strict monotonicity and bijectivity of $\mu \mapsto \partial_\mu p(t, \mu)$ from $(-6t, 6t)$ onto $(0, 1)$. | [Solution.lean](Solution.lean#L123) |
| [`CubicXY.longitudinal_sign`](Challenge.lean#L545) | Sign law $\mathrm{sgn}(\rho - \frac{1}{2}) = \mathrm{sgn}(\mu)$ across the open band. | [Solution.lean](Solution.lean#L133) |
| [`CubicXY.ground_order`](Challenge.lean#L560) | Ground-state BEC $m > r / 300$ and $m > \xi / 1200$, cofinite limit $g(x) \to m$, and uniform finite row-mean convergence over all ground vectors. | [Solution.lean](Solution.lean#L140) |
| [`CubicXY.ground_drude`](Challenge.lean#L577) | Strict ground-state optical Drude weight lower bound $D \ge 2 t m^2 / G > 2 t r / 300^2 > 0$ in all three axes. | [Solution.lean](Solution.lean#L151) |

### Canonical ground-state sectors and zero-temperature periodic stiffness

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`CubicXY.ground_sectors`](Challenge.lean#L592) | Existence of a supporting field $\mu$ for every count $0 \le n \le V$, and adjacent-crossing bound $n \le m + 1$ for coexisting ground counts. | [Solution.lean](Solution.lean#L160) |
| [`CubicXY.real_finite_order`](Challenge.lean#L605) | Reality of the normalized complex row sum $V^{-1} \sum_x \langle b_0^\dagger b_x \rangle$ in every finite ground vector. | [Solution.lean](Solution.lean#L174) |
| [`CubicXY.canonical_ground`](Challenge.lean#L625) | For any $0 < \rho < 1$ and any admissible $N_\ell / V \to \rho$: local convergence, $m > r / 300$, uniform row-mean convergence, and matching bare-Hamiltonian optical Drude weight $D > 2 t r / 300^2$. | [Solution.lean](Solution.lean#L181) |
| [`CubicXY.finite_twist`](Challenge.lean#L650) | Twice-differentiability of the finite-volume twisted ground energy at $a = 0$ (including crossings), equivalence with $\phi = \ell a$, and $0 \le \Upsilon_\ell \le K_\ell(i\nu)$ for all $\nu > 0$ in both ensembles. | [Solution.lean](Solution.lean#L207) |
| [`CubicXY.ground_stiffness`](Challenge.lean#L667) | Grand-canonical ground-state periodic stiffness $0 < 2 t (m / 6)^4 \le \liminf \Upsilon_\ell \le \limsup \Upsilon_\ell \le D$ in every axis. | [Solution.lean](Solution.lean#L231) |
| [`CubicXY.canonical_stiffness`](Challenge.lean#L682) | Canonical ground-state periodic stiffness $0 < 2 t (m / 6)^4 \le \liminf \Upsilon_\ell \le \limsup \Upsilon_\ell \le D$ for every prescribed sequence $N_\ell / V \to \rho$ and every axis. | [Solution.lean](Solution.lean#L240) |

### Fixed positive-temperature thermodynamics, BEC, stiffness, and Drude weight

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`CubicXY.thermal_pressure`](Challenge.lean#L696) | Existence of the periodic thermal pressure $p_T(\mu)$ for every $T > 0$ and $\mu \in \mathbb{R}$, with $p_0(\mu) \le p_T(\mu) \le p_0(\mu) + T \log 2$. | [Solution.lean](Solution.lean#L254) |
| [`CubicXY.thermal_equation`](Challenge.lean#L711) | For $0 < T \le t$: $C^1$ pressure, continuous strictly increasing filling bijection $\mathbb{R} \to (0, 1)$, sign law for $\rho - \frac{1}{2}$, and continuous local convergence of periodic Gibbs states. | [Solution.lean](Solution.lean#L267) |
| [`CubicXY.thermal_canonical`](Challenge.lean#L729) | For $0 < T \le t$ and $0 < \rho < 1$: local convergence and Legendre free-energy density $p_T(\mu) - \mu \rho$ along every admissible single-sector sequence $N_\ell / V \to \rho$. | [Solution.lean](Solution.lean#L281) |
| [`CubicXY.thermal_twist`](Challenge.lean#L743) | Finite-volume twist regularity, equivalence with $\phi = \ell a$, and $0 \le \Upsilon_\ell \le K_\ell(i\nu)$ for all $t > 0$, $T > 0$, $\nu > 0$, and admissible projections. | [Solution.lean](Solution.lean#L291) |
| [`CubicXY.thermal_optics`](Challenge.lean#L756) | Common volume-first thermal optical limit $D \in [0, 2 t G]$ across all three axes, grand-canonical states, and matching canonical sequences for $0 < T \le t$. | [Solution.lean](Solution.lean#L299) |
| [`CubicXY.thermal_order`](Challenge.lean#L772) | Grand-canonical cofinite correlation limit and complex row-mean convergence to $m$ for $0 < T \le t$, with $m > r / 300$ whenever $T / t \le r^2 / 1000$. | [Solution.lean](Solution.lean#L307) |
| [`CubicXY.thermal_field_order`](Challenge.lean#L788) | Explicit grand-canonical low-temperature window $0 < T / t \le \xi^2 / 25000$ across $\lvert \mu \rvert < 6t$, yielding $r \ge \xi / 5$, $T / t \le r^2 / 1000$, and $m > \xi / 1200$. | [Solution.lean](Solution.lean#L319) |
| [`CubicXY.thermal_fixed_order`](Challenge.lean#L806) | Explicit canonical low-temperature window $0 < T / t \le r^2 / 1000$ across $0 < \rho < 1$: $m > r / 300$, cofinite limit, and local plus complex row-mean convergence for every sequence $N_\ell / V \to \rho$. | [Solution.lean](Solution.lean#L328) |
| [`CubicXY.thermal_field_stiffness`](Challenge.lean#L827) | For $\lvert \mu \rvert < 6t$ and $0 < T / t \le \xi^2 / 25000$: common positive $D \le 2 t G$ and $0 < \liminf \Upsilon_\ell \le \limsup \Upsilon_\ell \le D$ across all axes and matching canonical sequences. | [Solution.lean](Solution.lean#L340) |
| [`CubicXY.thermal_fixed_stiffness`](Challenge.lean#L847) | For $0 < \rho < 1$ and $0 < T / t \le r^2 / 1000$: unique matching $\mu$ and common positive $D \le 2 t G$ with $0 < \liminf \Upsilon_\ell \le \limsup \Upsilon_\ell \le D$ in both ensembles and all axes. | [Solution.lean](Solution.lean#L352) |

### Moving pairs, off-diagonal minimum, and single macroscopic mode

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`CubicXY.ground_distances`](Challenge.lean#L863) | Uniform `SpatialAt` control over all grand-canonical ground vectors (including crossings) for $\lvert \mu \rvert < 6t$. | [Solution.lean](Solution.lean#L367) |
| [`CubicXY.canonical_distances`](Challenge.lean#L875) | Uniform `SpatialAt` control along every prescribed single-sector ground sequence at $\rho = \partial_\mu p(t, \mu)$. | [Solution.lean](Solution.lean#L374) |
| [`CubicXY.thermal_distances`](Challenge.lean#L886) | Full-trace thermal `SpatialAt` control for all $0 < T \le t$ and $\mu \in \mathbb{R}$. | [Solution.lean](Solution.lean#L386) |
| [`CubicXY.thermal_fixed_distances`](Challenge.lean#L897) | Single-sector thermal `SpatialAt` control for every prescribed sequence $N_\ell / V \to \partial_\mu p_T(\mu)$ and $0 < T \le t$. | [Solution.lean](Solution.lean#L394) |

## Reading the specification

| Component | Meaning |
| --- | --- |
| [Cubic return counts](Challenge.lean#L18) | `returnCount`, `walkMoment`. |
| [Lattice, algebra, and ground states](Challenge.lean#L27) | `Axis`, `Cell`, `Coord`, `Site`, `Config`, `Wave`, `Op`, `Word`, `State`, `step`, `project`, `relabel`, `ladder`, `wordOp`, `mass`, `ev`, `pureMoments`, `hop`, `bond`, `hamiltonian`, `energy`, `Ground`, `volume`, `boxPressure`, `inBox`, `Bulk`, `gibbs`. |
| [Infinite-volume states and order](Challenge.lean#L120) | `Local`, `TI`, `rho`, `minority`, `corr`, `G`, `densityEnergy`, `Minimizes`, `pressure`, `charge`, `Symmetric`, `window`, `condensate`, `band`, `filling`. |
| [Ground-state optical response](Challenge.lean#L175) | `current`, `kubo`, `Optical`, `drude`. |
| [Canonical ground sectors](Challenge.lean#L214) | `Fixed`, `Canonical`, `DensitySeq`, `FixedOptical`. |
| [Peierls twist and helicity modulus](Challenge.lean#L238) | `stress`, `phaseH`, `allowed`, `groundFree`, `helicity`, `TwistRegular`, `Stiffness`. |
| [Positive-temperature states and optics](Challenge.lean#L277) | `hotBox`, `hotPressure`, `numberMask`, `hotWeight`, `fixedHeat`, `hotFree`, `hotState`, `hotFilling`, `thermalFilter`, `hotKubo`, `HotOptical`. |
| [Finite-volume spatial observables](Challenge.lean#L345) | `hotRowMean`, `hotMatrix`, `SpatialAt`. |

## Proof overview

1. **Creative telescoping for cubic walks and variable-degree thermal duality.**
   Exact creative telescoping yields the three-term recurrence for simple-cubic
   return numbers, the summable ratio bound $(2n + 4) R_{n+1} \le (2n + 1) R_n$,
   and polynomial decay $9 n^3 R_n^2 < 1$ without Stirling or Gaussian
   approximations. A finite binomial upper envelope controls square-root
   singularities of $w(p) = \sum_i \sin^2 p_i$ directly on the discrete torus,
   and a density-adapted piecewise-affine test function of degree $n = 1$, $2$,
   or $\lfloor 1/(2r) \rfloor$ closes the infrared budget under the scalar
   Young-type thermal duality bound at $T / t \le r^2 / 1000$ (giving
   $m > r / 240 > r / 300$, and $r \ge \xi / 5$, $m > \xi / 1200$ for
   $T / t \le \xi^2 / 25000$).
2. **Folded two-copy representation without reflection positivity.**
   Replacing reflection positivity by an on-site unitary folding of two
   independent copies yields nonnegativity of folded hopping matrix elements,
   neutral uniqueness across all translation-invariant minimizers (and thermal
   equilibria for $0 < T \le t$ via a finite-difference local sign rule),
   strict monotonicity of the equation of state, and the two-copy infrared
   sum rule $\sum_p w_p B_p \le \frac{3}{4} V G_\ell$ at every field and
   temperature.
3. **Arbitrary canonical sequences and level-crossing regularity.**
   At $T = 0$, folded connectivity bounds any ground-state sector crossing by
   $n \le m + 1$, providing a supporting chemical potential for every count
   $0 \le n \le V$. Real-analytic implicit-function continuation selects a
   minimizing sector branch in a two-sided neighborhood of $a = 0$, yielding
   ordinary second derivatives of $F_\ell(a)$ even at crossings. A single-anchor
   cyclic-line deformation on a line avoiding the uniformly bounded exceptional
   displacement set gives the explicit stiffness lower bound
   $\liminf \Upsilon_\ell \ge 2 t (m / 6)^4$. At $0 < T \le t$, single-site
   insertion/removal bounds transfer variational optimality from the maximizing
   sector to every prescribed sequence $N_\ell / V \to \rho$.
4. **Number-preserving reflected trace and real-phase thermal stiffness.**
   At fixed positive temperature, reflecting the second copy by spatial
   inversion $r_z(x) = z - x$ undoes bond transposition even at nonzero real
   Peierls phase $a$ while keeping the folded boundary vector entrywise
   nonnegative inside any single particle-number projection $P_N$. Applying
   opposite real phases $a \pm d$ on a short imaginary-time interval $[-e, e]$
   produces both a uniform infrared square bound valid at every real twist and
   every single sector, and—at scale $a = x / \sqrt{V}$—a negative linear test
   of order $-\eta \sqrt{V}$ forcing strictly positive periodic helicity modulus
   $\liminf \Upsilon_\ell > 0$ in each axis without analytic continuation of
   projected traces.
5. **Torus strip exchange for moving pairs and single-mode uniqueness.**
   For any diverging displacement sequence $z_\ell$, permuting two translated
   copies across alternating strips of width $d \to \infty$ cuts only $O(1/d)$
   nearest-neighbor bonds while separating $(0, z_\ell)$ with probability at
   least $1/2$. Folded reality and positivity after subtracting the zero mode
   force uniform convergence of $g_\ell(x, y)$ to $m$ outside a fixed finite
   displacement set, convergence of the off-diagonal minimum to $m$, and an
   $o(V)$ bound on the nonconstant subspace.

See [docs/Proof.md](docs/Proof.md) for the complete mathematical guide and
[docs/Modules.md](docs/Modules.md) for the full 250-module inventory.

## Scope and open questions

* **Pure nearest-neighbor XY / hard-core model:** density–density interaction
  is fixed at $K = 0$.
* **Explicit but non-optimal temperature windows:** $T / t \le \xi^2 / 25000$
  and $T / t \le r^2 / 1000$ are sufficient conditions; sharp critical
  temperatures are not claimed.
* **Stiffness convergence and cooling schedules:** the theorems establish
  $0 < \liminf_{\ell \to \infty} \Upsilon_\ell \le \limsup_{\ell \to \infty} \Upsilon_\ell \le D \le 2 t G$
  at $T = 0$ and at each fixed $T$ in the stated windows. Existence of
  $\lim_{\ell \to \infty} \Upsilon_\ell$, equality $\Upsilon = D$, and positive
  stiffness along arbitrary cooling schedules $T_\ell \downarrow 0$ remain open.

## Verification

Offline source, metadata, manifest, and exact integer walk checks require no
Lean installation:

```sh
python3 -B scripts/check.py --manifest
python3 -B scripts/finite.py
```

Full Linux x86-64 clean build, axiom audit (all 37 public targets and 177
declarations using only `propext`, `Classical.choice`, `Quot.sound`), and
dual-kernel Lake Comparator replay (`con-ron --jobs=2 --verified` accepting
72,640 declarations in ~16 s plus Lean 4.36.0's default kernel accepting all
37 targets; total wall time `851.37 s`, peak sampled tree RSS `7.49 GiB`, zero
warnings) are recorded in [docs/Verification.md](docs/Verification.md) with
verbatim logs in [docs/verification/clean37.log](docs/verification/clean37.log)
and [docs/verification/rebased37.log](docs/verification/rebased37.log).

## Provenance and licensing

Authored and maintained by Kou Misaki (Sakana AI,
[ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066)) under the
[Apache License 2.0](LICENSE). Under the author's problem specification and
verification direction, OpenAI Codex developed the Lean 4 proofs, integer
cross-check, and verification scripts. Twenty-four foundational modules
(spin algebra, folding, compactness, pressure, and ground-state optical bounds)
are adapted from two to three dimensions from
[`takkyu2/square-xy-bec-lean`](https://github.com/takkyu2/square-xy-bec-lean)
(Zenodo Concept DOI [10.5281/zenodo.25408318](https://doi.org/10.5281/zenodo.25408318)),
and the Linux verification script harness is adapted from
[`takkyu2/bm-cylinder-z-lean`](https://github.com/takkyu2/bm-cylinder-z-lean)
(Zenodo Concept DOI [10.5281/zenodo.25695899](https://doi.org/10.5281/zenodo.25695899)),
with no Lake dependency on either repository. Citation metadata is in
[CITATION.cff](CITATION.cff), Palomar v0.4 metadata in
[formalization.yaml](formalization.yaml), and a manual preflight workflow in
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml).
