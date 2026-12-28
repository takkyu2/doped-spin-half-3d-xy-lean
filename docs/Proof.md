# Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Module inventory](Modules.md) ·
[Verification](Verification.md)

This document maps the mathematical structure of the proof across all 37
public theorems in the `CubicXY` namespace and records the exact normalizations,
key intermediate bounds, and design decisions implemented in Lean 4.36.0.

## 1. Microscopic model and observables

The system lives on the three-dimensional simple cubic torus
$\Lambda_\ell = (\mathbb{Z}/\ell\mathbb{Z})^3$ with integer side
$\ell = L + 4 \ge 4$ ($L \in \mathbb{N}$, volume $V = \ell^3$), with no parity
restriction on $\ell$. Each site $x \in \Lambda_\ell$ carries a two-state
hard-core bosonic space spanned by occupied ($1$) and vacant ($0$) states,
with ladder operators $b_x = S_x^-$, $b_x^\dagger = S_x^+$, and occupation
$n_x = b_x^\dagger b_x = S_x^z + \frac{1}{2}$. For hopping $t = J/2 > 0$ and
chemical potential $\mu = h \in \mathbb{R}$,

$$
H_\ell = -t \sum_{x \in \Lambda_\ell} \sum_{a = 1}^3 \bigl(b_x^\dagger b_{x + e_a} + b_{x + e_a}^\dagger b_x\bigr) - \mu \sum_{x \in \Lambda_\ell} n_x.
$$

Because $\ell \ge 4$, every undirected nearest-neighbor bond appears exactly
once. Adding a uniform Peierls phase $a \in \mathbb{R}$ on positive $k$-bonds
yields $H_\ell^{(k)}(a) = H_\ell + (1 - \cos a) C_k - \sin a\, J_k$, where
$C_k = t \sum_x (b_x^\dagger b_{x + e_k} + b_{x + e_k}^\dagger b_x)$ is the
axial stress and
$J_k = \mathrm{i} t \sum_x (b_x^\dagger b_{x + e_k} - b_{x + e_k}^\dagger b_x)$
is the total current in direction $k$.

Infinite-volume states (`State`) are complex moment tables on finite words of
creation and annihilation operators whose restriction to every finite subset
lies in the closed convex hull of normalized finite vector states (`Local`).
For a translation-invariant state $\omega$ (`TI`), let $\rho = \omega(n_0)$,
$r = \min(\rho, 1 - \rho)$, $g(x) = \omega(b_0^\dagger b_x)$,
$G = \mathrm{Re}\, g(e_1)$, and define the window condensate density
$m(\omega) = \inf_{0 < \lvert F \rvert < \infty} \lvert F \rvert^{-2} \sum_{x, y \in F} \mathrm{Re}\,\omega(b_x^\dagger b_y)$.

## 2. Simple-cubic walks, trigonometric envelopes, and thermal duality

Write $\gamma(p) = \frac{1}{3} \sum_{i = 1}^3 \cos p_i$,
$w(p) = \sum_{i = 1}^3 \sin^2 p_i$, and
$s(p) = \frac{1}{3} \sum_{i = 1}^3 \cos^2 p_i$, and let $[\,\cdot\,]$ denote the
normalized average over the dual momentum torus.

* **Exact return fractions and creative telescoping** (`CubicXY/Convolution.lean`,
  `CubicXY/CharMoments.lean`, `CubicXY/Return.lean`, `CubicXY/Series.lean`):
  whenever $d \ge 1$ and $2 n d < \ell$, character orthogonality and binomial
  convolution give $[\gamma(d p)^{2n}] = R_n = 36^{-n} \binom{2n}{n} S_n$,
  where $S_n = \sum_{j = 0}^n \binom{n}{j}^2 \binom{2j}{j}$
  (`dispersion_returns`). The first six values are $1$, $\frac{1}{6}$,
  $\frac{5}{72}$, $\frac{155}{3888}$, $\frac{2485}{93312}$, and
  $\frac{3619}{186624}$ (`six_returns`). Differencing
  $k^3 (3k - 4n) \binom{n}{k}^2 \binom{2k}{k}$ yields the exact three-term
  recurrence
  $(n + 2)^2 S_{n + 2} - (10(n + 1)(n + 2) + 3) S_{n + 1} + 9(n + 1)^2 S_n = 0$,
  which implies $(2n + 4) R_{n + 1} \le (2n + 1) R_n$, the squared polynomial
  decay $9 n^3 R_n^2 < 1$ for $n \ge 2$ (`walk_decay`), and telescoping tail
  bounds giving $\sum_{n < N} R_n \le \frac{27413}{20736} + \frac{3}{10}$
  (`walk_tail`).
* **Discrete singular averages** (`CubicXY/Green.lean`, `CubicXY/Envelope.lean`,
  `CubicXY/FoldSums.lean`, `CubicXY/Signs.lean`, `CubicXY/Integrals.lean`):
  partitioning each periodic coordinate into four arcs around $0$ and $\pi$
  gives the uniform corner bound
  $`[\mathbf{1}_{\{0 < \sqrt{w} \le b\}} / w] \le 1536 b`$ for every $b \ge 0$
  and either parity. A finite binomial envelope
  $`P_N(x) = (1 - x) \sum_{j < N} c_j x^j + c_N x^N`$ ($c_j = \binom{2j}{j} / 4^j$,
  odd $N$) satisfies $P_N(x) \ge \sqrt{1 - x}$ on $[-1, 1)$, certifying
  $[s / w] < \frac{3}{4}$, $[1 / w] < \frac{13}{12}$,
  $[s / \sqrt{w}] < 0.524$, and $[s^2 / \sqrt{w}] < 0.343$ on sufficiently
  large tori without numerical quadrature.
* **Scalar thermal duality and variable-degree test** (`CubicXY/Dual.lean`,
  `CubicXY/Tangent.lean`, `CubicXY/Polynomial.lean`, `CubicXY/Dilute.lean`,
  `CubicXY/Budget.lean`): whenever $a, B, \theta, f, v \ge 0$, $k, w, C > 0$,
  $(w a^2)^2 \le C a w B + 4 \theta^2 B^2$, and $4 f^3 C \le 27 k v^2$,
  splitting $a$ in the ratio $C : 2 \theta a$ yields
  $f a \le k B + v / \sqrt{w} + \theta f^2 / (2 k w)$ (`thermal_dual`).
  For minority density $r \in (0, \frac{1}{2}]$, put $`x_* = 1 - r`$,
  $`G_* = r x_*`$, $`Z_* = (1 - 2r)^2 - 4 G_*^2`$, and
  $`M_*(x) = 6(1 - 2 r^2 - Z_* x)`$. Choosing degree $n = 1$ ($r \ge 3/10$),
  $n = 2$ ($1/14 \le r < 3/10$), or $n = \lfloor 1/(2r) \rfloor$ ($r < 1/14$)
  with the positive part of the affine tangent test
  $`f(x) = \bigl(1 + \frac{1}{3}(\frac{4n}{x_*} + \frac{6 Z_*}{M_*(x_*)})(x - x_*)\bigr)_+`$
  satisfies $f(1) + 3 f(1/3) \le 4$ and closes the infrared budget for all
  $0 \le \theta = T / t \le r^2 / 1000$, yielding the internal bound
  $m > r / 240$ (`Test.close_strong`, hence $m > r / 300$).

## 3. Ground-state grand-canonical and canonical order and optics

* **Folded two-copy representation and neutral uniqueness**
  (`CubicXY/Fold.lean`, `CubicXY/Exchange.lean`, `CubicXY/Agreement.lean`,
  `CubicXY/Thermodynamics.lean`, `CubicXY/Pressure.lean`, `CubicXY/Gibbs.lean`):
  folding two identical copies on each site replaces reflection positivity by
  entrywise nonnegativity of folded hopping terms. Periodization costs at most
  $12 \lvert t \rvert / \ell$ per site (`thermodynamic`, `periodic`). Inside
  $(-6t, 6t)$, saturation is excluded (`interior`), all minimizers agree on
  charge-neutral local words with uniform convergence over all finite ground
  vectors (`neutral`), and finite-box Gibbs states converge both jointly and
  along the iterated fixed-box cooling limit to the unique symmetric minimizer
  (`cooling`).
* **Zero-temperature BEC, equation of state, and optical Drude weight**
  (`CubicXY/BEC.lean`, `CubicXY/Atom.lean`, `CubicXY/AtomLimit.lean`,
  `CubicXY/GroundClaims.lean`, `CubicXY/OpticalResponse.lean`,
  `CubicXY/SpectralLines.lean`):
  on a minority-side ground vector ($\mu \le 0$), the folded two-copy bound
  and double commutator give $w_p a_p^3 \le B_p M_p$ with
  $[B] \le \frac{3}{4} G_\ell$ and
  $M_p = 12 G_\ell - (\mu/t)(1 - 2 \rho_\ell) - 6 z_\ell \gamma(p)$. Applying
  the variable-degree budget on even tori gives $m > r / 300$. Uniform Fourier
  clipping and residue-class comparison on $d + 2 \mathbb{Z}^3$ remove all
  parity restrictions, identify the cofinite limit $g(x) \to m$, and extend
  uniform row-mean convergence across arbitrary ground superpositions at
  crossings (`ground_order`). Positive $m$ forbids a minimizer shared by two
  distinct fields, yielding strict monotonicity and bijectivity of
  $\mu \mapsto \partial_\mu p(t, \mu)$ onto $(0, 1)$ (`equation_of_state`) and
  the magnetization sign law (`longitudinal_sign`). A product trial gives
  $r \ge \xi / 4$ at $T = 0$, hence $m > \xi / 1200$. Odd current moments obey
  $C R^n n!$ factorial bounds and determine a unique positive-frequency limit
  $K(i\nu)$ across all axes; a sourced two-layer variational comparison proves
  $2 t r / 300^2 < 2 t m^2 / G \le D \le 2 t G$ (`optical_limit`, `ground_drude`).
* **Adjacent crossings and arbitrary canonical sequences**
  (`CubicXY/Occupied.lean`, `CubicXY/NoSkip.lean`, `CubicXY/Selection.lean`,
  `CubicXY/Canonical.lean`, `CubicXY/FieldIndependence.lean`,
  `CubicXY/CanonicalClaims.lean`):
  taking entrywise absolute values inside a fixed particle count shows every
  canonical ground vector has full support and is simple in its sector. Folding
  two coexisting ground vectors of counts $m, n$ at the same field forces
  $n \le m + 1$; connectedness of $\mathbb{R}$ then produces a supporting field
  for every count $0 \le n \le V$ (`ground_sectors`). For any admissible
  sequence $N_\ell / V \to \rho \in (0, 1)$, supporting fields converge to the
  unique matching $\mu$, transferring local convergence, zero-mode order, and
  the bare-Hamiltonian optical Drude weight (`canonical_ground`).

## 4. Zero-temperature periodic stiffness across level crossings

* **Analytic branch continuation** (`CubicXY/AnalyticRoot.lean`,
  `CubicXY/Branch.lean`, `CubicXY/LeastBranch.lean`, `CubicXY/EvenMin.lean`,
  `CubicXY/MinBranches.lean`, `CubicXY/StaticProbe.lean`):
  using sector simplicity and the finite-dimensional real-analytic implicit
  function theorem, each particle sector admits an analytic minimizing branch
  $a \mapsto (u(a), e(a))$ near $a = 0$. Evenness by complex conjugation and
  isolated zeros of analytic differences select a single winning sector in a
  two-sided neighborhood of $a = 0$ even at a level crossing, proving ordinary
  twice-differentiability of $F_\ell(a)$, equivalence with $\phi = \ell a$,
  and $0 \le \Upsilon_\ell \le K_\ell(i\nu)$ for every $\nu > 0$
  (`finite_twist`).
* **Single-anchor cyclic-line lower bound** (`CubicXY/Tag.lean`,
  `CubicXY/Tagged.lean`, `CubicXY/Anchor.lean`, `CubicXY/AnchorSums.lean`,
  `CubicXY/ClearLine.lean`, `CubicXY/ClearLimit.lean`,
  `CubicXY/GroundStiffness.lean`):
  coupling a bond $(x, x + e_k)$ to a shifted anchor $z = x - r$ in the folded
  two-copy representation produces a second-order Hessian inequality involving
  $g(r) g(r + e_k)$ and $g(r) p(r + e_k) - g(r + e_k) p(r)$. Because uniform
  Fourier clipping restricts $\{r \ne 0 : g(r) < m / 6\}$ to at most
  $1 + C^2 / (m/6)^2$ sites while there are $\ell^2$ disjoint parallel cyclic
  lines, for large $\ell$ a clear cyclic line exists; maximizing $p(r) / g(r)$
  along that cycle eliminates the mixed term and yields
  $\liminf_{\ell \to \infty} \Upsilon_\ell \ge 2 t (m / 6)^4 > 0$ in both
  grand-canonical and arbitrary canonical ensembles (`ground_stiffness`,
  `canonical_stiffness`).

## 5. Fixed positive temperature: equilibrium, order, and stiffness

* **Entropy variational principle and local sign rule**
  (`CubicXY/EntropyDual.lean`, `CubicXY/MixCost.lean`, `CubicXY/Tiling.lean`,
  `CubicXY/EntropyRate.lean`, `CubicXY/ThermalPressure.lean`,
  `CubicXY/TensorEntropy.lean`, `CubicXY/Marked.lean`, `CubicXY/Golden.lean`,
  `CubicXY/CutBound.lean`, `CubicXY/HotSign.lean`):
  the dual entropy representation $S(D) = \inf_{A = A^*} \{\log \mathrm{Tr}\, e^A - \mathrm{Tr}(DA)\}$,
  dimension-independent midpoint mixing cost $S((D_1 + D_2)/2) \le (S(D_1) + S(D_2))/2 + 3$,
  and cubic tilings establish the periodic pressure limit $p_T(\mu)$ for all
  $T > 0$ (`thermal_pressure`). On the two-copy equilibrium face, dyadic trace
  Cauchy–Schwarz and iterated finite differences of $e^{X/m}$ prove the local
  sign rule $q(E_{ij}) \ge 0$ for connected folded rows at every $T > 0$ and
  every field.
* **Strict equation of state and canonical equivalence for $0 < T \le t$**
  (`CubicXY/ThermalBlank.lean`, `CubicXY/HotEven.lean`, `CubicXY/HotReality.lean`,
  `CubicXY/HotNeutral.lean`, `CubicXY/StrictHeat.lean`, `CubicXY/HeatDensity.lean`,
  `CubicXY/Ratios.lean`, `CubicXY/BestSector.lean`, `CubicXY/LocalEquivalence.lean`):
  at $0 < T \le t$, a half-filled trial rules out frozen singly occupied rungs
  ($p_* > 0$), allowing mean-clustering iteration to remove the mobility
  condition and force neutral agreement across the equilibrium face. Finite-difference
  bond deletion at individual sites gives the strict midpoint pressure gap
  $p_\ell(\mu_1) + p_\ell(\mu_2) - 2 p_\ell((\mu_1 + \mu_2)/2) \ge T \Delta e^{-16 t / T}$,
  proving that $\partial_\mu p_T$ is a continuous strictly increasing bijection
  $\mathbb{R} \to (0, 1)$ (`thermal_equation`). Single-site insertion/removal
  bounds control $\lvert \log Z_n - \log Z_{n'} \rvert \le (1 + 32 t / T) \lvert n - n' \rvert / \delta$
  on interior densities, proving local equivalence and Legendre free-energy
  convergence for every admissible sequence $N_\ell / V \to \rho$
  (`thermal_canonical`).
* **Thermal optical response and grand-canonical BEC**
  (`CubicXY/ExpTangent.lean`, `CubicXY/ThermalCurve.lean`, `CubicXY/FilterEntries.lean`,
  `CubicXY/OddKernel.lean`, `CubicXY/HotOptics.lean`, `CubicXY/HeatMean.lean`,
  `CubicXY/HeatFourth.lean`, `CubicXY/AuxThermal.lean`, `CubicXY/GrandBEC.lean`,
  `CubicXY/GrandWidth.lean`):
  joint diagonalization of energy and particle number gives the exact exponential
  secant derivative, proving $0 \le \Upsilon_\ell \le K_\ell(i\nu)$ (`thermal_twist`)
  and a common volume-first thermal optical limit $D \in [0, 2 t G]$
  (`thermal_optics`). Applying the secant inequality to two-copy transfer
  operators $X_p = b_p^\dagger \otimes b_p$ verifies the quartic thermal mode
  inequality and the full-trace infrared sum rule $\sum_p w_p B_p \le \frac{3}{4} V G_\ell$,
  yielding `thermal_order` ($m > r / 240 > r / 300$ at $T / t \le r^2 / 1000$).
  A product-state pressure trial at density $\xi / 2$ (or $1 - \xi / 2$) gives
  $r \ge \xi / 5$ whenever $T / t \le \xi^2 / 25000$, implying $m > \xi / 1200$
  (`thermal_field_order`).
* **Number-preserving reflected trace and positive-temperature stiffness**
  (`CubicXY/MixerEntries.lean`, `CubicXY/MirrorSign.lean`, `CubicXY/MirrorBoundary.lean`,
  `CubicXY/ColorStrip.lean`, `CubicXY/SlabBound.lean`, `CubicXY/CentreGram.lean`,
  `CubicXY/OverlapCost.lean`, `CubicXY/SectorInfrared.lean`, `CubicXY/SectorAtom.lean`,
  `CubicXY/PlateClose.lean`, `CubicXY/FaceColour.lean`, `CubicXY/HotRigidity.lean`):
  reflecting the second copy by $r_z(x) = z - x$ satisfies
  $R_z A_a^{\mathsf T} R_z = A_a$ at every real Peierls phase $a$ and makes the
  folded boundary entries of $\Omega_z = \sum_{P_{\sigma\sigma}=1} \lvert \sigma, \sigma \circ r_z \rangle$
  real and nonnegative inside any single number projection $P_N$ (`MixerEntries.lean`,
  `MirrorSign.lean`). Varying opposite auxiliary phases $a \pm d$ over a short
  imaginary-time window $[-e, e]$ yields the projected infrared bound
  $\sum_p \sin^2(p_k - a) (\lVert Y_p(0) \rVert_2^2 + n_p(a)^2) \le C_I V$ at
  every real twist $a$ (`sector_infrared`). At $a = 0$ this clips nonsingular
  modes uniformly and identifies the zero-mode atom in every prescribed single
  sector (`thermal_fixed_order`). At $a = x / \sqrt{V}$, the Hilbert–Schmidt
  comparison $\lVert U_a - U_0 \rVert_2^2 \le 2 (t/T) V a^2$ isolates the zero
  mode on the axial plane $\sin p_k = 0$ (both $0$ and $\pi$ planes for even
  $\ell$) while the mesh gap $\lvert \sin(p_k - a) \rvert \ge 1/\ell$ controls
  its complement via `sector_infrared`, driving the averaged colour test below
  $-\eta \sqrt{V}$ and forcing $\liminf_{\ell \to \infty} \Upsilon_\ell > 0$
  and $D > 0$ (`thermal_field_stiffness`, `thermal_fixed_stiffness`).

## 6. Moving pairs, off-diagonal minimum, and single macroscopic mode

(`CubicXY/BlockState.lean`, `CubicXY/Stripe.lean`, `CubicXY/SwitchTorus.lean`,
`CubicXY/SwitchEntropy.lean`, `CubicXY/SwitchLimit.lean`, `CubicXY/TwoStep.lean`,
`CubicXY/Far.lean`, `CubicXY/PairFloor.lean`, `CubicXY/RowWindow.lean`,
`CubicXY/Spatial.lean`):
removing off-diagonal sector coherences at ground crossings preserves all
neutral words and renders finite correlations real and nonnegative. For any
escaping displacement sequence $z_\ell$ (largest cyclic coordinate distance
$d \to \infty$), permuting two translated copies across alternating strips
$\chi(j) = \lfloor j/d \rfloor \bmod 2$ cuts at most $2/d$ of nearest-neighbor
bonds while switching $(0, z_\ell)$ with probability at least $1/2$. Limiting
joint equilibria satisfy $g_\ell(z_\ell + e_i) - g_\ell(z_\ell - e_i) \to 0$;
positivity of the zero-mode-subtracted Fourier spectrum on dilated finite
samples $x_j = 2 R j e_1$ forces $g_\ell(z_\ell) \to m$. The antisymmetric
folded hop gives $g(v) \ge m$ at every fixed $v \ne 0$, fixing the off-diagonal
minimum limit to $m$ and bounding $\lVert \sum_y g_\ell(x, y) f(y) \rVert < \varepsilon V$
on zero-sum vectors with $\lVert f \rVert_\infty \le 1$ (`ground_distances`,
`canonical_distances`, `thermal_distances`, `thermal_fixed_distances`).
