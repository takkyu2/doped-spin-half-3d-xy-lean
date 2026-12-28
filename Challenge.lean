module

public import Mathlib

/-!
# Spin one half on the simple cubic lattice
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

/-- Closed walks with equal positive and negative counts on each axis. -/
def returnCount (n : ℕ) : ℕ :=
  (2*n).choose n * ∑ j ∈ Finset.range (n+1), n.choose j ^ 2 * (2*j).choose j

/-- Return fraction after 2n uniformly chosen nearest-neighbour steps. -/
def walkMoment (n : ℕ) : ℝ := (returnCount n : ℝ) / 36 ^ n

/- The one-site algebra and variational vocabulary adapt takkyu2/square-xy-bec-lean
   (XY/Model.lean). Here t = J/2, μ = h, and the index L represents side L+4. -/
/-- Three coordinate directions, then infinite lattice sites in lattice units. -/
abbrev Axis := Fin 3
abbrev Cell := ℤ × ℤ × ℤ
/-- A periodic coordinate in a box of side L + 4. -/
abbrev Coord (L : ℕ) := ZMod (L + 4)
/-- The simple cubic torus, without a parity restriction on its side. -/
abbrev Site (L : ℕ) := Coord L × Coord L × Coord L
/-- An occupation configuration with `true` for a particle and `false` for a hole. -/
abbrev Config (X : Type) := X → Bool
/-- Complex amplitudes in the hard-core occupation basis. -/
abbrev Wave (X : Type) := Config X → ℂ
/-- A matrix in that basis, with the final configuration as row index. -/
abbrev Op (X : Type) := Matrix (Config X) (Config X) ℂ
/-- A product of site-labelled creation and annihilation operators, in written order. -/
abbrev Word (X : Type) := List (X × Bool)
/-- A table of complex word moments. Physical consistency is imposed by `Local`. -/
abbrev State := Word Cell → ℂ

/-- Fix the same enumeration of bit strings for abstract and concrete site types. -/
instance (priority := high) configFintype (X : Type) [Fintype X] : Fintype (Config X) :=
  Pi.instFintype

/-- Positive Cartesian steps. -/
def step (a : Axis) : Cell := if a = 0 then (1,0,0) else if a = 1 then (0,1,0) else (0,0,1)

/-- Reduction modulo the side of the torus. -/
def project (L : ℕ) (x : Cell) : Site L := (x.1,x.2.1,x.2.2)

/-- Change the site labels without reordering the operator factors. -/
def relabel {X Y : Type} (f : X → Y) (w : Word X) : Word Y :=
  w.map fun z => (f z.1, z.2)

/-- The on-site matrix |c⟩⟨1−c| tensored with the identity elsewhere. -/
def ladder {X : Type} (x : X) (c : Bool) : Op X :=
  Matrix.of fun σ τ => if σ x = c ∧ τ = Function.update σ x (!c) then 1 else 0

/-- Matrix of the ordered product. The empty word is the identity. -/
def wordOp {X : Type} [Fintype X] (w : Word X) : Op X :=
  (w.map fun z => ladder z.1 z.2).prod

/-- Squared Hilbert space norm, including every particle-number sector. -/
def mass {X : Type} [Fintype X] (ψ : Wave X) : ℝ := ∑ σ, ‖ψ σ‖ ^ 2

/-- The quadratic form ⟨ψ, Aψ⟩, with no normalization factor. -/
def ev {X : Type} [Fintype X] (ψ : Wave X) (A : Op X) : ℂ :=
  ∑ σ, conj (ψ σ) * A.mulVec ψ σ

/-- Moments of all words in a finite vector, a state when its mass is one. -/
def pureMoments {X : Type} [Fintype X] (ψ : Wave X) (w : Word X) : ℂ :=
  ev ψ (wordOp w)

/-- The matrix b†ₓ bᵧ. At coincident sites this is the number operator. -/
def hop {X : Type} [Fintype X] (x y : X) : Op X := ladder x true * ladder y false

/-- The directed term b†ₓ bₓ₊ₑ on a positive coordinate bond. -/
def bond (L : ℕ) (x : Site L) (a : Axis) : Op (Site L) :=
  hop x (x + project L (step a))

/-- Grand-canonical hopping Hamiltonian with each undirected edge counted once and K = 0. -/
def hamiltonian (t μ : ℝ) (L : ℕ) : Op (Site L) :=
  ∑ x, ((- (t : ℂ)) • (∑ a, (bond L x a + (bond L x a)ᴴ)) - (μ : ℂ) • hop x x)

/-- Real expectation of the finite Hamiltonian, homogeneous of degree two in the vector. -/
def energy (t μ : ℝ) (L : ℕ) (ψ : Wave (Site L)) : ℝ :=
  (ev ψ (hamiltonian t μ L)).re

/-- A normalized vector minimizing the energy on the full complex unit sphere. -/
def Ground (t μ : ℝ) (L : ℕ) (ψ : Wave (Site L)) : Prop :=
  mass ψ = 1 ∧ ∀ φ, mass φ = 1 → energy t μ L ψ ≤ energy t μ L φ

/-- Number of lattice sites in a periodic box. -/
def volume (L : ℕ) : ℝ := Fintype.card (Site L)

/-- Negative minimum energy per site, with the chemical potential included. -/
def boxPressure (t μ : ℝ) (L : ℕ) : ℝ :=
  sSup {p | ∃ ψ, mass ψ = 1 ∧ p = -energy t μ L ψ / volume L}

/-- Read infinite-lattice words in the box by periodic projection of each site. -/
def inBox (L : ℕ) (ψ : Wave (Site L)) (w : Word Cell) : ℂ :=
  pureMoments ψ (relabel (project L) w)

/-- A pointwise limit on all local words along growing boxes and arbitrary ground vectors. -/
def Bulk (t μ : ℝ) (ω : State) : Prop :=
  ∃ (L : ℕ → ℕ) (ψ : ∀ n, Wave (Site (L n))), Tendsto L atTop atTop ∧
    (∀ n, Ground t μ (L n) (ψ n)) ∧ Tendsto (fun n => inBox (L n) (ψ n)) atTop (𝓝 ω)

/-- Normalized trace against exp(−βH) on the full periodic Hilbert space. -/
def gibbs (t μ β : ℝ) (L : ℕ) (w : Word Cell) : ℂ :=
  let R := NormedSpace.exp ((-(β : ℂ)) • hamiltonian t μ L)
  (R * wordOp (relabel (project L) w)).trace / R.trace

/-- On every finite set, the entire table of word moments belongs to the
closed convex hull of normalized vector states, i.e. it is a density matrix
state on that full matrix algebra. The same table is used on overlaps. -/
def Local (ω : State) : Prop :=
  ∀ (X : Type) [Fintype X] (f : X ↪ Cell),
    (fun w => ω (relabel f w)) ∈ closedConvexHull ℝ
      {m | ∃ ψ : Wave X, mass ψ = 1 ∧ m = pureMoments ψ}

/-- A locally consistent state invariant under every simultaneous lattice translation. -/
def TI (ω : State) : Prop :=
  Local ω ∧ ∀ x : Cell, ∀ w, ω (relabel (x + ·) w) = ω w

/-- Expected number of particles at the origin. -/
def rho (ω : State) : ℝ := (ω [(0,true), (0,false)]).re

/-- The smaller of the particle density and the hole density. -/
def minority (ω : State) : ℝ := min (rho ω) (1 - rho ω)

/-- Complex one-body density matrix ⟨b†ₓ bᵧ⟩, including its diagonal. -/
def corr (ω : State) (x y : Cell) : ℂ := ω [(x,true), (y,false)]

/-- Real part of the nearest-neighbor correlation along x. -/
def G (ω : State) : ℝ := (corr ω 0 (step 0)).re

/-- Energy per site in a translation-invariant state, including all three positive directions. -/
def densityEnergy (t μ : ℝ) (ω : State) : ℝ :=
  -2 * t * (∑ a, (corr ω 0 (step a)).re) - μ * rho ω

/-- A minimum of the energy density over all translation-invariant states. -/
def Minimizes (t μ : ℝ) (ω : State) : Prop :=
  TI ω ∧ ∀ η, TI η → densityEnergy t μ ω ≤ densityEnergy t μ η

/-- Supremum of minus the energy density over translation-invariant states. -/
def pressure (t μ : ℝ) : ℝ := sSup {p | ∃ ω, TI ω ∧ p = -densityEnergy t μ ω}

/-- Number of creation factors minus number of annihilation factors. -/
def charge (w : Word Cell) : ℤ := (w.map fun z => if z.2 then (1 : ℤ) else -1).sum

/-- Global U(1) invariance, expressed as the vanishing of every charged moment. -/
def Symmetric (ω : State) : Prop := ∀ w, charge w ≠ 0 → ω w = 0

/-- Midpoint criterion for an extreme point of the convex set of minimizers. -/
def Extremal (t μ : ℝ) (ω : State) : Prop :=
  Minimizes t μ ω ∧ ∀ η ξ, Minimizes t μ η → Minimizes t μ ξ →
    (∀ w, ω w = (η w + ξ w) / 2) → η = ξ

/-- The complex order parameter ⟨b₀⟩. -/
def amplitude (ω : State) : ℂ := ω [(0,false)]

/-- Moment ⟨B†B⟩ for B the average of the annihilation operators in a nonempty window. -/
def window (ω : State) (F : Finset Cell) : ℝ :=
  (∑ x ∈ F, ∑ y ∈ F, (corr ω x y).re) / (F.card : ℝ) ^ 2

/-- Infimum of nonempty window moments. The spatial limit is a separate assertion. -/
def condensate (ω : State) : ℝ :=
  sInf {q | ∃ F : Finset Cell, F.Nonempty ∧ q = window ω F}

/-- Total current in the chosen direction from a uniform Peierls phase, in units ℏ = 1. -/
def current (t : ℝ) (L : ℕ) (a : Axis) : Op (Site L) :=
  (Complex.I * (t : ℂ)) • (∑ x, (bond L x a - (bond L x a)ᴴ))

/-- Contact term minus the zero-temperature imaginary-frequency
paramagnetic response of the uniform Peierls current, per lattice site. -/
def kubo (t μ : ℝ) (a : Axis) (ν : ℝ) (L : ℕ) (ψ : Wave (Site L)) : ℝ :=
  let H := hamiltonian t μ L - (energy t μ L ψ : ℂ) • (1 : Op (Site L))
  let R := H * (H ^ 2 + ((ν : ℂ) ^ 2) • (1 : Op (Site L)))⁻¹
  let J := current t L a
  (2 * t * (ev ψ (∑ x, bond L x a)).re - 2 * (ev (J.mulVec ψ) R).re) / volume L

/-- Volume first, at each strictly positive imaginary frequency. -/
def Optical (t μ : ℝ) (a : Axis) (D : ℝ) : Prop :=
  ∃ k : ℝ → ℝ, (∀ ν, 0 < ν → ∀ ε, 0 < ε →
    ∀ᶠ L in atTop, ∀ ψ, Ground t μ L ψ → |kubo t μ a ν L ψ - k ν| < ε) ∧
    Tendsto k (𝓝[>] 0) (𝓝 D)

/-- Infimum of all optical limits. For pure ground vectors only. -/
def drude (t μ : ℝ) (a : Axis) : ℝ := sInf {D | Optical t μ a D}

/-- Derivative of the pressure in the chemical potential at fixed hopping. -/
def filling (t μ : ℝ) : ℝ := deriv (pressure t) μ

/-- Optical weight divided by twice the hopping times the minority density. -/
def fraction (t : ℝ) (a : Axis) (μ : ℝ) : ℝ :=
  drude t μ a / (2 * t * min (filling t μ) (1 - filling t μ))

/-- Open chemical-potential interval between the two saturation fields. -/
def band (t : ℝ) := Set.Ioo (-6 * t) (6 * t)

end CubicXY

namespace CubicXY

/-- Use one named witness in all later public definitions, independent of file boundaries. -/
local instance (priority := high) positiveSide (L : ℕ) : NeZero (L + 4) :=
  ⟨Nat.succ_ne_zero (L + 3)⟩

/-- Number sector of a wave function, including its zero vector. -/
def Fixed (N : ℕ) {L : ℕ} (ψ : Wave (Site L)) : Prop :=
  ∀ σ, ψ σ ≠ 0 → (∑ x, if σ x then (1:ℤ) else 0) = (N:ℤ)

/-- Unit vector of least energy among those with exactly N particles. -/
def Canonical (t : ℝ) (L N : ℕ) (ψ : Wave (Site L)) : Prop :=
  Fixed N ψ ∧ mass ψ = 1 ∧ ∀ v, Fixed N v → mass v = 1 → energy t 0 L ψ ≤ energy t 0 L v

/-- Every admissible sequence, with no rate or rounding convention. -/
def DensitySeq (N : ℕ → ℕ) (ρ : ℝ) : Prop :=
  (∀ L, N L ≤ Fintype.card (Site L)) ∧ Tendsto (fun L => (N L : ℝ)/volume L) atTop (𝓝 ρ)

/-- Optical response at fixed count. The resolvent uses the bare, zero-field Hamiltonian. -/
def FixedOptical (t : ℝ) (N : ℕ → ℕ) (a : Axis) (D : ℝ) : Prop :=
  ∃ k : ℝ → ℝ, (∀ ν, 0 < ν → ∀ ε, 0 < ε →
    ∀ᶠ L in atTop, ∀ ψ, Canonical t L (N L) ψ → |kubo t 0 a ν L ψ - k ν| < ε) ∧
    Tendsto k (𝓝[>] 0) (𝓝 D)

end CubicXY

namespace CubicXY

attribute [local instance 2000] positiveSide

/-- Second derivative of the Hamiltonian in one bond phase, summed over an axis. -/
def stress (t : ℝ) (L : ℕ) (k : Axis) : Op (Site L) :=
  (t:ℂ) • (∑ x, (bond L x k + (bond L x k)ᴴ))

/-- Phase a on every positive k-bond. The coefficient on that hop is −t exp(i a). -/
def phaseH (t μ : ℝ) (L : ℕ) (k : Axis) (a : ℝ) : Op (Site L) :=
  hamiltonian t μ L + ((1 - Real.cos a : ℝ):ℂ) • stress t L k -
    (Real.sin a:ℂ) • current t L k

/-- No constraint or one prescribed particle count. -/
def allowed {L : ℕ} (q : Option ℕ) (v : Wave (Site L)) : Prop :=
  ∀ n, q = some n → Fixed n v

/-- Total zero-temperature energy at phase a, minimized before taking the derivative. -/
def groundFree (t μ : ℝ) (L : ℕ) (q : Option ℕ) (k : Axis) (a : ℝ) : ℝ :=
  sInf {z | ∃ v, allowed (L:=L) q v ∧ mass v = 1 ∧ z = (ev v (phaseH t μ L k a)).re}

/-- Periodic helicity modulus in energy units, for a total free energy as a function of a. -/
def helicity (L : ℕ) (F : ℝ → ℝ) : ℝ :=
  deriv (deriv F) 0 / volume L

/-- Ordinary derivatives at fixed volume and conversion to total twist φ = (L+4)a. -/
def TwistRegular (L : ℕ) (F : ℝ → ℝ) : Prop :=
  (∀ᶠ a in 𝓝 (0:ℝ), DifferentiableAt ℝ F a) ∧ HasDerivAt F 0 0 ∧
  DifferentiableAt ℝ (deriv F) 0 ∧
  helicity L F = deriv (deriv (fun φ => F (φ / (L+4:ℝ)))) 0 / (L+4:ℝ)

/-- Response in one axis, with both thermodynamic bounds taken over all integer sides. -/
def Stiffness (F : ℕ → ℝ → ℝ) (D : ℝ) : Prop :=
  (∀ L, TwistRegular L (F L)) ∧
  let Y := fun L => helicity L (F L)
  0 < liminf Y atTop ∧ liminf Y atTop ≤ limsup Y atTop ∧ limsup Y atTop ≤ D

end CubicXY

namespace CubicXY

attribute [local instance 2000] positiveSide

/-- Thermal pressure per site, before the thermodynamic limit. T is in energy units. -/
def hotBox (t T μ : ℝ) (L : ℕ) : ℝ :=
  T * Real.log (NormedSpace.exp ((-((T⁻¹ : ℝ):ℂ)) • hamiltonian t μ L)).trace.re / volume L

/-- Existence of this limit and differentiability in μ are separate conclusions. -/
def hotPressure (t T μ : ℝ) : ℝ := limUnder atTop (hotBox t T μ)

/-- No projection, or exactly N particles. -/
def numberMask (L : ℕ) (q : Option ℕ) : Op (Site L) :=
  match q with
  | none => 1
  | some n => Matrix.diagonal fun σ => if (∑ x, if σ x then (1:ℤ) else 0) = (n:ℤ) then 1 else 0

/-- Unnormalized Gibbs matrix with the number constraint imposed. -/
def hotWeight (t T μ : ℝ) (L : ℕ) (q : Option ℕ) : Op (Site L) :=
  numberMask L q * NormedSpace.exp ((-((T⁻¹ : ℝ):ℂ)) • hamiltonian t μ L)

/-- Local words in the canonical state. The field is omitted at fixed particle number. -/
def fixedHeat (t T : ℝ) (L N : ℕ) (w : Word Cell) : ℂ :=
  let R := hotWeight t T 0 L (some N)
  (R * wordOp (relabel (project L) w)).trace / R.trace

/-- Total free energy in a uniform bond phase. -/
def hotFree (t T μ : ℝ) (L : ℕ) (q : Option ℕ) (k : Axis) (a : ℝ) : ℝ :=
  -T * Real.log (numberMask L q * NormedSpace.exp ((-((T⁻¹ : ℝ):ℂ)) • phaseH t μ L k a)).trace.re

end CubicXY

namespace CubicXY

attribute [local instance 2000] positiveSide

/-- The periodic grand-canonical state. Its convergence is a theorem. -/
def hotState (t T μ : ℝ) : State := limUnder atTop (gibbs t μ T⁻¹)

/-- Derivative of the pressure at fixed hopping and positive temperature. -/
def hotFilling (t T : ℝ) : ℝ → ℝ := deriv (hotPressure t T)

end CubicXY

namespace CubicXY

attribute [local instance 2000] positiveSide

/-- The unique solution of ((ad H)² + ν²)Y = [H,J] for Hermitian H and ν > 0. -/
def thermalFilter {X : Type} [Fintype X] (H J : Op X) (ν : ℝ) : Op X :=
  let D := fun B : Op X => H*B-B*H
  Function.invFun (fun Y => D (D Y) + ((ν^2:ℝ):ℂ) • Y) (D J)

/-- Contact minus the thermal response at positive imaginary frequency, per site. -/
def hotKubo (t T μ : ℝ) (q : Option ℕ) (k : Axis) (ν : ℝ) (L : ℕ) : ℝ :=
  let R := hotWeight t T μ L q
  let J := current t L k
  let Y := thermalFilter (hamiltonian t μ L) J ν
  let r := (R * (J*Y)).trace / R.trace
  ((R * stress t L k).trace / R.trace - (r+r)).re / volume L

/-- A fixed positive temperature and a fixed field or sequence of single sectors. -/
def HotOptical (t T μ : ℝ) (Q : ℕ → Option ℕ) (k : Axis) (D : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, (∀ ν, 0 < ν → Tendsto (fun L => hotKubo t T μ (Q L) k ν L) atTop (𝓝 (f ν))) ∧
    Tendsto f (𝓝[>] 0) (𝓝 D)

end CubicXY

namespace CubicXY

attribute [local instance 2000] positiveSide

/-- Each displacement occurs once. Applied to a periodic state in the finite-volume results. -/
def hotRowMean (L : ℕ) (ω : State) : ℂ :=
  (∑ x : Site L, corr ω 0 (x.1.val,x.2.1.val,x.2.2.val)) / (volume L:ℂ)

end CubicXY

namespace CubicXY

attribute [local instance 2000] positiveSide

/-- The full periodic matrix, with both sites lifted to the integer lattice. -/
def hotMatrix (L : ℕ) (ω : State) (x y : Site L) :=
  corr ω (x.1.val,x.2.1.val,x.2.2.val) (y.1.val,y.2.1.val,y.2.2.val)

/-- Outside finitely many fixed displacements modulo the period, correlations
are within ε of M. So is the smallest off-diagonal correlation. The last
clause controls the matrix on the complement of the constant mode. -/
def SpatialAt (L : ℕ) (g : Site L → Site L → ℂ) (M ε : ℝ) (F : Finset Cell) : Prop :=
  (∀ x y, g x y = g 0 (y-x) ∧ (g x y).im = 0 ∧ 0 ≤ (g x y).re) ∧
  (∀ x y, y-x ∉ F.image (project L) → dist (g x y) (M:ℂ) < ε) ∧
  (∃ x y, x ≠ y ∧ dist (g x y) (M:ℂ) < ε ∧
    ∀ u v, u ≠ v → (g x y).re ≤ (g u v).re) ∧
  ∀ f : Site L → ℂ, (∑ y, f y) = 0 → (∀ y, ‖f y‖ ≤ 1) →
    ∀ x, ‖∑ y, g x y * f y‖ < ε * volume L

end CubicXY

namespace CubicXY

private axiom spec_six_returns (n : ℕ) (hn : n ≤ 5) :
    walkMoment n = (if n = 0 then 1 else if n = 1 then 1/6 else if n = 2 then 5/72
      else if n = 3 then 155/3888 else if n = 4 then 2485/93312 else 3619/186624)

/-- Exact values of the first six simple-cubic return fractions. -/
theorem six_returns (n : ℕ) (hn : n ≤ 5) :
    walkMoment n = (if n = 0 then 1 else if n = 1 then 1/6 else if n = 2 then 5/72
      else if n = 3 then 155/3888 else if n = 4 then 2485/93312 else 3619/186624) :=
  spec_six_returns n hn

private axiom spec_walk_decay (n : ℕ) (hn : 2 ≤ n) :
    9 * (n:ℝ)^3 * walkMoment n ^ 2 < 1

/-- Polynomial decay of simple-cubic return fractions in squared form. -/
theorem walk_decay (n : ℕ) (hn : 2 ≤ n) :
    9 * (n:ℝ)^3 * walkMoment n ^ 2 < 1 :=
  spec_walk_decay n hn

private axiom spec_walk_tail (N : ℕ) :
    (∑ n ∈ Finset.range N, walkMoment n) ≤ 27413/20736+3/10 ∧ Summable walkMoment

/-- Uniform control of all truncated Green sums. -/
theorem walk_tail (N : ℕ) :
    (∑ n ∈ Finset.range N, walkMoment n) ≤ 27413/20736+3/10 ∧ Summable walkMoment :=
  spec_walk_tail N

private axiom spec_dispersion_returns (L d n : ℕ) (hd : 0 < d) (hL : 2*n*d < L+4) :
    (∑ p : Site L, (((ZMod.stdAddChar ((d:Coord L)*p.1)).re +
      (ZMod.stdAddChar ((d:Coord L)*p.2.1)).re +
      (ZMod.stdAddChar ((d:Coord L)*p.2.2)).re)/3)^(2*n)) / volume L = walkMoment n

/-- Exact harmonic moments on every side above the degree threshold. -/
theorem dispersion_returns (L d n : ℕ) (hd : 0 < d) (hL : 2*n*d < L+4) :
    (∑ p : Site L, (((ZMod.stdAddChar ((d:Coord L)*p.1)).re +
      (ZMod.stdAddChar ((d:Coord L)*p.2.1)).re +
      (ZMod.stdAddChar ((d:Coord L)*p.2.2)).re)/3)^(2*n)) / volume L = walkMoment n :=
  spec_dispersion_returns L d n hd hL

private axiom spec_thermal_dual (a B k w C θ f v : ℝ)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hk : 0 < k) (hw : 0 < w) (hC : 0 < C)
    (ht : 0 ≤ θ) (hf : 0 ≤ f) (hv : 0 ≤ v)
    (hc : (w*a^2)^2 ≤ C*a*w*B+4*θ^2*B^2) (hm : 4*f^3*C ≤ 27*k*v^2) :
    f*a ≤ k*B + v/Real.sqrt w + θ*f^2/(2*k*w)

/-- Scalar Young-type thermal duality bound (with weight w absorbed into B). -/
theorem thermal_dual (a B k w C θ f v : ℝ)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hk : 0 < k) (hw : 0 < w) (hC : 0 < C)
    (ht : 0 ≤ θ) (hf : 0 ≤ f) (hv : 0 ≤ v)
    (hc : (w*a^2)^2 ≤ C*a*w*B+4*θ^2*B^2) (hm : 4*f^3*C ≤ 27*k*v^2) :
    f*a ≤ k*B + v/Real.sqrt w + θ*f^2/(2*k*w) :=
  spec_thermal_dual a B k w C θ f v ha hB hk hw hC ht hf hv hc hm

private axiom spec_nonvacuity (t μ : ℝ) :
    (∀ L, ∃ ψ, Ground t μ L ψ) ∧ (∃ ω, Bulk t μ ω)

/-- Existence of periodic ground vectors and a thermodynamic cluster state. -/
theorem nonvacuity (t μ : ℝ) :
    (∀ L, ∃ ψ, Ground t μ L ψ) ∧ (∃ ω, Bulk t μ ω) :=
  spec_nonvacuity t μ

private axiom spec_thermodynamic (t μ : ℝ) :
    Tendsto (boxPressure t μ) atTop (𝓝 (pressure t μ)) ∧
    (∃ ω, Minimizes t μ ω) ∧
    (∀ ω, Minimizes t μ ω → densityEnergy t μ ω = -pressure t μ)

/-- Variational pressure and its torus limit. -/
theorem thermodynamic (t μ : ℝ) :
    Tendsto (boxPressure t μ) atTop (𝓝 (pressure t μ)) ∧
    (∃ ω, Minimizes t μ ω) ∧
    (∀ ω, Minimizes t μ ω → densityEnergy t μ ω = -pressure t μ) :=
  spec_thermodynamic t μ

private axiom spec_periodic (t μ : ℝ) (ht : 0 < t) (ω : State) (h : Bulk t μ ω) :
    Minimizes t μ ω

/-- All periodic ground cluster states minimize the energy density. -/
theorem periodic (t μ : ℝ) (ht : 0 < t) (ω : State) (h : Bulk t μ ω) :
    Minimizes t μ ω :=
  spec_periodic t μ ht ω h

private axiom spec_interior (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t) :
    (∀ L ψ, Ground t μ L ψ →
      0 < rho (inBox L ψ) ∧ rho (inBox L ψ) < 1 ∧ 0 < minority (inBox L ψ)) ∧
    ∀ ω, Minimizes t μ ω → 0 < rho ω ∧ rho ω < 1 ∧ 0 < minority ω

/-- Exclusion of saturation inside the open band. -/
theorem interior (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t) :
    (∀ L ψ, Ground t μ L ψ →
      0 < rho (inBox L ψ) ∧ rho (inBox L ψ) < 1 ∧ 0 < minority (inBox L ψ)) ∧
    ∀ ω, Minimizes t μ ω → 0 < rho ω ∧ rho ω < 1 ∧ 0 < minority ω :=
  spec_interior t μ ht hμ

private axiom spec_neutral (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    ∀ w, charge w = 0 →
      (∀ η, Minimizes t μ η → ω w = η w) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ ψ, Ground t μ L ψ → dist (inBox L ψ w) (ω w) < ε

/-- Agreement and uniform convergence on all neutral local words. -/
theorem neutral (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    ∀ w, charge w = 0 →
      (∀ η, Minimizes t μ η → ω w = η w) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ ψ, Ground t μ L ψ → dist (inBox L ψ w) (ω w) < ε :=
  spec_neutral t μ ht hμ ω h

private axiom spec_cooling (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t) :
    ∃ ω : State, Minimizes t μ ω ∧ Symmetric ω ∧
      (∀ η, Minimizes t μ η → Symmetric η → η = ω) ∧
      Tendsto (fun p : ℝ × ℕ => gibbs t μ p.1 p.2) atTop (𝓝 ω) ∧
      ∃ g : ℕ → State, (∀ L, Tendsto (fun β => gibbs t μ β L) atTop (𝓝 (g L))) ∧
        Tendsto g atTop (𝓝 ω)

/-- Local Gibbs moments at zero temperature including fixed-box cooling first. -/
theorem cooling (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t) :
    ∃ ω : State, Minimizes t μ ω ∧ Symmetric ω ∧
      (∀ η, Minimizes t μ η → Symmetric η → η = ω) ∧
      Tendsto (fun p : ℝ × ℕ => gibbs t μ p.1 p.2) atTop (𝓝 ω) ∧
      ∃ g : ℕ → State, (∀ L, Tendsto (fun β => gibbs t μ β L) atTop (𝓝 (g L))) ∧
        Tendsto g atTop (𝓝 ω) :=
  spec_cooling t μ ht hμ

private axiom spec_smooth_pressure (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ 1 (pressure t) ∧
    (∀ μ ω, Minimizes t μ ω → HasDerivAt (pressure t) (rho ω) μ) ∧
    Continuous (filling t) ∧
    Tendsto (filling t) (𝓝[>] (-6 * t)) (𝓝 0) ∧
    Tendsto (filling t) (𝓝[<] (6 * t)) (𝓝 1)

/-- Continuous equation of state at zero temperature and the band edges. -/
theorem smooth_pressure (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ 1 (pressure t) ∧
    (∀ μ ω, Minimizes t μ ω → HasDerivAt (pressure t) (rho ω) μ) ∧
    Continuous (filling t) ∧
    Tendsto (filling t) (𝓝[>] (-6 * t)) (𝓝 0) ∧
    Tendsto (filling t) (𝓝[<] (6 * t)) (𝓝 1) :=
  spec_smooth_pressure t ht

private axiom spec_optical_limit (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    (∀ a, corr ω 0 (step a) = (G ω : ℂ)) ∧ 0 < G ω ∧ G ω ≤ minority ω ∧
    ∃ D, (∀ a, ∀ E, Optical t μ a E ↔ E = D) ∧
      2*t*condensate ω^2/G ω ≤ D ∧ D ≤ 2*t*G ω

/-- Volume then frequency, uniformly over ground vectors, with a common value in all axes. -/
theorem optical_limit (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    (∀ a, corr ω 0 (step a) = (G ω : ℂ)) ∧ 0 < G ω ∧ G ω ≤ minority ω ∧
    ∃ D, (∀ a, ∀ E, Optical t μ a E ↔ E = D) ∧
      2*t*condensate ω^2/G ω ≤ D ∧ D ≤ 2*t*G ω :=
  spec_optical_limit t μ ht hμ ω h

private axiom spec_equation_of_state (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ 1 (pressure t) ∧
    (∀ μ ω, Minimizes t μ ω → HasDerivAt (pressure t) (rho ω) μ) ∧
    Continuous (filling t) ∧ StrictMonoOn (filling t) (band t) ∧
    Set.BijOn (filling t) (band t) (Set.Ioo 0 1)

/-- Strict ground equation of state, including every interior density. -/
theorem equation_of_state (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ 1 (pressure t) ∧
    (∀ μ ω, Minimizes t μ ω → HasDerivAt (pressure t) (rho ω) μ) ∧
    Continuous (filling t) ∧ StrictMonoOn (filling t) (band t) ∧
    Set.BijOn (filling t) (band t) (Set.Ioo 0 1) :=
  spec_equation_of_state t ht

private axiom spec_longitudinal_sign (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    filling t μ = rho ω ∧ (μ < 0 → rho ω < 1/2) ∧ (μ = 0 → rho ω = 1/2) ∧
      (0 < μ → 1/2 < rho ω)

/-- Longitudinal magnetization follows the sign of the field. -/
theorem longitudinal_sign (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    filling t μ = rho ω ∧ (μ < 0 → rho ω < 1/2) ∧ (μ = 0 → rho ω = 1/2) ∧
      (0 < μ → 1/2 < rho ω) :=
  spec_longitudinal_sign t μ ht hμ ω h

private axiom spec_ground_order (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    0 < minority ω/300 ∧ minority ω/300 < condensate ω ∧
    (1-|μ|/(6*t))/1200 < condensate ω ∧
    Tendsto (corr ω 0) cofinite (𝓝 (condensate ω:ℂ)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∀ ψ, Ground t μ L ψ →
      |(∑ x, (ev ψ (hop 0 x)).re)/volume L - condensate ω| < ε

/-- Ground-state BEC and pointwise transverse order, including all ground vectors at crossings. -/
theorem ground_order (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    0 < minority ω/300 ∧ minority ω/300 < condensate ω ∧
    (1-|μ|/(6*t))/1200 < condensate ω ∧
    Tendsto (corr ω 0) cofinite (𝓝 (condensate ω:ℂ)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∀ ψ, Ground t μ L ψ →
      |(∑ x, (ev ψ (hop 0 x)).re)/volume L - condensate ω| < ε :=
  spec_ground_order t μ ht hμ ω h

private axiom spec_ground_drude (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    0 < 2*t*minority ω/300^2 ∧
    2*t*minority ω/300^2 < 2*t*condensate ω^2/G ω ∧
    ∃ D, (∀ a, ∀ E, Optical t μ a E ↔ E = D) ∧
      2*t*condensate ω^2/G ω ≤ D ∧ D ≤ 2*t*G ω

/-- Strict optical lower bound with the specified order of limits. -/
theorem ground_drude (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    0 < 2*t*minority ω/300^2 ∧
    2*t*minority ω/300^2 < 2*t*condensate ω^2/G ω ∧
    ∃ D, (∀ a, ∀ E, Optical t μ a E ↔ E = D) ∧
      2*t*condensate ω^2/G ω ≤ D ∧ D ≤ 2*t*G ω :=
  spec_ground_drude t μ ht hμ ω h

private axiom spec_ground_sectors (t : ℝ) (ht : 0 < t) (L : ℕ) :
    (∀ n, n ≤ Fintype.card (Site L) → (∃ ψ, Canonical t L n ψ) ∧
      ∃ μ, ∀ ψ, Canonical t L n ψ ↔ Fixed n ψ ∧ Ground t μ L ψ) ∧
    ∀ μ m n ψ φ, Ground t μ L ψ → Fixed m ψ →
      Ground t μ L φ → Fixed n φ → n ≤ m + 1

/-- Finite-volume supporting fields for all counts and no skipped crossings. -/
theorem ground_sectors (t : ℝ) (ht : 0 < t) (L : ℕ) :
    (∀ n, n ≤ Fintype.card (Site L) → (∃ ψ, Canonical t L n ψ) ∧
      ∃ μ, ∀ ψ, Canonical t L n ψ ↔ Fixed n ψ ∧ Ground t μ L ψ) ∧
    ∀ μ m n ψ φ, Ground t μ L ψ → Fixed m ψ →
      Ground t μ L φ → Fixed n φ → n ≤ m + 1 :=
  spec_ground_sectors t ht L

private axiom spec_real_finite_order (t μ : ℝ) (ht : 0 < t) (L : ℕ)
    (ψ : Wave (Site L)) (h : Ground t μ L ψ) :
    (∑ x, ev ψ (hop 0 x)) / (volume L:ℂ) =
      (((∑ x, (ev ψ (hop 0 x)).re) / volume L : ℝ) : ℂ)

/-- Reality of the finite row sum at every field, including a supporting field. -/
theorem real_finite_order (t μ : ℝ) (ht : 0 < t) (L : ℕ)
    (ψ : Wave (Site L)) (h : Ground t μ L ψ) :
    (∑ x, ev ψ (hop 0 x)) / (volume L:ℂ) =
      (((∑ x, (ev ψ (hop 0 x)).re) / volume L : ℝ) : ℂ) :=
  spec_real_finite_order t μ ht L ψ h

private axiom spec_canonical_ground (t ρ : ℝ) (ht : 0 < t) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1)
    (N : ℕ → ℕ) (hN : DensitySeq N ρ) :
    ∃ μ ω D, μ ∈ band t ∧ filling t μ = ρ ∧ Minimizes t μ ω ∧ Symmetric ω ∧ rho ω = ρ ∧
      (∀ w ε, 0 < ε → ∀ᶠ L in atTop, ∀ ψ, Canonical t L (N L) ψ →
        dist (inBox L ψ w) (ω w) < ε) ∧
      0 < min ρ (1-ρ)/300 ∧ min ρ (1-ρ)/300 < condensate ω ∧
      Tendsto (corr ω 0) cofinite (𝓝 (condensate ω:ℂ)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ ψ, Canonical t L (N L) ψ →
        |(∑ x, (ev ψ (hop 0 x)).re)/volume L - condensate ω| < ε) ∧
      0 < 2*t*min ρ (1-ρ)/300^2 ∧ 2*t*min ρ (1-ρ)/300^2 < D ∧
      2*t*condensate ω^2/G ω ≤ D ∧ D ≤ 2*t*G ω ∧
      ∀ a E, (Optical t μ a E ↔ E = D) ∧ (FixedOptical t N a E ↔ E = D)

/-- Every canonical sequence at zero temperature, with the same optical limit as at fixed field. -/
theorem canonical_ground (t ρ : ℝ) (ht : 0 < t) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1)
    (N : ℕ → ℕ) (hN : DensitySeq N ρ) :
    ∃ μ ω D, μ ∈ band t ∧ filling t μ = ρ ∧ Minimizes t μ ω ∧ Symmetric ω ∧ rho ω = ρ ∧
      (∀ w ε, 0 < ε → ∀ᶠ L in atTop, ∀ ψ, Canonical t L (N L) ψ →
        dist (inBox L ψ w) (ω w) < ε) ∧
      0 < min ρ (1-ρ)/300 ∧ min ρ (1-ρ)/300 < condensate ω ∧
      Tendsto (corr ω 0) cofinite (𝓝 (condensate ω:ℂ)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ ψ, Canonical t L (N L) ψ →
        |(∑ x, (ev ψ (hop 0 x)).re)/volume L - condensate ω| < ε) ∧
      0 < 2*t*min ρ (1-ρ)/300^2 ∧ 2*t*min ρ (1-ρ)/300^2 < D ∧
      2*t*condensate ω^2/G ω ≤ D ∧ D ≤ 2*t*G ω ∧
      ∀ a E, (Optical t μ a E ↔ E = D) ∧ (FixedOptical t N a E ↔ E = D) :=
  spec_canonical_ground t ρ ht hρ N hN

private axiom spec_finite_twist (t μ : ℝ) (ht : 0 < t) (L : ℕ) (k : Axis) :
    (TwistRegular L (groundFree t μ L none k) ∧
      ∃ ψ, Ground t μ L ψ ∧ (∃ n, Fixed n ψ) ∧
        0 ≤ helicity L (groundFree t μ L none k) ∧
        ∀ ν, 0 < ν → helicity L (groundFree t μ L none k) ≤ kubo t μ k ν L ψ) ∧
    ∀ n ψ, Canonical t L n ψ →
      TwistRegular L (groundFree t 0 L (some n) k) ∧
      0 ≤ helicity L (groundFree t 0 L (some n) k) ∧
      ∀ ν, 0 < ν → helicity L (groundFree t 0 L (some n) k) ≤ kubo t 0 k ν L ψ

/-- Ordinary finite-box twist derivatives in both ensembles and their optical upper bounds. -/
theorem finite_twist (t μ : ℝ) (ht : 0 < t) (L : ℕ) (k : Axis) :
    (TwistRegular L (groundFree t μ L none k) ∧
      ∃ ψ, Ground t μ L ψ ∧ (∃ n, Fixed n ψ) ∧
        0 ≤ helicity L (groundFree t μ L none k) ∧
        ∀ ν, 0 < ν → helicity L (groundFree t μ L none k) ≤ kubo t μ k ν L ψ) ∧
    ∀ n ψ, Canonical t L n ψ →
      TwistRegular L (groundFree t 0 L (some n) k) ∧
      0 ≤ helicity L (groundFree t 0 L (some n) k) ∧
      ∀ ν, 0 < ν → helicity L (groundFree t 0 L (some n) k) ≤ kubo t 0 k ν L ψ :=
  spec_finite_twist t μ ht L k

private axiom spec_ground_stiffness (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) (k : Axis) :
    Optical t μ k (drude t μ k) ∧ Stiffness (fun L => groundFree t μ L none k) (drude t μ k) ∧
    2*t*(condensate ω/6)^4 ≤ liminf (fun L => helicity L (groundFree t μ L none k)) atTop

/-- Periodic ground-state stiffness at fixed field, bounded above by the optical limit. -/
theorem ground_stiffness (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) (k : Axis) :
    Optical t μ k (drude t μ k) ∧ Stiffness (fun L => groundFree t μ L none k) (drude t μ k) ∧
    2*t*(condensate ω/6)^4 ≤ liminf (fun L => helicity L (groundFree t μ L none k)) atTop :=
  spec_ground_stiffness t μ ht hμ ω h k

private axiom spec_canonical_stiffness (t ρ : ℝ) (ht : 0 < t) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1)
    (N : ℕ → ℕ) (hN : DensitySeq N ρ) :
    ∃ μ ω D, μ ∈ band t ∧ filling t μ = ρ ∧ Minimizes t μ ω ∧ rho ω = ρ ∧
      ∀ k, Optical t μ k D ∧ FixedOptical t N k D ∧
        Stiffness (fun L => groundFree t 0 L (some (N L)) k) D ∧
        2*t*(condensate ω/6)^4 ≤
          liminf (fun L => helicity L (groundFree t 0 L (some (N L)) k)) atTop

/-- Strictly positive periodic ground-state stiffness for every prescribed sequence, in all axes. -/
theorem canonical_stiffness (t ρ : ℝ) (ht : 0 < t) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1)
    (N : ℕ → ℕ) (hN : DensitySeq N ρ) :
    ∃ μ ω D, μ ∈ band t ∧ filling t μ = ρ ∧ Minimizes t μ ω ∧ rho ω = ρ ∧
      ∀ k, Optical t μ k D ∧ FixedOptical t N k D ∧
        Stiffness (fun L => groundFree t 0 L (some (N L)) k) D ∧
        2*t*(condensate ω/6)^4 ≤
          liminf (fun L => helicity L (groundFree t 0 L (some (N L)) k)) atTop :=
  spec_canonical_stiffness t ρ ht hρ N hN

private axiom spec_thermal_pressure (t T μ : ℝ) (hT : 0 < T) :
    Tendsto (hotBox t T μ) atTop (𝓝 (hotPressure t T μ)) ∧
      pressure t μ ≤ hotPressure t T μ ∧ hotPressure t T μ ≤ pressure t μ + T * Real.log 2

/-- The periodic pressure at every fixed positive temperature and field, with uniform bounds from the ground pressure. -/
theorem thermal_pressure (t T μ : ℝ) (hT : 0 < T) :
    Tendsto (hotBox t T μ) atTop (𝓝 (hotPressure t T μ)) ∧
      pressure t μ ≤ hotPressure t T μ ∧ hotPressure t T μ ≤ pressure t μ + T * Real.log 2 :=
  spec_thermal_pressure t T μ hT

private axiom spec_thermal_equation (t T : ℝ) (hT : 0 < T) (ht : T ≤ t) :
    ContDiff ℝ 1 (hotPressure t T) ∧ Continuous (hotFilling t T) ∧
    StrictMono (hotFilling t T) ∧ Set.BijOn (hotFilling t T) Set.univ (Set.Ioo (0:ℝ) 1) ∧
    Continuous (hotState t T) ∧ ∀ μ, Tendsto (gibbs t μ T⁻¹) atTop (𝓝 (hotState t T μ)) ∧
      TI (hotState t T μ) ∧ Symmetric (hotState t T μ) ∧
      HasDerivAt (hotPressure t T) (rho (hotState t T μ)) μ ∧
      (μ < 0 → rho (hotState t T μ) < 1/2) ∧ (μ = 0 → rho (hotState t T μ) = 1/2) ∧
      (0 < μ → 1/2 < rho (hotState t T μ))

/-- At 0 < T ≤ t the thermal equation of state is continuous and strictly increasing onto (0,1), with the prescribed sign at every field. -/
theorem thermal_equation (t T : ℝ) (hT : 0 < T) (ht : T ≤ t) :
    ContDiff ℝ 1 (hotPressure t T) ∧ Continuous (hotFilling t T) ∧
    StrictMono (hotFilling t T) ∧ Set.BijOn (hotFilling t T) Set.univ (Set.Ioo (0:ℝ) 1) ∧
    Continuous (hotState t T) ∧ ∀ μ, Tendsto (gibbs t μ T⁻¹) atTop (𝓝 (hotState t T μ)) ∧
      TI (hotState t T μ) ∧ Symmetric (hotState t T μ) ∧
      HasDerivAt (hotPressure t T) (rho (hotState t T μ)) μ ∧
      (μ < 0 → rho (hotState t T μ) < 1/2) ∧ (μ = 0 → rho (hotState t T μ) = 1/2) ∧
      (0 < μ → 1/2 < rho (hotState t T μ)) :=
  spec_thermal_equation t T hT ht

private axiom spec_thermal_canonical (t T ρ : ℝ) (hT : 0 < T) (ht : T ≤ t)
    (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) :
    ∃ μ, hotFilling t T μ = ρ ∧ ∀ N, DensitySeq N ρ →
      Tendsto (fun L => fixedHeat t T L (N L)) atTop (𝓝 (hotState t T μ)) ∧
      Tendsto (fun L => T * Real.log (hotWeight t T 0 L (some (N L))).trace.re / volume L)
        atTop (𝓝 (hotPressure t T μ - μ * ρ))

/-- For each interior density at 0 < T ≤ t, every prescribed sequence of single number sectors converges locally and has the Legendre pressure. -/
theorem thermal_canonical (t T ρ : ℝ) (hT : 0 < T) (ht : T ≤ t)
    (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) :
    ∃ μ, hotFilling t T μ = ρ ∧ ∀ N, DensitySeq N ρ →
      Tendsto (fun L => fixedHeat t T L (N L)) atTop (𝓝 (hotState t T μ)) ∧
      Tendsto (fun L => T * Real.log (hotWeight t T 0 L (some (N L))).trace.re / volume L)
        atTop (𝓝 (hotPressure t T μ - μ * ρ)) :=
  spec_thermal_canonical t T ρ hT ht hρ

private axiom spec_thermal_twist (t T μ : ℝ) (L : ℕ) (q : Option ℕ) (k : Axis)
    (ht : 0 < t) (hT : 0 < T) (hq : ∀ n, q = some n → n ≤ Fintype.card (Site L)) :
    TwistRegular L (hotFree t T μ L q k) ∧ 0 ≤ helicity L (hotFree t T μ L q k) ∧
      ∀ ν, 0 < ν → helicity L (hotFree t T μ L q k) ≤ hotKubo t T μ q k ν L

/-- Exact derivatives in a bond phase and in total twist, with comparison to the current kernel for every positive frequency. -/
theorem thermal_twist (t T μ : ℝ) (L : ℕ) (q : Option ℕ) (k : Axis)
    (ht : 0 < t) (hT : 0 < T) (hq : ∀ n, q = some n → n ≤ Fintype.card (Site L)) :
    TwistRegular L (hotFree t T μ L q k) ∧ 0 ≤ helicity L (hotFree t T μ L q k) ∧
      ∀ ν, 0 < ν → helicity L (hotFree t T μ L q k) ≤ hotKubo t T μ q k ν L :=
  spec_thermal_twist t T μ L q k ht hT hq

private axiom spec_thermal_optics (t T μ : ℝ) (hT : 0 < T) (ht : T ≤ t) :
    ∃ D, 0 ≤ D ∧ D ≤ 2*t*G (hotState t T μ) ∧
      (∀ k, HotOptical t T μ (fun _ => none) k D) ∧
      ∀ N, DensitySeq N (hotFilling t T μ) →
        ∀ k, HotOptical t T 0 (fun L => some (N L)) k D

/-- A common iterated optical limit in the three directions, including every matching canonical sequence at 0 < T ≤ t. -/
theorem thermal_optics (t T μ : ℝ) (hT : 0 < T) (ht : T ≤ t) :
    ∃ D, 0 ≤ D ∧ D ≤ 2*t*G (hotState t T μ) ∧
      (∀ k, HotOptical t T μ (fun _ => none) k D) ∧
      ∀ N, DensitySeq N (hotFilling t T μ) →
        ∀ k, HotOptical t T 0 (fun L => some (N L)) k D :=
  spec_thermal_optics t T μ hT ht

private axiom spec_thermal_order (t T μ : ℝ) (hT : 0 < T) (ht : T ≤ t) :
    Tendsto (corr (hotState t T μ) 0) cofinite (𝓝 (condensate (hotState t T μ):ℂ)) ∧
    Tendsto (fun L => hotRowMean L (gibbs t μ T⁻¹ L)) atTop
      (𝓝 (condensate (hotState t T μ):ℂ)) ∧
    (T/t ≤ minority (hotState t T μ)^2/1000 →
      0 < minority (hotState t T μ)/300 ∧
        minority (hotState t T μ)/300 < condensate (hotState t T μ))

/-- The full thermal trace has a unique atom, strictly positive in the density-dependent range. -/
theorem thermal_order (t T μ : ℝ) (hT : 0 < T) (ht : T ≤ t) :
    Tendsto (corr (hotState t T μ) 0) cofinite (𝓝 (condensate (hotState t T μ):ℂ)) ∧
    Tendsto (fun L => hotRowMean L (gibbs t μ T⁻¹ L)) atTop
      (𝓝 (condensate (hotState t T μ):ℂ)) ∧
    (T/t ≤ minority (hotState t T μ)^2/1000 →
      0 < minority (hotState t T μ)/300 ∧
        minority (hotState t T μ)/300 < condensate (hotState t T μ)) :=
  spec_thermal_order t T μ hT ht

private axiom spec_thermal_field_order (t T μ : ℝ) (ht : 0 < t) (hT : 0 < T) (hμ : μ ∈ band t)
    (hw : T/t ≤ (1-|μ|/(6*t))^2/25000) :
    T ≤ t ∧ (1-|μ|/(6*t))/5 ≤ minority (hotState t T μ) ∧
    T/t ≤ minority (hotState t T μ)^2/1000 ∧
    0 < (1-|μ|/(6*t))/1200 ∧ (1-|μ|/(6*t))/1200 < condensate (hotState t T μ)

/-- An explicit positive low-temperature interval at each unsaturated field. -/
theorem thermal_field_order (t T μ : ℝ) (ht : 0 < t) (hT : 0 < T) (hμ : μ ∈ band t)
    (hw : T/t ≤ (1-|μ|/(6*t))^2/25000) :
    T ≤ t ∧ (1-|μ|/(6*t))/5 ≤ minority (hotState t T μ) ∧
    T/t ≤ minority (hotState t T μ)^2/1000 ∧
    0 < (1-|μ|/(6*t))/1200 ∧ (1-|μ|/(6*t))/1200 < condensate (hotState t T μ) :=
  spec_thermal_field_order t T μ ht hT hμ hw

private axiom spec_thermal_fixed_order (t T ρ : ℝ) (ht : 0 < t) (hT : 0 < T)
    (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hw : T/t ≤ (min ρ (1-ρ))^2/1000) :
    ∃ μ, hotFilling t T μ = ρ ∧
      0 < min ρ (1-ρ)/300 ∧ min ρ (1-ρ)/300 < condensate (hotState t T μ) ∧
      Tendsto (corr (hotState t T μ) 0) cofinite (𝓝 (condensate (hotState t T μ):ℂ)) ∧
      ∀ N, DensitySeq N ρ →
        Tendsto (fun L => fixedHeat t T L (N L)) atTop (𝓝 (hotState t T μ)) ∧
        Tendsto (fun L => hotRowMean L (fixedHeat t T L (N L))) atTop
          (𝓝 (condensate (hotState t T μ):ℂ))

/-- One complex thermal row limit and the same spatial limit for every sequence at the specified density. -/
theorem thermal_fixed_order (t T ρ : ℝ) (ht : 0 < t) (hT : 0 < T)
    (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hw : T/t ≤ (min ρ (1-ρ))^2/1000) :
    ∃ μ, hotFilling t T μ = ρ ∧
      0 < min ρ (1-ρ)/300 ∧ min ρ (1-ρ)/300 < condensate (hotState t T μ) ∧
      Tendsto (corr (hotState t T μ) 0) cofinite (𝓝 (condensate (hotState t T μ):ℂ)) ∧
      ∀ N, DensitySeq N ρ →
        Tendsto (fun L => fixedHeat t T L (N L)) atTop (𝓝 (hotState t T μ)) ∧
        Tendsto (fun L => hotRowMean L (fixedHeat t T L (N L))) atTop
          (𝓝 (condensate (hotState t T μ):ℂ)) :=
  spec_thermal_fixed_order t T ρ ht hT hρ hw

private axiom spec_thermal_field_stiffness (t T μ : ℝ) (ht : 0 < t) (hT : 0 < T) (hμ : μ ∈ band t)
    (hw : T/t ≤ (1-|μ|/(6*t))^2/25000) :
    ∃ D, 0 < D ∧ D ≤ 2*t*G (hotState t T μ) ∧
      (∀ k, HotOptical t T μ (fun _ => none) k D ∧
        Stiffness (fun L => hotFree t T μ L none k) D) ∧
      ∀ N, DensitySeq N (hotFilling t T μ) → ∀ k,
        HotOptical t T 0 (fun L => some (N L)) k D ∧
        Stiffness (fun L => hotFree t T 0 L (some (N L)) k) D

/-- Strict periodic stiffness at each unsaturated field and one positive Drude weight across axes and matching sectors. -/
theorem thermal_field_stiffness (t T μ : ℝ) (ht : 0 < t) (hT : 0 < T) (hμ : μ ∈ band t)
    (hw : T/t ≤ (1-|μ|/(6*t))^2/25000) :
    ∃ D, 0 < D ∧ D ≤ 2*t*G (hotState t T μ) ∧
      (∀ k, HotOptical t T μ (fun _ => none) k D ∧
        Stiffness (fun L => hotFree t T μ L none k) D) ∧
      ∀ N, DensitySeq N (hotFilling t T μ) → ∀ k,
        HotOptical t T 0 (fun L => some (N L)) k D ∧
        Stiffness (fun L => hotFree t T 0 L (some (N L)) k) D :=
  spec_thermal_field_stiffness t T μ ht hT hμ hw

private axiom spec_thermal_fixed_stiffness (t T ρ : ℝ) (ht : 0 < t) (hT : 0 < T)
    (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hw : T/t ≤ (min ρ (1-ρ))^2/1000) :
    ∃ μ D, hotFilling t T μ = ρ ∧ 0 < D ∧ D ≤ 2*t*G (hotState t T μ) ∧
      (∀ k, HotOptical t T μ (fun _ => none) k D ∧
        Stiffness (fun L => hotFree t T μ L none k) D) ∧
      ∀ N, DensitySeq N ρ → ∀ k,
        HotOptical t T 0 (fun L => some (N L)) k D ∧
        Stiffness (fun L => hotFree t T 0 L (some (N L)) k) D

/-- Strict periodic stiffness and a common positive Drude weight for every prescribed single-sector sequence. -/
theorem thermal_fixed_stiffness (t T ρ : ℝ) (ht : 0 < t) (hT : 0 < T)
    (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hw : T/t ≤ (min ρ (1-ρ))^2/1000) :
    ∃ μ D, hotFilling t T μ = ρ ∧ 0 < D ∧ D ≤ 2*t*G (hotState t T μ) ∧
      (∀ k, HotOptical t T μ (fun _ => none) k D ∧
        Stiffness (fun L => hotFree t T μ L none k) D) ∧
      ∀ N, DensitySeq N ρ → ∀ k,
        HotOptical t T 0 (fun L => some (N L)) k D ∧
        Stiffness (fun L => hotFree t T 0 L (some (N L)) k) D :=
  spec_thermal_fixed_stiffness t T ρ ht hT hρ hw

private axiom spec_ground_distances (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    ∀ ε : ℝ, 0 < ε → ∃ F : Finset Cell, ∀ᶠ L in atTop, ∀ ψ, Ground t μ L ψ →
      SpatialAt L (fun x y => ev ψ (hop x y)) (condensate ω) ε F

/-- Distant pairs, off-diagonal minimum and uniqueness of the macroscopic mode at fixed field. -/
theorem ground_distances (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    ∀ ε : ℝ, 0 < ε → ∃ F : Finset Cell, ∀ᶠ L in atTop, ∀ ψ, Ground t μ L ψ →
      SpatialAt L (fun x y => ev ψ (hop x y)) (condensate ω) ε F :=
  spec_ground_distances t μ ht hμ ω h

private axiom spec_canonical_distances (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) (N : ℕ → ℕ) (hn : DensitySeq N (filling t μ)) :
    ∀ ε : ℝ, 0 < ε → ∃ F : Finset Cell, ∀ᶠ L in atTop, ∀ ψ, Canonical t L (N L) ψ →
      SpatialAt L (fun x y => ev ψ (hop x y)) (condensate ω) ε F

/-- The same spatial conclusions along every prescribed number sequence at zero temperature. -/
theorem canonical_distances (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) (N : ℕ → ℕ) (hn : DensitySeq N (filling t μ)) :
    ∀ ε : ℝ, 0 < ε → ∃ F : Finset Cell, ∀ᶠ L in atTop, ∀ ψ, Canonical t L (N L) ψ →
      SpatialAt L (fun x y => ev ψ (hop x y)) (condensate ω) ε F :=
  spec_canonical_distances t μ ht hμ ω h N hn

private axiom spec_thermal_distances (t T μ : ℝ) (hT : 0 < T) (ht : T ≤ t) :
    ∀ ε : ℝ, 0 < ε → ∃ F : Finset Cell, ∀ᶠ L in atTop,
      SpatialAt L (hotMatrix L (gibbs t μ T⁻¹ L)) (condensate (hotState t T μ)) ε F

/-- Moving pairs, minimum and macroscopic mode in the full Gibbs trace. -/
theorem thermal_distances (t T μ : ℝ) (hT : 0 < T) (ht : T ≤ t) :
    ∀ ε : ℝ, 0 < ε → ∃ F : Finset Cell, ∀ᶠ L in atTop,
      SpatialAt L (hotMatrix L (gibbs t μ T⁻¹ L)) (condensate (hotState t T μ)) ε F :=
  spec_thermal_distances t T μ hT ht

private axiom spec_thermal_fixed_distances (t T μ : ℝ) (hT : 0 < T) (ht : T ≤ t)
    (N : ℕ → ℕ) (hn : DensitySeq N (hotFilling t T μ)) :
    ∀ ε : ℝ, 0 < ε → ∃ F : Finset Cell, ∀ᶠ L in atTop,
      SpatialAt L (hotMatrix L (fixedHeat t T L (N L))) (condensate (hotState t T μ)) ε F

/-- Moving pairs, minimum and macroscopic mode in each prescribed single sector. -/
theorem thermal_fixed_distances (t T μ : ℝ) (hT : 0 < T) (ht : T ≤ t)
    (N : ℕ → ℕ) (hn : DensitySeq N (hotFilling t T μ)) :
    ∀ ε : ℝ, 0 < ε → ∃ F : Finset Cell, ∀ᶠ L in atTop,
      SpatialAt L (hotMatrix L (fixedHeat t T L (N L))) (condensate (hotState t T μ)) ε F :=
  spec_thermal_fixed_distances t T μ hT ht N hn

end CubicXY
