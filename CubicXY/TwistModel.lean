module

public import CubicXY.SectorModel

/-! Physical uniform bond phase and periodic twist response. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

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
