module

public import CubicXY.ThermalState

/-! Positive-frequency commutator resolvent and the volume-first optical limit. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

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
