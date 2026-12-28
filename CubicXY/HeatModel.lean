module

public import CubicXY.TwistModel

/-! Positive temperature, with an optional single number sector. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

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
