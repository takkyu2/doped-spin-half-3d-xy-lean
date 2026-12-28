module

public import CubicXY.HeatModel

/-! Thermodynamic word state and derivative in the field. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

attribute [local instance 2000] positiveSide

/-- The periodic grand-canonical state. Its convergence is a theorem. -/
def hotState (t T μ : ℝ) : State := limUnder atTop (gibbs t μ T⁻¹)

/-- Derivative of the pressure at fixed hopping and positive temperature. -/
def hotFilling (t T : ℝ) : ℝ → ℝ := deriv (hotPressure t T)

end CubicXY
