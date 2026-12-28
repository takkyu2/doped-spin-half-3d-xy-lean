module

public import CubicXY.ThermalKernel

/-! The complex row sum of the one-body matrix on the torus. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

attribute [local instance 2000] positiveSide

/-- Each displacement occurs once. Applied to a periodic state in the finite-volume results. -/
def hotRowMean (L : ℕ) (ω : State) : ℂ :=
  (∑ x : Site L, corr ω 0 (x.1.val,x.2.1.val,x.2.2.val)) / (volume L:ℂ)

end CubicXY
