module

public import CubicXY.ThermalOrder

/-! Finite-volume transverse correlations at moving pairs of sites. -/

@[expose] public section
noncomputable section

open Classical Filter Topology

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
