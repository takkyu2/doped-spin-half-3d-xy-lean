module

public import CubicXY.Statement

/-! Canonical ensemble at zero temperature. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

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
