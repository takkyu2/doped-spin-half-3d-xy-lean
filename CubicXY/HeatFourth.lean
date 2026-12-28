module

public import CubicXY.StackLaw

/-! Thermal fourth-power inequality for the minority occupation. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {θ U V : ℝ}

theorem fourth_algebra (ha : 0 ≤ a) (hc : a ≤ c) (hd : c-a ≤ 1)
    (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hu : -a ≤ U)
    (he : (2*(a*c))^2 ≤ (2*θ*b) * (2*(U*a+c*V)+4*(2*θ*b))) :
    (a^2)^2 ≤ ((U+V)*θ + θ)*a*b + 4*θ^2*b^2 := by
  have hc₀ := ha.trans hc
  have hf : U*a+c*V ≤ c*(U+V+1) := by
    linarith [mul_le_mul_of_nonneg_right hd ha,
      mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hc)]
  have hw : (a*c)^2 ≤ θ*b*(c*(U+V+1)+4*θ*b) := by
    linarith only [he,mul_le_mul_of_nonneg_left hf (mul_nonneg hθ hb)]
  rcases hc₀.eq_or_lt with hz|hp
  · have h : a = 0 := by linarith
    rw [h]
    nlinarith [sq_nonneg (θ*b)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left hw ha,
    mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ a^3*c),
    mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ θ^2*b^2)]

def interCost (θ : ℝ) (H A : Op X) := susceptibility (lift2 H) (interlayer A) / (2*θ)

theorem interCost_nn (hh : H.IsHermitian) (hc : Commute (numOp X) H) (hθ : 0 < θ)
    (A : Op X) : 0 ≤ interCost θ H A := by
  obtain ⟨s⟩ := pair_levels hh hc
  exact div_nonneg (s.action_nn (admissible_all _) _) (by positivity)

theorem fourth (hh : H.IsHermitian) (hc : Commute (numOp X) H) (hθ : 0 < θ)
    (ha : strength H A ≤ strength H Aᴴ) (hd : strength H Aᴴ-strength H A ≤ 1) :
    (strength H A^2)^2 ≤ ((first H Aᴴ+first H A)*θ + θ)*strength H A*interCost θ H A +
      4*θ^2*interCost θ H A^2 := by
  obtain ⟨s⟩ := levels_exist hh hc
  have hu := s.first_lower Aᴴ
  rw [Matrix.conjTranspose_conjTranspose] at hu
  refine fourth_algebra (strength_nn hh A) ha hd (interCost_nn hh hc hθ _) hθ.le hu ?_
  rw [interCost,mul_div_cancel₀ _ (by positivity : 2*θ ≠ 0)]
  exact interlayer_square hh hc _

end CubicXY.Heat
