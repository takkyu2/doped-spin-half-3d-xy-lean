module

public import CubicXY.ThermalStrength

/-! A quadratic thermal inequality separating the first moment from temperature. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

namespace Levels

variable (s : Levels H)

theorem term_square (i j : Config X) (z : ℝ) :
    ((s.prob none i+s.prob none j)*z)^2 ≤
      (s.coeff none i j*z)*(s.coeff none i j*z*((s.E i-s.E j)^2+4)) := by
  rw [s.prob_full,s.prob_full,s.coeff_full,← add_div,← neg_sub (s.E j) (s.E i),neg_sq]
  have hz := s.positive none (admissible_all X)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right (secant_sq (s.E i) (s.E j)) (sq_nonneg z)]

include s in
theorem thermal_square (A : Op X) :
    (strength H A + strength H Aᴴ)^2 ≤
      susceptibility H A * ((first H A + first H Aᴴ) + 4 * susceptibility H A) := by
  let z (i j : Config X) := ‖s.mat A j i‖^2
  let g (i j) := s.coeff none i j * z i j
  let f (i j) := (s.prob none i+s.prob none j)*z i j
  let h (i j) := g i j*((s.E i-s.E j)^2+4)
  have hf (i j) : 0 ≤ f i j := mul_nonneg (add_nonneg
    ((s.mixture (admissible_all _)).2.1 i) ((s.mixture (admissible_all _)).2.1 j)) (sq_nonneg _)
  have hg (i j) : 0 ≤ g i j := mul_nonneg (s.coeff_nn (admissible_all _) _ _) (sq_nonneg _)
  have hh (i j) : 0 ≤ h i j := mul_nonneg (hg i j) (by positivity)
  have he : strength H A + strength H Aᴴ = ∑ i, ∑ j, f i j := by
    rw [s.strength_eq,s.strength_adj]
    simp only [f,z,add_mul,sum_add_distrib]
  have hd : susceptibility H A = ∑ i, ∑ j, g i j := s.action_square A none
  have hv : first H A + first H Aᴴ + 4*susceptibility H A = ∑ i, ∑ j, h i j := by
    rw [s.combined_first,hd,Finset.mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by unfold h g z; ring
  rw [he,hv,hd]
  exact sum_squares (fun i => sum_nonneg fun j _ => hf i j)
    (fun i => sum_nonneg fun j _ => hg i j) (fun i => sum_nonneg fun j _ => hh i j)
    (fun i => sum_squares (hf i) (hg i) (hh i) (fun j => s.term_square i j (z i j)))

include s in
theorem susceptibility_adj (A : Op X) :
    susceptibility H Aᴴ = susceptibility H A := by
  rw [susceptibility,susceptibility,s.action_square,s.action_square,sum_comm]
  simp only [line_adj,Complex.norm_conj,coeff_full]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [secant_comm]

end Levels

end CubicXY.Heat
