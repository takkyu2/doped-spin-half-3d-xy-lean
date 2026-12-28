module

public import CubicXY.HeatMean

/-! Equal-time mass, signed transition moment and static response in the full Gibbs law. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

def strength (H A : Op X) := (moment (law H) (Aᴴ*A)).re
def first (H A : Op X) := -(moment (law H) (Aᴴ * adOp H A)).re
def susceptibility (H A : Op X) := action H none Aᴴ A

namespace Levels

variable (s : Levels H)

theorem strength_eq (A : Op X) :
    strength H A = ∑ i, ∑ j, s.prob none i * ‖s.mat A j i‖^2 := by
  rw [strength,← state_all,(s.mixture (admissible_all X)).2.2.2,Complex.re_sum]
  simp only [real_mul_re,s.mat_norm,Finset.mul_sum]

theorem first_eq (A : Op X) :
    first H A = ∑ i, ∑ j, s.prob none i * (s.E i-s.E j) * ‖s.mat A j i‖^2 := by
  rw [first,← state_all,(s.mixture (admissible_all X)).2.2.2,Complex.re_sum,adOp,
    ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [real_mul_re,s.comm_value,Finset.mul_sum,← Finset.sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem strength_adj (A : Op X) :
    strength H Aᴴ = ∑ i, ∑ j, s.prob none j * ‖s.mat A j i‖^2 := by
  rw [s.strength_eq,sum_comm]
  simp only [line_adj,Complex.norm_conj]

theorem first_adj (A : Op X) :
    first H Aᴴ = ∑ i, ∑ j, s.prob none j * (s.E j-s.E i) * ‖s.mat A j i‖^2 := by
  rw [s.first_eq,sum_comm]
  simp only [line_adj,Complex.norm_conj]

theorem prob_full (i : Config X) :
    s.prob none i = exp (s.E i) / Z H none := by simp [prob,raw,accepts]

theorem coeff_full (i j : Config X) :
    s.coeff none i j = secant (s.E i) (s.E j) / Z H none := by simp [coeff,accepts]

theorem coeff_gap (i j : Config X) :
    s.coeff none i j * (s.E i - s.E j) = s.prob none i - s.prob none j := by
  rw [s.coeff_full,s.prob_full,s.prob_full,div_mul_eq_mul_div,secant_comm,secant_mul,sub_div]

include s in
theorem first_lower (A : Op X) : -strength H Aᴴ ≤ first H A := by
  rw [s.strength_adj,s.first_eq,← Finset.sum_neg_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← neg_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [s.prob_full,s.prob_full,← neg_div,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (s.positive _ (admissible_all X)).le
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (s.E j-s.E i)) (exp_pos (s.E i)).le
  rw [← exp_add,show s.E i+(s.E j-s.E i)=s.E j by ring] at he
  linarith [exp_pos (s.E i)]

theorem combined_first (A : Op X) :
    first H A + first H Aᴴ =
      ∑ i, ∑ j, s.coeff none i j * ‖s.mat A j i‖^2 * (s.E i-s.E j)^2 := by
  rw [s.first_eq,s.first_adj,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  linear_combination -‖s.mat A j i‖^2 * (s.E i-s.E j) * s.coeff_gap i j

include s in
theorem combined_pos (A : Op X) : 0 ≤ first H A + first H Aᴴ := by
  rw [s.combined_first]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg
    (mul_nonneg (s.coeff_nn (admissible_all _) _ _) (sq_nonneg _)) (sq_nonneg _)

end Levels

end CubicXY.Heat
