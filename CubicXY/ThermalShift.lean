module

public import CubicXY.ThermalWeave

/-! A pointwise bound for the symmetric shift after number projection. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

theorem extra_nn (d x : ℝ) : 0 ≤ extra d x := by
  unfold extra
  linarith [add_one_le_exp (2*d*x),add_one_le_exp (-(2*d*x))]

theorem extra_symm (d x : ℝ) : extra d (-x) = extra d x := by
  rw [extra,extra,mul_neg,neg_neg,add_comm]

theorem extra_le (hd : |d| ≤ 1/4) (ha : 0 ≤ a) :
    extra d a ≤ a*(exp (1/2*a)-exp (-(1/2*a))) := by
  let r := |2*d*a|
  have hr : 0 ≤ r := abs_nonneg _
  have hl : r ≤ 1/2*a := by
    unfold r
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith
  have eq : extra d a = exp r + exp (-r) - 2 := by
    unfold extra r
    rcases le_total 0 (2*d*a) with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,neg_neg,add_comm]
  rw [eq]
  calc
    _ ≤ r*(exp r-exp (-r)) := by
      have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-r)) (exp_pos r).le
      have g := mul_le_mul_of_nonneg_right (add_one_le_exp r) (exp_pos (-r)).le
      rw [← exp_add,neg_add_cancel,exp_zero] at h
      rw [← exp_add,add_neg_cancel,exp_zero] at g
      linarith
    _ ≤ _ := mul_le_mul (by linarith) (sub_le_sub (exp_le_exp.mpr hl)
      (exp_le_exp.mpr (neg_le_neg hl))) (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) ha

theorem weight_extra (hd : |d| ≤ 1/4) (c x y : ℝ) :
    (c*exp (1/2*x)) * (c*exp (1/2*y)) * extra d (x-y) ≤
      ((c*exp (1/2*x))^2-(c*exp (1/2*y))^2)*(x-y) := by
  wlog hy : y ≤ x generalizing x y
  · have h := this y x (le_of_not_ge hy)
    rw [← neg_sub x y,extra_symm] at h
    linarith
  have hp : 0 ≤ (c*exp (1/2*x)) * (c*exp (1/2*y)) := by
    rw [mul_mul_mul_comm,← pow_two]
    positivity
  refine (mul_le_mul_of_nonneg_left (extra_le hd (sub_nonneg.mpr hy)) hp).trans_eq ?_
  have he : exp (1/2*y) * exp (1/2*(x-y)) = exp (1/2*x) := by
    rw [← exp_add]; congr 1; ring
  have hf : exp (1/2*x) * exp (-(1/2*(x-y))) = exp (1/2*y) := by
    rw [← exp_add]; congr 1; ring
  linear_combination (c^2*exp (1/2*x)*(x-y)) * he - (c^2*exp (1/2*y)*(x-y)) * hf

theorem re_prod_le (z w : ℂ) : -(z*conj w).re ≤ ‖z‖^2 + ‖w‖^2 := by
  have he := (abs_le.mp (Complex.abs_re_le_norm (z*conj w))).1
  rw [norm_mul,Complex.norm_conj] at he
  nlinarith [sq_nonneg (‖z‖-‖w‖)]

namespace Levels
variable (s : Levels H)

include s in
theorem spread_cost (ha : A.IsHermitian) (hb : B.IsHermitian) (h₁ : Commute (numOp _) A)
    (h₂ : Commute (numOp _) B) (q : Option ℕ) (c : ℝ) (hd : |d| ≤ 1/4) :
    let U := halfState H q c
    2*weave U A B - spread H U A B d ≤ cost2 H U A + cost2 H U B := by
  dsimp only
  rw [← neg_sub,s.spread_diff (s.mat_half q c),s.cost2_eq (s.mat_half q c) ha,
    s.cost2_eq (s.mat_half q c) hb]
  simp only [← sum_neg_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases he : s.N i = s.N j
  · unfold halfWeight
    rw [he]
    by_cases hj : accepts q (s.N j)
    · simp only [hj,ite_true]
      have hr := s.line_adj B j i
      rw [hb.eq] at hr
      rw [hr,← mul_add,← mul_neg]
      refine mul_le_mul_of_nonneg_left (re_prod_le _ _) ?_ |>.trans
        (mul_le_mul_of_nonneg_right (weight_extra hd _ _ _) (by positivity))
      rw [mul_mul_mul_comm c,← pow_two]
      exact mul_nonneg (by positivity) (extra_nn _ _)
    simp [hj]
  have hA : s.mat A i j = 0 := by
    by_contra hn
    exact he (s.eq_number h₁ j i hn).symm
  have hB : s.mat B i j = 0 := by
    by_contra hn
    exact he (s.eq_number h₂ j i hn).symm
  simp [hA,hB]

include s in
theorem shifted_square (ha : A.IsHermitian) (d : ℝ) :
    hsSq A ≤ (evolve H d A * evolve H (-d) A).trace.re := by
  have hh := s.spread_diff s.unit_diag A A d
  have hp : 0 ≤ spread H 1 A A d - 2*weave 1 A A := by
    rw [hh]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => by
      rw [s.line_square ha]
      exact mul_nonneg (by simpa using extra_nn d (s.E i-s.E j)) (sq_nonneg _)
  simp only [spread,weave,one_mul,mul_one] at hp
  rw [trace_mul_comm (evolve H (-d) A)] at hp
  rw [hsSq,hsPair,ha.eq]
  linarith

end Levels

end CubicXY.Heat
