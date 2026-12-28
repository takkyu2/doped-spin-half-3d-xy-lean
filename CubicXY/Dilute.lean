module

public import CubicXY.Polynomial

/-! Dilute densities by variable-degree tests and a walk tail, without ball integrals. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Test

open Walk Real

variable {r : ℝ} {n : ℕ}

theorem dilute_scale (n : ℕ) (hn : 5 ≤ n) :
    ((n:ℝ)+1)*walkMoment n ≤ 473/1000 * central n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : Nat.centralBinom 5 = 252 := by decide +kernel
    norm_num [six_returns 5 (by decide),central,h]
  | succ n _ ih =>
    push_cast
    apply le_of_mul_le_mul_left _ (show 0 < (2*n+2:ℝ) by positivity)
    linear_combination ((n:ℝ)+1)*ratio n + (2*n+1:ℝ)*ih - (473/1000)*central_eq n

theorem dilute_square (hn : 7 ≤ n) :
    (n:ℝ)*((n:ℝ)+1)^2 * walkMoment n ^ 2 ≤ 3/40 := by
  have h := pow_le_pow_left₀ (mul_nonneg (by positivity) (Walk.nonneg n))
    (dilute_scale n (by omega)) 2
  linear_combination
    (n:ℝ)*h + (473/1000)^2/3 * central_square n +
    (473/1000)^2/3 * sq_nonneg (central n) + (by norm_num : 0 ≤ (3:ℝ)/40-(473/1000)^2/3)

theorem power_lower (hn : 7 ≤ n) (hr : 0 < r) (hr' : r ≤ 1/14)
    (hnr : (n:ℝ)*r ≤ 1/2) : 1/8 < (1-r)^(4*n-1) := by
  have hx : 0 < 1-r := by linarith
  have hlog : -r/(1-r) ≤ log (1-r) := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [log_inv] at h
    rw [show -r/(1-r) = 1-(1-r)⁻¹ by field_simp; ring]
    linarith
  rw [← log_lt_log_iff (by norm_num) (by positivity),
    show (1:ℝ)/8 = ((2:ℝ)^3)⁻¹ by norm_num, log_inv, log_pow, log_pow]
  have he : ((4*n-1:ℕ):ℝ) = 4*(n:ℝ)-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [he]
  have hn' : 7 ≤ (n:ℝ) := by exact_mod_cast hn
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 4*(n:ℝ)-1))
  have e : -(3 * log 2) < -(27/13) := by linarith [Real.log_two_gt_d9]
  norm_num
  apply e.trans_le
  rw [← mul_div_assoc,le_div_iff₀ hx]
  linarith

def smallA (n : ℕ) : ℝ := √(1/(56*(n:ℝ)*((n:ℝ)+1)))

theorem smallA_sq (hn : 7 ≤ n) :
    smallA n^2 = 1/(56*(n:ℝ)*((n:ℝ)+1)) := sq_sqrt (by positivity)

theorem dilute_bound (hn : 7 ≤ n) :
    ((n:ℝ)+1)*walkMoment n^2 ≤ 6*(7/10)*smallA n^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [smallA_sq hn]
  field_simp
  linear_combination 560*dilute_square hn

theorem check_dilute (hr : 0 < r) (hr' : r ≤ 1/14)
    (hn : 7 ≤ n) (hnr : (n:ℝ)*r ≤ 1/2) (hl : 1/2 ≤ ((n:ℝ)+1)*r) :
    9 * smallA n^2 * poly r < 2 * (467/500) * r * (1-r)^(4*n-1) := by
  have hn' : 7 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : poly r ≤ 5 := by
    unfold poly
    have := mul_le_mul_of_nonneg_right hr' (sq_nonneg r)
    nlinarith [show 0 ≤ r^4 by positivity]
  have hn0 : 0 < (n:ℝ) := by linarith
  rw [smallA_sq hn]
  have he := power_lower hn hr hr' hnr
  have htt := mul_lt_mul_of_pos_left he (show 0 < 2*(467/500)*r by positivity)
  apply lt_trans _ htt
  field_simp
  have ha := mul_le_mul_of_nonneg_left hl hn0.le
  linarith

theorem choose_degree (hr : 0 < r) (hr' : r ≤ 1/14) :
    ∃ n : ℕ, 7 ≤ n ∧ (n:ℝ)*r ≤ 1/2 ∧ 1/2 ≤ ((n:ℝ)+1)*r := by
  refine ⟨⌊(1/2)/r⌋₊,Nat.le_floor ?_, (le_div_iff₀ hr).mp (Nat.floor_le (by positivity)),
    ((div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)).le⟩
  rw [le_div_iff₀ hr]
  norm_num
  linarith

end CubicXY.Test
