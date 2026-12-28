module

public import CubicXY.SectorThermal

/-! A tangent lower bound between two particle-projected traces. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

namespace Levels

variable (s : Levels H) {q r : Option ℕ}

def sends (A : Op X) (q r : Option ℕ) :=
  ∀ i j, accepts q (s.N i) → s.mat A j i ≠ 0 → accepts r (s.N j)

theorem send_bound (h : s.sends A q r) (c : ℝ) (i j : Config X) :
    s.raw q i * ((1+c+(s.E j-s.E i)) * ‖s.mat A j i‖^2) ≤
      exp c * s.raw r j * ‖s.mat A j i‖^2 := by
  by_cases hz : s.mat A j i = 0
  · simp [hz]
  by_cases hk : accepts q (s.N i)
  · rw [raw,raw,ite_eq_left hk,ite_eq_left (h i j hk hz),← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← exp_add,show c+s.E j = s.E i+(c+(s.E j-s.E i)) by ring,exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (c+(s.E j-s.E i))])
      (exp_pos _).le
  rw [raw,ite_eq_right hk,zero_mul]
  exact mul_nonneg (mul_nonneg (exp_pos _).le (s.raw_nonneg _ _)) (sq_nonneg _)

theorem comm_value (A : Op X) (i : Config X) :
    (ev (s.vec i) (Aᴴ * (H*A-A*H))).re = ∑ j, (s.E j - s.E i) * ‖s.mat A j i‖^2 := by
  rw [← mat_diag,mat_mul,Matrix.mul_apply,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [line_adj,mat_ad,mul_left_comm,Complex.conj_mul',← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.ofReal_re]

theorem torque (A : Op X) (i : Config X) (c : ℝ) :
    (1+c) * (ev (s.vec i) (Aᴴ*A)).re + (ev (s.vec i) (Aᴴ * (H*A-A*H))).re =
      ∑ j, (1+c+(s.E j-s.E i)) * ‖s.mat A j i‖^2 := by
  rw [mat_norm,comm_value,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (add_mul _ _ _).symm

include s in
theorem raw_moment (q : Option ℕ) (hq : admissible X q) (A : Op X) :
    Z H q * (moment (state H q) A).re = ∑ i, s.raw q i * (ev (s.vec i) A).re := by
  rw [(s.mixture hq).2.2.2,Complex.re_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [real_mul_re,prob,← mul_assoc,mul_div_cancel₀ _ (s.positive q hq).ne']

theorem send (h : s.sends A q r) (hq : admissible X q)
    (hA : ∀ v, mass (Aᴴ *ᵥ v) ≤ mass v) (c : ℝ) :
    Z H q * ((1+c) * (moment (state H q) (Aᴴ*A)).re +
        (moment (state H q) (Aᴴ*(H*A-A*H))).re) ≤ exp c * Z H r := by
  have he (j : Config X) : ∑ i, ‖s.mat A j i‖^2 ≤ 1 := by
    have hv := s.mat_norm Aᴴ j
    rw [ev_square,Complex.ofReal_re] at hv
    simp only [line_adj,Complex.norm_conj] at hv
    exact hv.ge.trans ((hA _).trans_eq (s.unit j))
  rw [mul_add,mul_left_comm (Z H q),s.raw_moment q hq,s.raw_moment q hq,Finset.mul_sum,
    ← sum_add_distrib,← s.sum_raw r,Finset.mul_sum]
  calc
    _ = ∑ i, ∑ j, s.raw q i * ((1+c+(s.E j-s.E i)) * ‖s.mat A j i‖^2) := by
      refine sum_congr rfl fun i _ => ?_
      rw [mul_left_comm,← mul_add,torque,Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, exp c * s.raw r j * ‖s.mat A j i‖^2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => s.send_bound h c i j
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg (exp_pos _).le (s.raw_nonneg _ _)) (he j)

theorem send_log (h : s.sends A q r) (hq : admissible X q) (hr : admissible X r)
    (hA : ∀ v, mass (Aᴴ *ᵥ v) ≤ mass v)
    (hb : 1 ≤ (1+c) * (moment (state H q) (Aᴴ*A)).re +
      (moment (state H q) (Aᴴ*(H*A-A*H))).re) :
    log (Z H q) ≤ c + log (Z H r) := by
  have he := (le_mul_of_one_le_right (s.positive q hq).le hb).trans (s.send h hq hA c)
  have hh := log_le_log (s.positive q hq) he
  rwa [log_mul (exp_pos _).ne' (s.positive r hr).ne',log_exp] at hh

end Levels

end CubicXY.Heat
