module

public import CubicXY.Envelope

/-! Collecting the even coefficients for both folded square-root moments. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Grid

open Walk Real Finset

variable {L n : ℕ}

def polyWeight (k n : ℕ) (p : Site L) :=
  spread p^k * truncation (2*n+1) (harmonic 2 p)

theorem unfold_fold (p : Site L) : spread p = (1+harmonic 2 p)/2 := by
  rw [fold_eq]
  ring

theorem trunc_step (n : ℕ) (x : ℝ) :
    truncation (2*(n+1)+1) x = truncation (2*n+1) x +
      central (2*n+1)*x^(2*n+1) + central (2*n+2)*x^(2*n+2) := by
  rw [Nat.mul_succ,truncation,truncation,sum_range_succ,sum_range_succ]

theorem increment_lin (n : ℕ) (p : Site L) :
    polyWeight 1 (n+1) p = polyWeight 1 n p +
      (central (2*n+1)/2*harmonic 2 p^(2*n+1) +
        lin (n+1)*harmonic 2 p^(2*(n+1)) +
        central (2*n+2)/2*harmonic 2 p^(2*(n+1)+1)) := by
  simp only [polyWeight,trunc_step,unfold_fold,lin]
  ring

theorem increment_quad (n : ℕ) (p : Site L) :
    polyWeight 2 (n+1) p = polyWeight 2 n p +
      (central (2*n+1)/4*harmonic 2 p^(2*n+1) +
        ((central (2*n+2)+2*central (2*n+1))/4)*harmonic 2 p^(2*(n+1)) +
        ((central (2*n+1)+2*central (2*n+2))/4)*harmonic 2 p^(2*(n+1)+1) +
        central (2*n+2)/4*harmonic 2 p^(2*(n+2))) := by
  simp only [polyWeight,trunc_step,unfold_fold]
  ring

theorem fold_even (h : 4*n ≤ L+3) :
    block L (fun p => harmonic 2 p^(2*n)) = walkMoment n :=
  harmonic_even (by decide) (by omega)

theorem fold_odd (h : 4*n+2 ≤ L+3) :
    block L (fun p => harmonic 2 p^(2*n+1)) = 0 :=
  harmonic_odd (by decide) (by omega)

theorem poly_lin (h : 4*n+4 ≤ L) :
    block L (polyWeight 1 n) = ∑ j ∈ range (n+1), lin j*walkMoment j := by
  induction n with
  | zero =>
    have he (p : Site L) : polyWeight 1 0 p = (1+harmonic 2 p ^ (2*0+1))/2 := by
      simp [polyWeight,truncation,central,unfold_fold]
    rw [funext (f:=polyWeight (L:=L) 1 0) he,avg_div,avg_add,
      block_const,fold_odd (by omega)]
    norm_num [lin,six_returns 0 (by decide)]
  | succ n ih =>
    rw [funext (f:=polyWeight (L:=L) 1 (n+1)) (increment_lin n),
      avg_add,ih (by omega),avg_add,avg_add,avg_mul,avg_mul,avg_mul,
      fold_odd (by omega),fold_even (by omega),fold_odd (by omega),sum_range_succ _ (n+1)]
    ring

theorem poly_quad (h : 4*n+4 ≤ L) :
    block L (polyWeight 2 n) = (∑ j ∈ range (n+1), quad j*walkMoment j) +
      central (2*n)/4*walkMoment (n+1) := by
  induction n with
  | zero =>
    have he (p : Site L) : polyWeight 2 0 p =
        (1+2*harmonic 2 p^(2*0+1)+harmonic 2 p^(2*1))/4 := by
      simp [polyWeight,truncation,central,unfold_fold]
      ring
    rw [funext (f:=polyWeight (L:=L) 2 0) he,avg_div,avg_add,avg_add,
      avg_mul,block_const,fold_odd (by omega),fold_even (by omega)]
    norm_num [quad,central,six_returns 0 (by decide)]
    ring
  | succ n ih =>
    rw [funext (f:=polyWeight (L:=L) 2 (n+1)) (increment_quad n),
      avg_add,ih (by omega),avg_add,avg_add,avg_add,avg_mul,avg_mul,avg_mul,avg_mul,
      fold_odd (by omega),fold_even (by omega),fold_odd (by omega),
      fold_even (by omega),sum_range_succ _ (n+1),quad,Nat.mul_succ]
    ring

theorem poly_bounds (h : 4*n+4 ≤ L) :
    block L (polyWeight 1 n) ≤ 612/1000+3/110 ∧
      block L (polyWeight 2 n) ≤ 391/1000+3/110 := by
  rw [poly_lin h,poly_quad h]
  refine ⟨lin_sum _, le_trans ?_ (quad_sum (n+2))⟩
  rw [sum_range_succ _ (n+1)]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (Walk.nonneg _)
  rw [quad]
  linarith [central_nonneg (2*n+1),central_nonneg (2*n+2)]

theorem with_error (k n : ℕ) (p : Site L) :
    spread p^k / √(weightP p) ≤ 817/1000*(polyWeight k n p +
      (3/2)*central (2*n+1)*(weightP p)⁻¹) := by
  have hs := spread_mem p
  have he : spread p^k ≤ 1 := pow_le_one₀ hs.1 hs.2
  have hc := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/2) (central_nonneg (2*n+1)))
    (inv_nonneg.mpr (weightP_nonneg p))
  rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left (binomial_bound n p) (pow_nonneg hs.1 k)).trans ?_
  rw [mul_left_comm,mul_add,polyWeight]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_of_le_one_left hc he) _) (by norm_num)

theorem sqrt_bounds : ∀ᶠ L : ℕ in atTop,
    block L (fun p => spread p/√(weightP p)) < 524/1000 ∧
    block L (fun p => spread p^2/√(weightP p)) < 343/1000 := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, central (2*n+1) ≤ 1/2000 := by
    suffices ∀ n : ℕ, 1000000 ≤ n → central (2*n+1) ≤ 1/2000 from
      ⟨_,this 1000000 le_rfl⟩
    intro n hn
    have hp : 1000000 ≤ (n:ℝ) := by exact_mod_cast hn
    have hh := central_square (2*n+1)
    push_cast at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (central (2*n+1)))]
  filter_upwards [inv_estimate,eventually_ge_atTop (4*n+4)] with L hi hl
  have he (k : ℕ) :
      block L (fun p => spread p^k/√(weightP p)) ≤
        817/1000*(block L (polyWeight k n)+(3/2)*(1/2000)*(13/12)) := by
    refine (block_le L (with_error k n)).trans ?_
    rw [avg_mul,avg_add,avg_mul]
    gcongr
    · exact avg_nonneg fun p => inv_nonneg.mpr (weightP_nonneg p)
    · exact hi.2.le
  have h1 := he 1
  simp only [pow_one] at h1
  constructor
  · linarith only [h1,(poly_bounds hl).1]
  · linarith only [he 2,(poly_bounds hl).2]

end CubicXY.Grid
