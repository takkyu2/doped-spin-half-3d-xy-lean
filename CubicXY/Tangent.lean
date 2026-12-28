module

public import CubicXY.Dilute

/-! Positive parts of affine functions suffice for the dual estimates. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Test

variable {n : ℕ} {r x a : ℝ}

def regime (r : ℝ) (n : ℕ) (a : ℝ) : Prop :=
  (3/10 ≤ r ∧ n = 1 ∧ a = 7/80) ∨
  (1/14 ≤ r ∧ r ≤ 3/10 ∧ n = 2 ∧ a = 43/1000) ∨
  (r ≤ 1/14 ∧ 7 ≤ n ∧ (n:ℝ)*r ≤ 1/2 ∧ 1/2 ≤ ((n:ℝ)+1)*r ∧ a = smallA n)

theorem choose (hr : 0 < r) : ∃ n a, regime r n a := by
  rcases le_total (3/10) r with h|h
  · exact ⟨1,7/80,Or.inl ⟨h,rfl,rfl⟩⟩
  rcases le_total (1/14) r with k|k
  · exact ⟨2,43/1000,Or.inr (Or.inl ⟨k,h,rfl,rfl⟩)⟩
  obtain ⟨n,i,j,l⟩ := choose_degree hr k
  exact ⟨n,smallA n,Or.inr (Or.inr ⟨k,i,j,l,rfl⟩)⟩

theorem regime.params (h : regime r n a) (hr' : r ≤ 1/2) :
    1 ≤ n ∧ (n:ℝ)*r ≤ 3/5 ∧ 0 ≤ a := by
  rcases h with ⟨_,rfl,rfl⟩|⟨_,k,rfl,rfl⟩|⟨_,h,i,_,rfl⟩
  · norm_num; linarith
  · norm_num; linarith
  · exact ⟨by omega, by linarith,Real.sqrt_nonneg _⟩

theorem regime.test_bound (h : regime r n a) (hr : 0 < r) (hr' : r ≤ 1/2) :
    9 * a^2 * poly r < 2 * (467/500) * r * (1-r)^(4*n-1) := by
  rcases h with ⟨i,rfl,rfl⟩|⟨i,k,rfl,rfl⟩|⟨k,h,i,j,rfl⟩
  · exact check_two i hr'
  · exact check_four i k
  · exact check_dilute hr k h i j

def slope (r : ℝ) (n : ℕ) := (4*(n:ℝ)/(1-r) + 6*Z r/major r (1-r))/3
def test (r : ℝ) (n : ℕ) (x : ℝ) := max (1+slope r n*(x-(1-r))) 0

theorem center_pos (hr : 0 < r) (hr' : r ≤ 1/2) : 0 < major r (1-r) :=
  major_pos hr hr' (by linarith) (by linarith)

theorem slope_low (hr : 0 < r) (hr' : r ≤ 1/2) (hn : 1 ≤ n) :
    1 ≤ slope r n*(1-r) := by
  have hm := center_pos hr hr'
  have hx : 0 < 1-r := by linarith
  have he : 0 ≤ major r (1-r) + 6*Z r*(1-r) := by
    unfold major
    nlinarith
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold slope
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hn') hm.le]

theorem slope_pos (hr : 0 < r) (hr' : r ≤ 1/2) (hn : 1 ≤ n) :
    0 < slope r n := pos_of_mul_pos_left (by linarith [slope_low hr hr' hn] :
      0 < slope r n * (1-r)) (by linarith)

theorem slope_high (hr : 0 < r) (hr' : r ≤ 1/2) (ht : (n:ℝ)*r ≤ 3/5) :
    slope r n*r ≤ 2 := by
  have hm := center_pos hr hr'
  have hx : 0 < 1-r := by linarith
  have hb := major_min hr.le hr' hx.le (by linarith)
  have hu : 6*Z r*r*(1-r) ≤ major r (1-r)/2 := by
    have := mul_le_mul_of_nonneg_right (Z_le hr.le hr') (mul_nonneg hr.le hx.le)
    unfold base at hb
    linarith
  unfold slope
  field_simp
  linarith [mul_le_mul_of_nonneg_right ht hm.le,mul_le_mul_of_nonneg_right hr' hm.le]

theorem test_cut (hr : 0 < r) (hr' : r ≤ 1/2) (hn : 1 ≤ n) (hx : x ≤ 0) :
    test r n x = 0 := by
  rw [test,max_eq_right]
  linarith [slope_low hr hr' hn,mul_nonpos_of_nonneg_of_nonpos (slope_pos hr hr' hn).le hx]

theorem test_linear (hr : 0 < r) (hr' : r ≤ 1/2) (hn : 1 ≤ n)
    (ht : (n:ℝ)*r ≤ 3/5) (hx : x ≤ 1) : test r n x ≤ 3 * max x 0 := by
  rcases le_total x 0 with h|h
  · rw [test_cut hr hr' hn h,max_eq_right h,mul_zero]
  rw [test,max_eq_left h]
  apply max_le _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right (slope_high hr hr' ht) h,
    mul_nonneg (sub_nonneg.mpr (slope_low hr hr' hn)) (sub_nonneg.mpr hx)]

theorem test_near (hr : 0 < r) (hr' : r ≤ 1/14) (hn : 7 ≤ n)
    (h : 0 < test r n x) : 4/5 < x := by
  have hq : r ≤ 1/2 := by linarith
  have hm := center_pos hr hq
  have hx : 0 < 1-r := by linarith
  have hn' : 7 ≤ (n:ℝ) := by exact_mod_cast hn
  have hz : 0 ≤ Z r := by
    unfold Z base
    nlinarith [mul_nonneg (show 0 ≤ 1-2*r-2*r*(1-r) by nlinarith)
      (show 0 ≤ 1-2*r+2*r*(1-r) by nlinarith)]
  have hs : 28/3 ≤ slope r n := by
    have ha : 28 ≤ 4*(n:ℝ)/(1-r) := by rw [le_div_iff₀ hx]; linarith
    unfold slope
    linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hz) hm.le]
  have ht : 0 < 1+slope r n*(x-(1-r)) := (lt_max_iff.mp h).resolve_right (by simp)
  by_contra! k
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 1-r-x by linarith)]

theorem fourth_mean {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^3*b ≤ ((3*a+b)/4)^4 := by
  have h := mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ 81*a^2+14*a*b+b^2 by positivity)
  linear_combination h/256

/-- The tangent bound suffices: AM-GM followed by the integer Bernoulli inequality
gives a majorant for the squared integrand in the variable-degree test. -/
theorem test_major (hr : 0 < r) (hr' : r ≤ 1/2) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (test r n x)^3 * major r x ≤ (x/(1-r))^(4*n)*major r (1-r) := by
  have hm := center_pos hr hr'
  have hx0 : 0 < 1-r := by linarith
  unfold test
  rcases le_total (1+slope r n*(x-(1-r))) 0 with h|h
  · rw [max_eq_right h,zero_pow (by decide : 3 ≠ 0),zero_mul]
    positivity
  rw [max_eq_left h,← div_le_iff₀ hm, mul_div_assoc, Nat.mul_comm 4,pow_mul]
  have hm' := div_nonneg (major_pos hr hr' hx hx').le hm.le
  apply (fourth_mean h hm').trans
  apply pow_le_pow_left₀ (by positivity)
  have hy : -2 ≤ x/(1-r)-1 := by linarith [div_nonneg hx hx0.le]
  have he := one_add_mul_le_pow hy n
  rw [show 1+(x/(1-r)-1) = x/(1-r) by ring] at he
  apply le_trans _ he
  apply le_of_eq
  unfold slope
  field_simp
  unfold major
  ring

end CubicXY.Test
