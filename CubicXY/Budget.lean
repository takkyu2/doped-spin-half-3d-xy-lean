module

public import CubicXY.Dual

/-! Combining the modewise dual with the density-adapted moment bounds. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Test

open Real
variable {r x a A θ G m z u : ℝ} {n : ℕ}

def price (r : ℝ) := 4 / (9*(1-r))
def unitCost (r : ℝ) := 97/150*r
def cost (r A a : ℝ) := unitCost r * A / a
def shape (r A x : ℝ) := A^2*(1007/1000)*major r x

theorem regime.pos (h : regime r n a) : 0 < a := by
  rcases h with ⟨_,_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,hi,_,_,rfl⟩
  · norm_num
  · norm_num
  have hn : 0 < n := by omega
  unfold smallA
  positivity

theorem price_pos (hr' : r ≤ 1/2) : 0 < price r := by
  unfold price
  have : 0 < 1-r := by linarith
  positivity

theorem cap (hr : 0 < r) (hr' : r ≤ 1/2) (h : regime r n a) :
    4*(1007/1000)*major r (1-r) ≤ 27*price r*(1-r)^(4*n)*(unitCost r/a)^2 := by
  have ha := h.pos
  have hx : 0 < 1-r := by linarith
  have hn : 1 ≤ n := (h.params hr').1
  have he : (1-r)^(4*n) = (1-r)^(4*n-1)*(1-r) :=
    by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hh := h.test_bound hr hr'
  rw [he,major_center]
  unfold price unitCost
  field_simp
  linarith only [hh,show 0 < r*(1-r)^(4*n-1) by positivity]

set_option maxHeartbeats 800000 in
theorem mode_cost (hr : 0 < r) (hr' : r ≤ 1/2) (h : regime r n a)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (A : ℝ) :
    4*test r n x^3*shape r A x ≤ 27*price r*(cost r A a*x^(2*n))^2 := by
  have hm := test_major (n:=n) hr hr' hx hx'
  have hu := cap hr hr' h
  have hx0 : 0 < 1-r := by linarith
  have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ A^2*(x/(1-r))^(4*n) by positivity)
  unfold cost shape
  calc
    _ ≤ A^2*(x/(1-r))^(4*n)*(27*price r*(1-r)^(4*n)*(unitCost r/a)^2) := by
      linear_combination (4*A^2*(1007/1000))*hm + hv
    _ = _ := by
      rw [div_pow,mul_pow (_ / _) _, ← pow_mul,show 2*n*2 = 4*n by omega]
      have ha := h.pos
      field_simp

theorem major_comparison (hr : 0 < r) (hr' : r ≤ 1/2) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hA : 1 ≤ A) (hg : 0 ≤ G) (hg' : G ≤ A*base r)
    (ht : 0 ≤ θ) (hu : u ≤ 6+θ/r) (hz : (1-2*r)^2-4*G^2 ≤ z) :
    12*G + u*(1-2*r) - 6*z*x ≤ A^2*major r x + θ/r := by
  have hb : 0 ≤ base r := mul_nonneg hr.le (by linarith)
  have hδ : 0 ≤ 1-2*r := by linarith
  have h₀ := mul_nonneg hδ (show 0 ≤ 1-(1-2*r)*x by nlinarith)
  have h₁ := mul_nonneg (show 0 ≤ A^2-1 by nlinarith) h₀
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg hg' 2) hx
  have h₃ := mul_le_mul_of_nonneg_right hz hx
  have h₄ := mul_le_mul_of_nonneg_right hu hδ
  have h₅ := mul_nonneg (show 0 ≤ A^2-A by nlinarith) hb
  have h₆ := div_mul_cancel₀ θ hr.ne'
  unfold major Z base at *
  linear_combination 12*hg' + 12*h₅ + 6*h₁ + 24*h₂ + 6*h₃ + h₄ - 2*h₆ + 2*ht

theorem absorb (hr : 0 < r) (hr' : r ≤ 1/2) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hA : 1 ≤ A) (ht : θ ≤ r^2/1000) :
    A^2*major r x + θ/r + θ ≤ shape r A x := by
  have h₁ : 6*r ≤ major r x := by
    have h := major_min hr.le hr' hx hx'
    unfold base at h
    nlinarith
  have h₂ := mul_le_mul_of_nonneg_right (show 1 ≤ A^2 by nlinarith) (major_pos hr hr' hx hx').le
  have h₃ : θ/r ≤ r/1000 := by rw [div_le_iff₀ hr]; linarith
  unfold shape
  nlinarith

theorem test_corners (hr : 0 < r) (hr' : r ≤ 1/2) (h : regime r n a) :
    test r n 1 + 3*test r n (1/3) ≤ 4 := by
  obtain ⟨hn,ht,_⟩ := h.params hr'
  have hd := slope_pos hr hr' hn
  have hu := slope_high hr hr' ht
  unfold test
  rw [max_eq_left (by nlinarith : 0 ≤ 1+slope r n*(1-(1-r)))]
  rcases le_total (1+slope r n*(1/3-(1-r))) 0 with e|e
  · rw [max_eq_right e]; linarith
  rw [max_eq_left e]
  nlinarith

theorem close_strong (hr : 0 < r) (hr' : r ≤ 1/2) (h : regime r n a)
    (hA : 1 ≤ A) (hg : G ≤ A*base r) (hg' : A*base r-θ/6 ≤ G)
    (ht : 0 ≤ θ) (ht' : θ ≤ r^2/1000) (hm : 0 ≤ m)
    (hl : r + slope r n*(G-base r) ≤ (test r n 1 + 3*test r n (1/3))*m +
      price r*(3*G/4) + cost r A a*a + θ/(2*price r)*(9/8)) :
    r/240 < m := by
  obtain ⟨hn,hnr,_⟩ := h.params hr'
  have hs := slope_pos hr hr' hn
  have hp := price_pos hr'
  have hx : 0 < 1-r := by linarith
  have he : price r*(3*G/4) ≤ A*r/3 := by
    unfold price
    field_simp
    unfold base at hg
    linarith
  have hc : cost r A a*a = 97/150*(A*r) := by
    rw [cost,div_mul_cancel₀ _ h.pos.ne',unitCost]
    ring
  have hu : θ/(2*price r)*(9/8) ≤ 2*θ := by
    unfold price
    field_simp
    nlinarith [mul_nonneg ht hr.le]
  have hd : slope r n*θ ≤ r/500 := by
    linarith [mul_le_mul_of_nonneg_left ht' hs.le,
      mul_le_mul_of_nonneg_right (slope_high hr hr' hnr) hr.le]
  have ht₁ : θ ≤ r/2000 := by nlinarith
  have hb : (A-1)*r ≤ slope r n*((A-1)*base r) := by
    unfold base
    linarith [mul_le_mul_of_nonneg_left (slope_low hr hr' hn)
      (mul_nonneg (sub_nonneg.mpr hA) hr.le)]
  have hh := mul_le_mul_of_nonneg_left hg' hs.le
  linarith only [mul_le_mul_of_nonneg_right (test_corners hr hr' h) hm,hr,
      mul_le_mul_of_nonneg_right hA hr.le,hh,hb,hd,ht₁,hu,hc,he,hl]

theorem close (hr : 0 < r) (hr' : r ≤ 1/2) (h : regime r n a)
    (hA : 1 ≤ A) (hg : G ≤ A*base r) (hg' : A*base r-θ/6 ≤ G)
    (ht : 0 ≤ θ) (ht' : θ ≤ r^2/1000) (hm : 0 ≤ m)
    (hl : r + slope r n*(G-base r) ≤ (test r n 1 + 3*test r n (1/3))*m +
      price r*(3*G/4) + cost r A a*a + θ/(2*price r)*(9/8)) :
    r/300 < m := by
  exact lt_trans (by linarith only [hr]) (close_strong hr hr' h hA hg hg' ht ht' hm hl)

end CubicXY.Test
