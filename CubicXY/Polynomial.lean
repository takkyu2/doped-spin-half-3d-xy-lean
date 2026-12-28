module

public import CubicXY.Series

/-! Polynomial verification of the middle and high minority-density intervals. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Test

variable {r x : ℝ}

/-- Product-state bond correlation. -/
def base (r : ℝ) := r*(1-r)
def Z (r : ℝ) := (1-2*r)^2-4*base r^2
def major (r x : ℝ) := 6*(1-2*r^2-Z r*x)
def poly (r : ℝ) := 5-6*r-8*r^2+12*r^3-4*r^4

theorem major_center (r : ℝ) : major r (1-r) = 6*r*poly r := by
  unfold major Z base poly
  ring

theorem major_min (hr : 0 ≤ r) (hr' : r ≤ 1/2) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    12*base r ≤ major r x := by
  unfold major Z
  have h₁ := mul_nonneg (show 0 ≤ 1-2*r by linarith) (show 0 ≤ 1-(1-2*r)*x by nlinarith)
  have h₂ := mul_nonneg (sq_nonneg (base r)) hx
  unfold base at *
  linear_combination 6*h₁ + 24*h₂

theorem major_pos (hr : 0 < r) (hr' : r ≤ 1/2) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 < major r x :=
  (show 0 < 12*base r from by
    unfold base
    exact mul_pos (by norm_num) (mul_pos hr (by linarith))).trans_le (major_min hr.le hr' hx hx')

theorem Z_le (hr : 0 ≤ r) (hr' : r ≤ 1/2) : Z r ≤ 1 := by
  unfold Z
  nlinarith [sq_nonneg (base r)]

theorem Z_lo (hr : 0 ≤ r) (hr' : r ≤ 1/2) : -(1/4) ≤ Z r := by
  have hb : 0 ≤ base r ∧ base r ≤ 1/4 := by
    unfold base
    constructor <;> nlinarith [sq_nonneg (1-2*r)]
  unfold Z
  nlinarith [sq_nonneg (1-2*r)]

theorem change_interval {a b : ℝ} (ha : a ≤ r) (hb : r < b) :
    ∃ y : ℝ, 0 ≤ y ∧ r = (a + b*y)/(1+y) := by
  have h : 0 < b-r := sub_pos.mpr hb
  have he := div_nonneg (sub_nonneg.mpr ha) h.le
  refine ⟨_,he,?_⟩
  field_simp
  ring

set_option maxHeartbeats 1000000 in
theorem check_four (hr : 1/14 ≤ r) (hr' : r ≤ 3/10) :
    9 * (43/1000)^2 * poly r < 2 * (467/500) * r * (1-r)^7 := by
  rcases hr'.eq_or_lt with h|h
  · norm_num [poly,h]
  obtain ⟨y,hy,rfl⟩ := change_interval hr h
  rw [← sub_pos]
  unfold poly
  field_simp
  ring_nf
  positivity

theorem check_two (hr : 3/10 ≤ r) (hr' : r ≤ 1/2) :
    9 * (7/80)^2 * poly r < 2 * (467/500) * r * (1-r)^3 := by
  rcases hr'.eq_or_lt with h|h
  · norm_num [poly,h]
  obtain ⟨y,hy,rfl⟩ := change_interval hr h
  rw [← sub_pos]
  unfold poly
  field_simp
  ring_nf
  positivity

end CubicXY.Test
