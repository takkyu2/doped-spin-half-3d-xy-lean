module

public import CubicXY.Tangent

/-! Pointwise dual bounds. B in this file includes the factor w. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Test

open Real

variable {a B b C f k u v w θ : ℝ}

/-- Sharp cubic Young inequality, written without cube roots. -/
theorem cubic_young (hb : 0 ≤ b) (hv : 0 ≤ v) (h : 4*u^3 ≤ 27*b*v^2) : u ≤ b+v := by
  by_contra! hn
  have hu := pow_lt_pow_left₀ hn (by positivity) (by decide : 3 ≠ 0)
  have ht := mul_nonneg (sq_nonneg (2*b-v)) (show 0 ≤ b+4*v by positivity)
  linarith

theorem quadratic_young (h : u^2 ≤ 4*b*v) (hb : 0 ≤ b) (hv : 0 ≤ v) : u ≤ b+v := by
  nlinarith [sq_nonneg (b-v),sq_nonneg (u-(b+v))]

theorem dual_cubic (hB : 0 ≤ B) (hk : 0 < k) (hw : 0 < w) (hf : 0 ≤ f) (hv : 0 ≤ v)
    (hc : w*a^3 ≤ B*C) (hm : 4*f^3*C ≤ 27*k*v^2) :
    f*a ≤ k*B + v/√w := by
  apply cubic_young (by positivity) (by positivity)
  rw [div_pow,sq_sqrt hw.le,← mul_div_assoc,le_div_iff₀ hw]
  linear_combination (4*f^3)*hc + B*hm

theorem dual_quadratic (hB : 0 ≤ B) (hk : 0 < k) (hw : 0 < w) (ht : 0 ≤ θ)
    (hc : w*a^2 ≤ 2*θ*B) :
    f*a ≤ k*B + θ*f^2/(2*k*w) := by
  apply quadratic_young _ (by positivity) (by positivity)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linear_combination (2*k*f^2)*hc

theorem weaken (ha : 0 ≤ a) (hB : 0 ≤ B) (hw : 0 < w) (hC : 0 < C) (ht : 0 ≤ θ)
    (hc : (w*a^2)^2 ≤ C*a*w*B+4*θ^2*B^2) :
    w*a^3 ≤ B*(C+2*θ*a) := by
  rcases le_total (w*a^2) (2*θ*B) with hl|hl
  · linear_combination a*hl + mul_nonneg hB hC.le
  rcases ha.eq_or_lt with h|h
  · rw [← h]; simpa using mul_nonneg hB hC.le
  apply le_of_mul_le_mul_left _ (show 0 < w*a by positivity)
  linear_combination hc + (2*θ*B)*hl

theorem split (ha : 0 ≤ a) (hB : 0 ≤ B) (hw : 0 < w) (hC : 0 < C) (ht : 0 ≤ θ)
    (hc : (w*a^2)^2 ≤ C*a*w*B+4*θ^2*B^2) :
    ∃ x y b d : ℝ, x+y = a ∧ 0 ≤ b ∧ 0 ≤ d ∧ b+d ≤ B ∧ w*x^3 ≤ b*C ∧ w*y^2 ≤ 2*θ*d := by
  let q := C + 2*θ*a
  have hp : 0 < q := by unfold q; positivity
  have hm : w*a^3 ≤ B*q := weaken ha hB hw hC ht hc
  refine ⟨a*C/q,2*θ*a^2/q,w*a^3*C/q^2,2*θ*w*a^4/q^2,?_,by positivity,by positivity,?_,?_,?_⟩
  · field_simp
    unfold q
    ring
  · rw [← add_div,div_le_iff₀ (by positivity)]
    calc
      _ = w*a^3*q := by unfold q; ring
      _ ≤ _ := by rw [sq,← mul_assoc]; exact mul_le_mul_of_nonneg_right hm hp.le
  · field_simp
    unfold q
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · field_simp
    exact le_of_eq (by ring)

/-- Scalar thermal duality bound with unit final multiplier.
The inequality includes zero temperature; applying it to a thermal spectral
measure additionally requires the quartic mode hypothesis. -/
theorem dual (ha : 0 ≤ a) (hB : 0 ≤ B) (hk : 0 < k) (hw : 0 < w) (hC : 0 < C)
    (ht : 0 ≤ θ) (hf : 0 ≤ f) (hv : 0 ≤ v)
    (hc : (w*a^2)^2 ≤ C*a*w*B+4*θ^2*B^2) (hm : 4*f^3*C ≤ 27*k*v^2) :
    f*a ≤ k*B + v/√w + θ*f^2/(2*k*w) := by
  obtain ⟨x,y,b,d,he,hb,hd,hbd,hx,hy⟩ := split ha hB hw hC ht hc
  rw [← he,mul_add]
  linarith only [dual_cubic hb hk hw hf hv hx hm,
    dual_quadratic (f:=f) hd hk hw ht hy,mul_le_mul_of_nonneg_left hbd hk.le]

end CubicXY.Test
