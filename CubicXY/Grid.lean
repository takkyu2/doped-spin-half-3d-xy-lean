module

public import CubicXY.Convolution
public import CubicXY.Shell

/-! Averages on the torus, folded dispersion and even test polynomials. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Grid

open Real Finset Walk

variable {L : ℕ} {f g : Site L → ℝ}

theorem avg_add (f g : Site L → ℝ) :
    block L (fun p => f p + g p) = block L f + block L g := by
  simp only [block,smul_add,sum_add_distrib]

theorem avg_sub (f g : Site L → ℝ) :
    block L (fun p => f p - g p) = block L f - block L g := by
  simp only [block,smul_sub,sum_sub_distrib]

theorem avg_mul (c : ℝ) (f : Site L → ℝ) :
    block L (fun p => c*f p) = c*block L f := by
  rw [block_formula,block_formula,← mul_sum,mul_div_assoc]

theorem avg_mul' (f : Site L → ℝ) (c : ℝ) :
    block L (fun p => f p*c) = block L f*c := by
  rw [block_formula,block_formula,← sum_mul]
  ring

theorem avg_div (f : Site L → ℝ) (c : ℝ) :
    block L (fun p => f p/c) = block L f/c := by
  simp only [div_eq_mul_inv,avg_mul']

theorem avg_sum {ι : Type} (s : Finset ι) (F : ι → Site L → ℝ) :
    block L (fun p => ∑ i ∈ s, F i p) = ∑ i ∈ s, block L (F i) := by
  simp only [block,Finset.smul_sum]
  rw [sum_comm]

theorem avg_congr (h : ∀ p, f p = g p) : block L f = block L g := congrArg _ (funext h)

theorem avg_nonneg (h : ∀ p, 0 ≤ f p) : 0 ≤ block L f := by
  simpa only [block_const] using block_le L (f:=fun _ => 0) h

theorem avg_shift (f : Site L → ℝ) (x : Site L) :
    block L (fun p => f (x+p)) = block L f := by
  rw [block_formula,block_formula]
  exact congrArg (· / volume L) (Equiv.sum_comp (Equiv.addLeft x) f)

theorem avg_cauchy (f g : Site L → ℝ) :
    (block L (fun p => f p*g p))^2 ≤ block L (fun p => f p^2) * block L (fun p => g p^2) := by
  simp only [block_formula,div_pow,div_mul_div_comm,sq (volume L)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ f g) (mul_pos (volume_pos L) (volume_pos L)).le

def spread (p : Site L) := (cosP p 0^2+cosP p 1^2+cosP p 2^2)/3

theorem angle_sq (p : Site L) (i : Axis) : sinP p i^2+cosP p i^2 = 1 := by
  rw [sinP_eq,cosP_eq,sin_sq_add_cos_sq]

theorem fold_eq (p : Site L) : harmonic 2 p = 2*spread p - 1 := by
  have hh (i : Axis) : cosine 2 (component p i) = 2*cosP p i^2-1 := by
    rw [cosine, Nat.cast_ofNat,two_mul, AddChar.map_add_eq_mul,Complex.mul_re]
    have e := angle_sq p i
    rw [sinP,cosP,tone_axis] at e
    rw [cosP,tone_axis]
    nlinarith
  rw [harmonic,spread]
  change (cosine 2 (component p 0)+cosine 2 (component p 1)+cosine 2 (component p 2))/3 = _
  rw [hh,hh,hh]
  ring

theorem weight_eq (p : Site L) : weightP p = 3*(1-spread p) := by
  unfold weightP spread
  linear_combination angle_sq p 0 + angle_sq p 1 + angle_sq p 2

theorem weight_fold (p : Site L) : weightP p = 3/2*(1-harmonic 2 p) := by
  rw [weight_eq,fold_eq]
  ring

theorem spread_mem (p : Site L) : 0 ≤ spread p ∧ spread p ≤ 1 := by
  have h := weightP_nonneg p
  rw [weight_eq] at h
  exact ⟨by unfold spread; positivity,by linarith⟩

theorem fold_abs (p : Site L) : |harmonic 2 p| ≤ 1 := by
  rw [fold_eq,abs_le]
  constructor <;> linarith [(spread_mem p).1,(spread_mem p).2]

theorem gamma_sq (p : Site L) : gamma p^2 ≤ spread p := by
  unfold gamma spread
  linarith [sq_nonneg (cosP p 0-cosP p 1),sq_nonneg (cosP p 1-cosP p 2),
    sq_nonneg (cosP p 2-cosP p 0)]

theorem weight_high (p : Site L) : weightP p ≤ 3*(1-gamma p^2) := by
  rw [weight_eq]
  linarith [gamma_sq p]

theorem weight_low (p : Site L) (h : 4/5 < gamma p) :
    3*(7/10)*(1-gamma p^2) ≤ weightP p := by
  have hh : ∀ k, cosP p k ≤ 1 := fun k => (le_abs_self _).trans (abs_cosP p k)
  unfold weightP
  have ht (i : Axis) (hi : 2/5 ≤ cosP p i) :
      7/5*(1-cosP p i) ≤ sinP p i^2 := by
    nlinarith [angle_sq p i, mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (hh i))]
  unfold gamma at *
  have h₁ := ht 0 (by linarith [hh 1, hh 2])
  have h₂ := ht 1 (by linarith [hh 0, hh 2])
  have h₃ := ht 2 (by linarith [hh 0, hh 1])
  linarith [sq_nonneg (1-(cosP p 0 + cosP p 1 + cosP p 2)/3)]

theorem even_pow_le {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) : x^(2*n) ≤ 1 := by
  rw [pow_mul]
  exact pow_le_one₀ (sq_nonneg _) (by rw [← sq_abs]; nlinarith [abs_nonneg x])

theorem even_pow_nn (x : ℝ) (n : ℕ) : 0 ≤ x^(2*n) := by
  rw [pow_mul]; positivity

end CubicXY.Grid
