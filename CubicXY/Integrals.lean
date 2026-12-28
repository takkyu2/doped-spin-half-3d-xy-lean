module

public import CubicXY.Signs

/-! The three folded cubic trigonometric-moment estimates, directly on the grid. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Grid

open Walk Real Finset
variable {L : ℕ}

theorem fourth_coord (hL : 1 ≤ L) (k : Axis) :
    block L (fun p => cosP p k^4) = 3/8 := by
  have he (p : Site L) : cosP p k = cosine 1 (exchangeAxes L k p).1 := by
    rw [cosP,tone_axis,cosine,Nat.cast_one,one_mul]
    fin_cases k <;> rfl
  rw [avg_congr (fun p => congrArg (fun x : ℝ => x^4) (he p)), block_formula,
    Equiv.sum_comp (exchangeAxes L k) (fun p => cosine 1 p.1^4),Fintype.sum_prod_type]
  have hc : ((Fintype.card (Coord L × Coord L)):ℝ) = ((L+4:ℕ):ℝ)^2 := by
    simp [Coord,ZMod.card,sq]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,hc]
  rw [cosine_sum (by decide) (by omega),side_volume]
  have e : oneMoment 4 = 3/8 := by norm_num [oneMoment,Walk.central,Nat.centralBinom_eq_two_mul_choose,Nat.choose]
  rw [e]
  have : 0 < ((L+4:ℕ):ℝ) := by positivity
  field_simp

theorem spread_second (hL : 1 ≤ L) :
    block L (fun p => spread p^2) = 7/24 := by
  have he (p : Site L) : spread p^2 =
      (1 + 2*harmonic 2 p^(2*0+1) + harmonic 2 p^(2*1))/4 := by
    rw [unfold_fold]
    ring
  rw [avg_congr he,avg_div,avg_add,avg_add,avg_mul,block_const,
    fold_odd (by omega),fold_even (by omega)]
  norm_num [six_returns 1 (by decide)]

theorem variance_avg (hL : 1 ≤ L) : block L variance = 1/4 := by
  rw [avg_congr (variance_alt (L:=L)),avg_sub,avg_add,avg_add,
    fourth_coord hL,fourth_coord hL,fourth_coord hL,avg_mul,spread_second hL]
  norm_num

theorem variance_div (p : Site L) : 4/7*variance p ≤ variance p/√(weightP p) := by
  have hs := (spread_mem p).1
  rcases (weightP_nonneg p).eq_or_lt with he|he
  · have hz : spread p = 1 := by linarith [weight_eq p]
    have h (i : Axis) : cosP p i^2 = 1 := by
      have hh := angle_sq p i
      have hb : sinP p i^2 ≤ weightP p := by
        rw [weightP]
        fin_cases i <;> simp <;>
          nlinarith [sq_nonneg (sinP p 0),sq_nonneg (sinP p 1),sq_nonneg (sinP p 2)]
      nlinarith [sq_nonneg (sinP p i)]
    simp [variance,h,hz]
  have ht : √(weightP p) ≤ 7/4 :=
    sqrt_le_iff.mpr ⟨by norm_num,by linarith [weight_eq p]⟩
  rw [le_div_iff₀ (sqrt_pos.mpr he)]
  linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ variance p by unfold variance; positivity)]

/-- Elementary torus bounds for all sufficiently large even boxes.
Inverse weights at the corners are set to zero. -/
theorem three_estimates : ∀ᶠ L : ℕ in atTop, Even (L+4) →
    block L (fun p => max (gamma p) 0^2 / √(weightP p)) < 7/80 ∧
    block L (fun p => max (gamma p) 0^4 / √(weightP p)) < 43/1000 ∧
    block L (fun p => max (gamma p) 0^2 / weightP p) < 1/8 := by
  filter_upwards [inv_estimate,sqrt_bounds,eventually_ge_atTop 1] with L hi hs hL he
  rw [avg_two he sqrt,avg_four he,avg_two he (fun w => w)]
  have hv := block_le L variance_div
  rw [avg_mul,variance_avg hL] at hv
  exact ⟨by linarith [hs.1],by linarith [hs.2],by linarith [hi.1]⟩

end CubicXY.Grid
