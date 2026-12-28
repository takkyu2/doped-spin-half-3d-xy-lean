module

public import CubicXY.FoldSums

/-! Exact sign averaging on the even subfamily of cubic tori. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Grid

open Real Finset

variable {L : ℕ}

def half (L : ℕ) : Coord L := (((L+4)/2:ℕ):Coord L)
def offset (x y z : Bool) : Site L :=
  (if x then half L else 0, if y then half L else 0, if z then half L else 0)

theorem half_char (he : Even (L+4)) : ZMod.stdAddChar (half L) = -1 := by
  let p : Site L := (half L,0,0)
  have hh : 2*(((L+4)/2:ℕ):ℝ) = L+4 := by
    obtain ⟨m,hm⟩ := he
    exact_mod_cast (show 2*((L+4)/2) = L+4 by omega)
  have h₀ : angle (half L) = π := by
    rw [angle,half,ZMod.val_natCast_of_lt (by omega),div_eq_iff (by positivity)]
    linear_combination π*hh
  have ha := tone_angle p 0
  rw [tone_axis,show component p 0 = half L by rfl,h₀,Complex.exp_pi_mul_I] at ha
  exact ha

def changeSign (x : Bool) (a : ℝ) := if x then -a else a

theorem sign_rule (he : Even (L+4)) (p : Site L) (x y z : Bool) :
    cosP (offset x y z + p) 0 = changeSign x (cosP p 0) ∧
    cosP (offset x y z + p) 1 = changeSign y (cosP p 1) ∧
    cosP (offset x y z + p) 2 = changeSign z (cosP p 2) := by
  have h (b : Bool) (w : ℂ) : (ZMod.stdAddChar (if b then half L else 0)*w).re =
      changeSign b w.re := by
    cases b <;> simp [half_char he,changeSign]
  simp only [cosP,add_tone]
  simp only [tone_axis]
  exact ⟨h _ _,h _ _,h _ _⟩

theorem weight_shift (he : Even (L+4)) (p : Site L) (x y z : Bool) :
    weightP (offset x y z + p) = weightP p := by
  obtain ⟨ha,hb,hc⟩ := sign_rule he p x y z
  have h (b : Bool) (u : ℝ) : changeSign b u ^ 2 = u ^ 2 :=
    by cases b <;> simp [changeSign]
  simp only [weight_eq,spread,ha,hb,hc,h]

theorem gamma_shift (he : Even (L+4)) (p : Site L) (x y z : Bool) :
    gamma (offset x y z + p) =
      (changeSign x (cosP p 0) + changeSign y (cosP p 1) + changeSign z (cosP p 2))/3 := by
  obtain ⟨ha,hb,hc⟩ := sign_rule he p x y z
  rw [gamma,ha,hb,hc]

theorem half_positive (he : Even (L+4)) (n : ℕ) (hn : 0 < n) (F : ℝ → ℝ → ℝ) :
    block L (fun p => max (gamma p) 0 ^ (2*n) * F (weightP p) (gamma p^2)) =
    block L (fun p => gamma p ^ (2*n) * F (weightP p) (gamma p^2))/2 := by
  let f (p : Site L) := max (gamma p) 0 ^ (2*n) * F (weightP p) (gamma p^2)
  let q : Site L := offset true true true
  have ha (p : Site L) : gamma (q+p) = -gamma p := by
    rw [gamma_shift he]
    simp [gamma,changeSign]
    ring
  have hh (p : Site L) : f p + f (q+p) = gamma p^(2*n) * F (weightP p) (gamma p^2) := by
    unfold f
    rw [ha,neg_sq,show weightP (q+p) = weightP p from weight_shift he _ _ _ _]
    rcases le_total (gamma p) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_pow (by omega : 2*n ≠ 0),
        zero_mul,zero_add,pow_mul,neg_sq,← pow_mul]
    rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),zero_pow (by omega : 2*n ≠ 0),
      zero_mul,add_zero]
  have ht := avg_congr hh
  rw [avg_add,avg_shift] at ht
  change block L f = _
  linarith

def variance (p : Site L) :=
  (cosP p 0^2-spread p)^2 + (cosP p 1^2-spread p)^2 + (cosP p 2^2-spread p)^2

theorem variance_alt (p : Site L) : variance p =
    cosP p 0^4 + cosP p 1^4 + cosP p 2^4 - 3*spread p^2 := by
  unfold variance spread
  ring

theorem sign_poly (he : Even (L+4)) (p : Site L) :
    gamma p^2 + gamma (offset true false false+p)^2 +
      gamma (offset false true false+p)^2 + gamma (offset false false true+p)^2 =
      4*(spread p/3) ∧
    gamma p^4 + gamma (offset true false false+p)^4 +
      gamma (offset false true false+p)^4 + gamma (offset false false true+p)^4 =
      4*(7/27*spread p^2-2/81*variance p) := by
  simp only [gamma_shift he]
  simp [changeSign,gamma,variance,spread]
  constructor <;> ring

theorem sign_avg (he : Even (L+4)) (m : ℕ) (g : Site L → ℝ)
    (h : ∀ p : Site L, gamma p^m + gamma (offset true false false+p)^m +
      gamma (offset false true false+p)^m + gamma (offset false false true+p)^m = 4*g p)
    (F : ℝ → ℝ) : block L (fun p => gamma p^m*F (weightP p)) =
      block L (fun p => g p*F (weightP p)) := by
  let f (p : Site L) := gamma p^m*F (weightP p)
  have hh (p : Site L) : f p + f (offset true false false+p) +
      f (offset false true false+p) + f (offset false false true+p) =
      4*(g p*F (weightP p)) := by
    simp only [f,weight_shift he,← add_mul,h,mul_assoc]
  have ha := avg_congr hh
  rw [avg_add,avg_add,avg_add,avg_shift,avg_shift,avg_shift,avg_mul] at ha
  change block L f = _
  linarith

theorem avg_two (he : Even (L+4)) (F : ℝ → ℝ) :
    block L (fun p => max (gamma p) 0^2 / F (weightP p)) =
      block L (fun p => spread p / F (weightP p))/6 := by
  have ht := half_positive he 1 (by decide) (fun w _ => (F w)⁻¹)
  have ha := sign_avg he 2 (fun p => spread p/3) (fun p => (sign_poly he p).1)
    (fun w => (F w)⁻¹)
  change block L (fun p => max (gamma p) 0^(2*1) * (F (weightP p))⁻¹) = _
  norm_num at ht
  rw [ht,ha,← avg_div,← avg_div]
  apply avg_congr
  intro p
  ring

theorem avg_four (he : Even (L+4)) :
    block L (fun p => max (gamma p) 0^4 / √(weightP p)) =
      7/54*block L (fun p => spread p^2/√(weightP p)) -
      1/81*block L (fun p => variance p/√(weightP p)) := by
  have ht := half_positive he 2 (by decide) (fun w _ => (√w)⁻¹)
  have ha := sign_avg he 4 (fun p => 7/27*spread p^2-2/81*variance p)
    (fun p => (sign_poly he p).2) (fun w => (√w)⁻¹)
  change block L (fun p => max (gamma p) 0^4 * (√(weightP p))⁻¹) = _
  norm_num at ht
  rw [ht,ha,← avg_div,← avg_mul,← avg_mul,← avg_sub]
  apply avg_congr
  intro p
  ring

end CubicXY.Grid
