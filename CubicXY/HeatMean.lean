module

public import CubicXY.KernelWeights

/-! An exponential secant bound valid also at a repeated level. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

theorem sinh_lower (ha : 0 < a) : a ≤ sinh a := by
  obtain ⟨x,_,h⟩ := exists_hasDerivAt_eq_slope sinh cosh ha continuous_sinh.continuousOn
    (fun _ _ => hasDerivAt_sinh _)
  have h₁ := one_le_cosh x
  rw [h,sinh_zero,sub_zero,sub_zero,le_div_iff₀ ha,one_mul] at h₁
  exact h₁

theorem mean_secant (a b : ℝ) : exp ((a+b)/2) ≤ secant a b := by
  have h (a b : ℝ) (hl : a < b) : exp ((a+b)/2) ≤ secant a b := by
    have hv := sinh_lower (half_pos (sub_pos.mpr hl))
    rw [sinh_eq] at hv
    have hw := mul_le_mul_of_nonneg_left hv (exp_pos ((a+b)/2)).le
    rw [← mul_div_assoc,← mul_div_assoc,mul_sub _ (exp _) (exp _),← exp_add,← exp_add,
      show (a+b)/2+(b-a)/2 = b by ring,show (a+b)/2+-((b-a)/2) = a by ring] at hw
    rw [secant,ite_eq_right hl.ne,le_div_iff₀ (sub_pos.mpr hl)]
    linarith
  rcases lt_trichotomy a b with he|he|he
  · exact h _ _ he
  · rw [he,secant_same,add_self_div_two]
  rw [add_comm,secant_comm]
  exact h _ _ he

theorem secant_sq (a b : ℝ) :
    (exp a + exp b)^2 ≤ secant a b * (secant a b * ((b-a)^2+4)) := by
  have hh := pow_le_pow_left₀ (exp_pos _).le (mean_secant a b) 2
  rw [sq (exp _),← exp_add,add_halves,exp_add] at hh
  have he := congrArg (fun x : ℝ => x^2) (secant_mul a b)
  linarith

theorem sum_squares {ι : Type} [Fintype ι] {f g h : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i)
    (hb : ∀ i, f i ^ 2 ≤ g i * h i) :
    (∑ i, f i)^2 ≤ (∑ i, g i) * (∑ i, h i) := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => √(g i)) (fun i => √(h i))
  simpa only [sq_sqrt (hg _),sq_sqrt (hh _)] using!
    (show (∑ i, f i)^2 ≤ (∑ i, √(g i)^2) * ∑ i, √(h i)^2 from
      le_trans (pow_le_pow_left₀ (sum_nonneg fun i _ => hf i)
        (sum_le_sum fun i _ => by rw [← sqrt_mul (hg i)]; exact le_sqrt_of_sq_le (hb i)) _) hs)

end CubicXY.Heat
