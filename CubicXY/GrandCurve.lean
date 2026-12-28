module

public import CubicXY.HeatLinks

/-! Curvature of the unrestricted trace for a general Hermitian path. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {f g : ℝ → Op X}

theorem Hessian_le (s : Levels H) (hf : ∀ x, (f x).IsHermitian)
    (hd : ∀ x, HasDerivAt f (g x) x) (he : HasDerivAt g (-B) 0)
    (h₀ : f 0 = H) (h₁ : g 0 = A) (hm : ∀ x, part (f x) ≤ part H) :
    action H none A A ≤ (moment (law H) B).re := by
  let w x := part (f x)
  let z x := (NormedSpace.exp (f x) * g x).trace.re
  have hw (x) : HasDerivAt w (z x) x := deriv_part (hf x) (hd x)
  have h : HasDerivAt z (Z H none *
      (action H none A A - (moment (law H) B).re)) 0 := by
    have hf' : HasDerivAt f A 0 := h₁ ▸ hd 0
    have hh := deriv_trace ((deriv_exp hf').mul he)
    rw [h₀,h₁,trace_add,Complex.add_re,Matrix.mul_neg,trace_neg,Complex.neg_re] at hh
    have hv : (NormedSpace.exp H * B).trace.re = Z H none * (moment (law H) B).re := by
      simpa only [restricted,mask,one_mul,state_all] using s.normalized (admissible_all X) B
    rw [hv] at hh
    rw [mul_sub,action,mul_div_cancel₀ _ (s.positive _ (admissible_all X)).ne',mask,one_mul,
      sub_eq_add_neg]
    exact hh
  have hn := (second_at_max hw (fun x => (hm x).trans_eq (by unfold w; rw [h₀])) h).2
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hn (s.positive _ (admissible_all X)))

theorem part_shift (A : Op X) (c : ℝ) :
    part (A + (c:ℂ) • (1 : Op X)) = exp c * part A := by
  have he : NormedSpace.exp ((c:ℂ) • (1 : Op X)) = (exp c:ℂ) • (1 : Op X) := by
    rw [← diagonal_one,← diagonal_smul,← diagonal_smul,exp_diagonal]
    congr 1
    funext i
    rw [Pi.coe_exp,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_one,mul_one,Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]
  rw [part,part,Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),he,
    Matrix.mul_smul,mul_one,trace_smul,smul_eq_mul,real_mul_re]

theorem part_gate {U : Op X} (hu : IsGate U) (B : Op X) : part (act U B) = part B := by
  rw [part,part,← act_exp hu,gate_trace hu]

theorem thermal_majorant {U : Op X} (hu : IsGate U)
    (h : Under (act U A + (c:ℂ) • (1 : Op X)) (act U B + (c:ℂ) • (1 : Op X))) :
    part A ≤ part B := by
  apply (mul_le_mul_iff_right₀ (exp_pos c)).mp
  rw [← part_gate hu A,← part_gate hu B,← part_shift,← part_shift]
  exact h.heat.trace

end CubicXY.Heat
