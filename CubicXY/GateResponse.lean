module

public import CubicXY.HeatFourth

/-! Orthogonality for distinct characters of a unitary symmetry of the Gibbs operator. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {U : Op X}

theorem gate_stack (hu : IsGate U) : IsGate (stack U 1) := by
  rw [IsGate,stack_adjoint,stack_mul,show Uᴴ*U = 1 from hu,conjTranspose_one,one_mul,stack_one]

theorem act_stack (U A B : Op X) :
    act (stack U 1) (stack A B) = stack (act U A) B := by
  rw [act,stack_adjoint,stack_mul,stack_mul,conjTranspose_one,one_mul,mul_one]; rfl

theorem stack_preserves (hu : IsGate U) (he : act U H = H) :
    act (stack U 1) (lift2 H) = lift2 H := by
  rw [lift_stack,act_add,act_stack,act_stack,he,hu.one]

theorem interlayer_act {z : ℂ} (he : act U A = z • A) :
    act (stack U 1) (interlayer A) = conj z • interlayer A := by
  rw [interlayer,act_stack,act_adj,he,conjTranspose_smul,Complex.star_def,stack,stack,
    extend_smul,Matrix.smul_mul]

namespace Levels

variable (s : Levels H)

include s in
theorem complex_dexp (z : ℂ) (A : Op X) :
    dexp H (z • A) = z • dexp H A := by
  apply s.mat_inj
  ext i j : 1
  rw [s.mat_dexp,s.mat_smul,s.mat_smul,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul,s.mat_dexp,mul_left_comm]

include s in
theorem symmetric (A B : Op X) : action H none A B = action H none B A := by
  rw [s.action_eq,s.action_eq,sum_comm]
  simp only [coeff_full]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [secant_comm,mul_comm (s.mat A _ _)]

include s in
theorem separate (hu : IsGate U) (he : act U H = H) {z w : ℂ} (hz : z*w ≠ 1)
    (ha : act U A = z • A) (hb : act U B = w • B) : action H none A B = 0 := by
  have ht := gate_trace hu (dexp H A * B)
  rw [hu.act_mul,act_dexp hu,he,ha,hb,s.complex_dexp,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,trace_smul,smul_eq_mul] at ht
  have hh : (dexp H A * B).trace = 0 := by
    by_contra hn
    exact hz (mul_right_cancel₀ hn (ht.trans (one_mul _).symm))
  simp only [action,mask,one_mul,hh,Complex.zero_re,zero_div]

end Levels

theorem act_smulR (U A : Op X) (a : ℝ) : act U (a • A) = a • act U A := by
  rw [← Complex.coe_smul,act_smul,Complex.coe_smul]

theorem action_expand (H A B C D : Op X) :
    action H none (A+B) (C+D) =
      action H none A C + action H none A D + (action H none B C + action H none B D) := by
  simp only [action,map_add,Matrix.mul_add,Matrix.add_mul,trace_add,Complex.add_re,add_div]
  ring

end CubicXY.Heat
