module

public import CubicXY.Stack

/-! Products and first moments of thermal transitions between independent layers. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

theorem stack_ad (H A B : Op X) :
    adOp (lift2 H) (stack A B) =
      stack (adOp H A) B + stack A (adOp H B) := by
  rw [adOp,lift_stack,Matrix.add_mul,Matrix.mul_add,stack_mul,stack_mul,stack_mul,stack_mul,
    one_mul,one_mul,mul_one,mul_one]
  simp only [adOp,stack,extend_sub,Matrix.sub_mul,Matrix.mul_sub]
  abel

theorem lift_comm (h : Commute H A) : Commute (lift2 H) (lift2 A) := by
  rw [lift_stack,lift_stack]
  unfold Commute SemiconjBy
  simp only [Matrix.add_mul,Matrix.mul_add,stack_mul,one_mul,mul_one,h.eq]
  abel

theorem pair_levels (hh : H.IsHermitian) (hc : Commute (numOp _) H) :
    Nonempty (Levels (lift2 H)) :=
  levels_exist (lift_herm hh) (by rw [lift_number]; exact lift_comm hc)

theorem stack_law (hh : H.IsHermitian) (A B : Op X) :
    moment (law (lift2 H)) (stack A B) = moment (law H) A * moment (law H) B := by
  rw [law_work (lift_herm hh),lift_exp,stack_mul,stack_trace,stack_trace,
    law_work hh,law_work hh,div_mul_div_comm]

theorem lift_law (hh : H.IsHermitian) (A : Op X) :
    moment (law (lift2 H)) (lift2 A) = 2*moment (law H) A := by
  have hm : Rep (law H) := ensemble_family (law_ensemble hh)
  have he : moment (law H) 1 = 1 := by rw [← wordOp_nil,hm.word,ensemble_empty (law_ensemble hh)]
  rw [lift_stack A,moment_add,stack_law hh,stack_law hh,he,mul_one,one_mul,two_mul]

theorem strength_cplx (hh : H.IsHermitian) (A : Op X) :
    moment (law H) (Aᴴ*A) = (strength H A:ℂ) := by
  have hm : Rep (law H) := ensemble_family (law_ensemble hh)
  obtain ⟨x,hx⟩ := Complex.conj_eq_iff_real.mp (show conj (moment (law H) (Aᴴ*A)) =
      moment (law H) (Aᴴ*A) by rw [← hm.adj,conjTranspose_mul,conjTranspose_conjTranspose])
  rw [strength,hx,Complex.ofReal_re]

theorem strength_nn (hh : H.IsHermitian) (A : Op X) : 0 ≤ strength H A :=
  (show Rep (law H) from ensemble_family (law_ensemble hh)).square A

theorem stack_strength (hh : H.IsHermitian) (A B : Op X) :
    strength (lift2 H) (stack A B) = strength H A * strength H B := by
  rw [strength,stack_adjoint,stack_mul,stack_law hh,strength_cplx hh A,strength_cplx hh B,
    real_mul_re,Complex.ofReal_re]

theorem stack_first (hh : H.IsHermitian) (A B : Op X) :
    first (lift2 H) (stack A B) = first H A * strength H B + strength H A * first H B := by
  rw [first,stack_adjoint,stack_ad,Matrix.mul_add,stack_mul,stack_mul,moment_add,stack_law hh,
    stack_law hh,strength_cplx hh B,strength_cplx hh A,Complex.add_re,Complex.mul_re,
    real_mul_re,Complex.ofReal_re,Complex.ofReal_im]
  unfold first
  ring

def interlayer (A : Op X) := stack Aᴴ A

theorem interlayer_adjoint (A : Op X) : (interlayer A)ᴴ = stack A Aᴴ := by
  rw [interlayer,stack_adjoint,conjTranspose_conjTranspose]

theorem interlayer_square (hh : H.IsHermitian) (hc : Commute (numOp _) H) (A : Op X) :
    (2*(strength H A * strength H Aᴴ))^2 ≤ susceptibility (lift2 H) (interlayer A) *
      (2*(first H Aᴴ * strength H A + strength H Aᴴ * first H A) +
        4 * susceptibility (lift2 H) (interlayer A)) := by
  obtain ⟨s⟩ := pair_levels hh hc
  have h := s.thermal_square (interlayer A)
  rw [interlayer_adjoint,interlayer,stack_strength hh,stack_strength hh,stack_first hh,stack_first hh] at h
  unfold interlayer
  convert h using 1 <;> ring

end CubicXY.Heat
