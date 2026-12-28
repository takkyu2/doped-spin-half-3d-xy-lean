module

public import CubicXY.Untouched
public import CubicXY.FieldIndependence

/-! Expansion in the magnetic fugacity and strict finite differences of the log trace. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X E : Type} [Fintype X] {A B : Op X} {x : X} {a b m c d : ℝ}

theorem num_diag (X : Type) [Fintype X] :
    numOp X = Matrix.diagonal (fun i => (countBits i : ℂ)) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext i
  rw [number_act,Matrix.mulVec_diagonal]

theorem num_herm (X : Type) [Fintype X] : (numOp X).IsHermitian := by
  simp [IsHermitian,numOp,Matrix.conjTranspose_sum,hop_adj]

def bias (A : Op X) (a : ℝ) := A + (a:ℂ) • numOp X

theorem bias_herm (ha : A.IsHermitian) (a : ℝ) : (bias A a).IsHermitian :=
  ha.add (by simp [IsHermitian,(num_herm X).eq])

theorem bias_exp (hc : Commute (numOp X) A) (a : ℝ) :
    NormedSpace.exp (bias A a) = NormedSpace.exp A *
      Matrix.diagonal (fun σ => (exp (a * countBits σ) : ℂ)) := by
  rw [bias,Matrix.exp_add_of_commute _ _ (hc.symm.smul_right (a:ℂ)),num_diag,
    ← Matrix.diagonal_smul,Matrix.exp_diagonal]
  congr 2
  funext i
  rw [Pi.coe_exp,Pi.smul_apply,smul_eq_mul,Complex.ofReal_exp,Complex.ofReal_mul,
    Complex.exp_eq_exp_ℂ,Complex.ofReal_intCast]

theorem tilt_eq (hc : Commute (numOp X) A) (a : ℝ) :
    tilt (NormedSpace.exp A) a = part (bias A a) := by
  simp only [part,bias_exp hc,Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,tilt,weighted,nBits_count,
    mul_comm]

theorem gen_bias (t T μ : ℝ) (L : ℕ) :
    gen t T μ L = bias (gen t T 0 L) (μ/T) := by
  rw [gen,gen,bare_field t μ,bias,smul_sub,smul_smul,neg_mul,neg_smul,neg_smul,sub_neg_eq_add,
    Complex.ofReal_div,div_eq_mul_inv,Complex.ofReal_inv,mul_comm (↑T:ℂ)⁻¹]

theorem benefit_log (ha : A.IsHermitian) (hc : Commute (numOp X) A)
    (a b : ℝ) (M : ℝ)
    (h : ∀ c d, M * part (bias A ((a+b)/2)) ≤ benefit (NormedSpace.exp A) a b c d) :
    M ≤ log (part (bias A a)) + log (part (bias A b)) -
      2 * log (part (bias A ((a+b)/2))) := by
  let z (x) := log (part (bias A x))
  let u := (a+b)/2
  have h₁ (x) : exp (z u - z x) * part (bias A x) = part (bias A u) := by
    unfold z
    rw [exp_sub,exp_log (part_pos (bias_herm ha _)),exp_log (part_pos (bias_herm ha _)),
      div_mul_cancel₀ _ (part_pos (bias_herm ha _)).ne']
  have he := h (z u - z a) (z u - z b)
  rw [benefit,tilt_eq hc,tilt_eq hc,tilt_eq hc,h₁,h₁] at he
  apply (mul_le_mul_iff_left₀ (part_pos (bias_herm ha u))).mp
  unfold z u at he
  unfold u
  linarith

end CubicXY.Heat
