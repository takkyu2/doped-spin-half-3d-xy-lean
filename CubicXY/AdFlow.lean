module

public import CubicXY.OrbitOverlap

/-! Absolutely convergent series for conjugation in imaginary time. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

abbrev EndOp (X : Type) [Fintype X] := Op X →L[ℝ] Op X
def leftOp (A : Op X) : EndOp X := ContinuousLinearMap.mul ℝ _ A
def rightOp (A : Op X) : EndOp X := (ContinuousLinearMap.mul ℝ (Op X)).flip A
def bracket (A : Op X) := leftOp A - rightOp A

@[simp] theorem leftOp_apply (A B : Op X) : leftOp A B = A*B := rfl
@[simp] theorem rightOp_apply (A B : Op X) : rightOp A B = B*A := rfl
@[simp] theorem bracket_apply (A B : Op X) : bracket A B = adOp A B := rfl

theorem end_series (D : EndOp X) (A : Op X) (s : ℝ) :
    HasSum (fun n : ℕ => (s^n / (n.factorial:ℝ)) • ((D^n) A))
      (NormedSpace.exp (s • D) A) := by
  have h := (ContinuousLinearMap.apply ℝ (Op X) A).hasSum
    (NormedSpace.expSeries_hasSum_exp (𝕂:=ℝ) (s • D))
  have hp (n : ℕ) : ((s • D)^n) A = s^n • ((D^n) A) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih]
      simp only [smul_apply,map_smul,smul_smul,mul_comm s]
  simpa only [NormedSpace.expSeries_apply_eq,hp,ContinuousLinearMap.apply_apply,
    smul_apply,smul_smul,div_eq_inv_mul] using! h

theorem exp_left (H A : Op X) (s : ℝ) :
    NormedSpace.exp (s • leftOp H) A = flow H s * A := by
  have h (n : ℕ) : (leftOp H ^ n) A = H^n * A := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,leftOp_apply,ih,← mul_assoc,pow_succ']
  apply (end_series _ _ _).unique
  simpa only [h,smul_pow,smul_mul_assoc,smul_smul,div_eq_inv_mul] using!
    (flow_series H s).mul_right A

theorem exp_right (H A : Op X) (s : ℝ) :
    NormedSpace.exp (s • rightOp H) A = A * flow H s := by
  have h (n : ℕ) : (rightOp H ^ n) A = A * H^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,rightOp_apply,ih,mul_assoc,pow_succ]
  apply (end_series _ _ _).unique
  simpa only [h,smul_pow,mul_smul_comm,smul_smul,div_eq_inv_mul] using!
    (flow_series H s).mul_left A

def evolve (H : Op X) (s : ℝ) (A : Op X) := flow H s * A * flow H (-s)

theorem evolve_series (H A : Op X) (s : ℝ) :
    HasSum (fun n : ℕ => (s^n / (n.factorial:ℝ)) • ((bracket H ^ n) A))
      (evolve H s A) := by
  have hc : Commute (s • leftOp H) (-s • rightOp H) := by
    apply ContinuousLinearMap.ext
    intro U
    simp only [mul_apply_eq_comp,smul_apply,map_smul,leftOp_apply,rightOp_apply,
      mul_assoc,smul_smul,mul_comm s]
  have he := end_series (bracket H) A s
  have hh : s • bracket H = s • leftOp H + (-s) • rightOp H := by
    apply ContinuousLinearMap.ext
    intro U
    simp only [smul_apply,bracket_apply,adOp,smul_add,smul_neg,_root_.add_apply,leftOp_apply,
      rightOp_apply,neg_smul,sub_eq_add_neg]
  let _ : NormedAlgebra ℚ (EndOp X) := NormedAlgebra.restrictScalars ℚ ℝ (EndOp X)
  have heq : NormedSpace.exp (s • leftOp H + (-s) • rightOp H) =
      NormedSpace.exp (s • leftOp H) * NormedSpace.exp ((-s) • rightOp H) :=
    NormedSpace.exp_add_of_commute (𝔸:=EndOp X) (x:=s • leftOp H) (y:=-s • rightOp H) hc
  rw [hh,heq,
    mul_apply_eq_comp,exp_left,exp_right,← mul_assoc] at he
  exact he

theorem evolve_add (H A B : Op X) (s : ℝ) :
    evolve H s (A+B) = evolve H s A + evolve H s B := by
  simp only [evolve,mul_add,add_mul]

theorem evolve_sum {ι : Type} (H : Op X) (s : ℝ) (S : Finset ι) (f : ι → Op X) :
    evolve H s (∑ i ∈ S, f i) = ∑ i ∈ S, evolve H s (f i) := by
  simp only [evolve,Finset.mul_sum,Finset.sum_mul]

theorem evolve_smul (H A : Op X) (s : ℝ) (z : ℂ) :
    evolve H s (z • A) = z • evolve H s A := by
  simp only [evolve,Matrix.mul_smul,Matrix.smul_mul]

theorem evolve_mul (H A B : Op X) (s : ℝ) :
    evolve H s (A*B) = evolve H s A * evolve H s B := by
  simp only [evolve,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (flow H (-s)),flow_join,neg_add_cancel,flow_zero,one_mul]

theorem evolve_twice (H A : Op X) (s t : ℝ) :
    evolve H s (evolve H t A) = evolve H (s+t) A := by
  rw [evolve,evolve,evolve,← mul_assoc,← mul_assoc,flow_join,mul_assoc,flow_join,
    neg_add,add_comm (-t)]

theorem flow_adj (hh : H.IsHermitian) (s : ℝ) : (flow H s)ᴴ = flow H s := by
  rw [flow,← exp_conjTranspose,conjTranspose_smul,hh.eq,star_trivial]

theorem evolve_adj (hh : H.IsHermitian) (A : Op X) (s : ℝ) :
    (evolve H s A)ᴴ = evolve H (-s) Aᴴ := by
  rw [evolve,evolve,conjTranspose_mul,conjTranspose_mul,flow_adj hh,flow_adj hh,
    neg_neg,mul_assoc]

end CubicXY.Heat
