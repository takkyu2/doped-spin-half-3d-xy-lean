module

public import CubicXY.Masks
public import CubicXY.LieStep

/-! Tangent map of the exponential on commuting and commutator directions. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

def dexp (H : Op X) := fderiv ℝ (NormedSpace.exp : Op X → Op X) H

theorem deriv_exp {f : ℝ → Op X} (h : HasDerivAt f A a) :
    HasDerivAt (fun x => NormedSpace.exp (f x)) (dexp (f a) A) a :=
  (NormedSpace.exp_analytic (𝕂 := ℝ) (f a)).differentiableAt.hasFDerivAt.comp_hasDerivAt a h

theorem dexp_comm (hc : Commute H A) : dexp H A = NormedSpace.exp H * A := by
  have hd := deriv_exp (((hasDerivAt_id' (0:ℝ)).smul_const A).const_add H)
  simp only [one_smul,zero_smul,add_zero] at hd
  have he : (fun x : ℝ => NormedSpace.exp (H+x • A)) =
      fun x => NormedSpace.exp H * flow A x :=
    funext fun x => Matrix.exp_add_of_commute _ _ (hc.smul_right x)
  rw [he] at hd
  exact hd.unique ((flow_diff A).const_mul _)

theorem flow_conj (A H : Op X) (x : ℝ) :
    NormedSpace.exp (flow A x * H * flow (-A) x) =
      flow A x * NormedSpace.exp H * flow (-A) x := by
  let y : (Op X)ˣ := ⟨flow A x,flow (-A) x,by
    rw [flow,flow,smul_neg,← Matrix.exp_add_of_commute _ _ (Commute.refl (x • A)).neg_right,
      add_neg_cancel,NormedSpace.exp_zero],by
    rw [flow,flow,smul_neg,← Matrix.exp_add_of_commute _ _ (Commute.refl (x • A)).neg_left,
      neg_add_cancel,NormedSpace.exp_zero]⟩
  exact NormedSpace.exp_units_conj y H

theorem deriv_conj (A H : Op X) :
    HasDerivAt (fun x => flow A x * H * flow (-A) x) (A*H-H*A) 0 := by
  simpa only [flow_zero,one_mul,mul_one,Matrix.mul_neg,sub_eq_add_neg] using!
    ((flow_diff A).mul_const H).mul (flow_diff (-A))

theorem dexp_ad (H A : Op X) :
    dexp H (A*H-H*A) = A*NormedSpace.exp H-NormedSpace.exp H*A := by
  have h := deriv_exp (deriv_conj A H)
  simp only [flow_zero,one_mul,mul_one,flow_conj] at h
  exact h.unique (deriv_conj A _)

def secant (a b : ℝ) := if a = b then exp a else (exp b-exp a)/(b-a)

@[simp] theorem secant_same (a : ℝ) : secant a a = exp a := ite_eq_left rfl

theorem secant_comm (a b : ℝ) : secant a b = secant b a := by
  by_cases h : a = b
  · rw [h]
  rw [secant,secant,ite_eq_right h,ite_eq_right (Ne.symm h),← neg_sub b a,← neg_sub (exp b) (exp a),
    neg_div_neg_eq]

theorem secant_mul (a b : ℝ) : secant a b * (b-a) = exp b-exp a := by
  by_cases h : a = b
  · simp [h]
  rw [secant,ite_eq_right h,div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]

theorem secant_pos (a b : ℝ) : 0 < secant a b := by
  have h (a b : ℝ) (he : a < b) : 0 < secant a b := by
    rw [secant,ite_eq_right he.ne]
    exact div_pos (sub_pos.mpr (exp_lt_exp.mpr he)) (sub_pos.mpr he)
  rcases lt_trichotomy a b with he|he|he
  · exact h a b he
  · rw [he,secant_same]; exact exp_pos _
  rw [secant_comm]
  exact h _ _ he

end CubicXY.Heat
