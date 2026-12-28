module

public import CubicXY.RootPlate

/-! Momentum characters and charge-two orthogonality after reflection. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

theorem mirror_bMode (z p : Site L) :
    reverseOp (inversion z) (bMode p) = tone p z • (bMode p)ᴴ := by
  simp only [bMode,transform,reverse_sum,reverse_smul,reverse_ladder,Bool.not_false,
    conjTranspose_sum,conjTranspose_smul,Complex.star_def,ladder_adj,Finset.smul_sum,smul_smul]
  rw [← Equiv.sum_comp (inversion z) (fun x => coeffP p x • ladder (inversion z x) true)]
  refine sum_congr rfl fun x _ => ?_
  rw [mirror_twice,mirror_apply,coeffP_sub,coeffP,coeffP,map_mul,map_inv₀,Complex.conj_ofReal]
  congr 1
  ring

@[simp] theorem evolve_zero (H A : Op X) : evolve H 0 A = A := by simp [evolve,flow_zero]

theorem evolve_stack (H A B : Op X) (s : ℝ) :
    evolve (lift2 H) s (stack A B) = stack (evolve H s A) (evolve H s B) := by
  rw [evolve,stack_flow,stack_flow,stack_mul,stack_mul]
  rfl

theorem reverse_evolve (r : Equiv.Perm X) (h : reverseOp r H = H) (A : Op X) (s : ℝ) :
    reverseOp r (evolve H s A) = evolve H (-s) (reverseOp r A) := by
  rw [evolve,reverse_mul,reverse_mul,reverse_flow _ h,reverse_flow _ h,evolve,neg_neg,mul_assoc]

section
variable {H U : Op (Site L)}

def rising (H U : Op (Site L)) (p : Site L) (s : ℝ) :=
  evolve H s (bMode p)ᴴ * U * evolve H (-s) (bMode p)ᴴ

def reflectedMode (p z : Site L) (Y : Op (Site L)) :=
  tone p z • Y + conj (tone p z) • Yᴴ

theorem mode_wave (hh : H.IsHermitian) (hu : U.IsHermitian) (p z : Site L)
    (hm : reverseOp (inversion z) H = H) (s : ℝ) :
    evolve (lift2 H) s (linkP p) *ᵥ bend (inversion z) U =
      bend (inversion z) (reflectedMode p z (rising H U p s)) := by
  rw [link_decomp,evolve_add,exchangeMode,interlayer_adjoint,interlayer,
    evolve_stack,evolve_stack,Matrix.add_mulVec,bend_action,bend_action,
    reverse_evolve _ hm,reverse_evolve _ hm,reverse_adj,mirror_bMode,
    conjTranspose_smul,Complex.star_def,conjTranspose_conjTranspose,
    evolve_smul,evolve_smul,Matrix.mul_smul,Matrix.mul_smul]
  simp only [reflectedMode,rising,conjTranspose_mul,evolve_adj hh,conjTranspose_conjTranspose,
    hu.eq,neg_neg,bend_add,mul_assoc]

theorem ad_lower (p : Site L) : adOp (numOp _) (bMode p) = -bMode p := by
  simp only [bMode,transform,ad_sum,ad_smul]
  simp only [adOp,comm_num_ladder,
    Bool.false_eq_true,ite_false,neg_smul,one_smul,smul_neg,sum_neg_distrib]

theorem ad_raise (p : Site L) : adOp (numOp _) (bMode p)ᴴ = (bMode p)ᴴ := by
  have he := ad_adjoint (numOp _) (bMode p)
  rw [ad_lower,conjTranspose_neg,(num_herm _).eq,ad_swap] at he
  exact (neg_inj.mp he).symm

theorem rising_charge (h : Commute (numOp _) H) (hu : Commute (numOp _) U)
    (p : Site L) (s : ℝ) :
    adOp (numOp _) (rising H U p s) = rising H U p s + rising H U p s := by
  have hc (s : ℝ) : adOp (numOp _) (flow H s) = 0 :=
    sub_eq_zero.mpr ((h.smul_right s).exp_right.eq)
  have ha (s : ℝ) : adOp (numOp _) (evolve H s (bMode p)ᴴ) = evolve H s (bMode p)ᴴ := by
    rw [evolve,ad_product,ad_product,hc,hc,ad_raise,zero_mul,mul_zero,zero_add,add_zero]
  rw [rising,ad_product,ad_product,ha,ha,show adOp (numOp _) U = 0 from
    sub_eq_zero.mpr hu.eq,mul_zero,add_zero]

end

theorem parallel_trace (ha : adOp (numOp _) A = A+A)
    (hb : adOp (numOp _) B = B+B) : (A*B).trace = 0 := by
  have ht : (adOp (numOp _) (A*B)).trace = 0 := by
    rw [adOp,trace_sub,trace_mul_comm,sub_self]
  rw [ad_product,ha,hb,add_mul,mul_add,trace_add,trace_add] at ht
  linear_combination ht / 4

theorem reflected_product (p r z : Site L) {A B : Op (Site L)}
    (ha : adOp (numOp _) A = A+A) (hb : adOp (numOp _) B = B+B) :
    hsPair (reflectedMode p z A) (reflectedMode r z B) =
      2 * (conj (tone p z) * tone r z * (Aᴴ * B).trace).re := by
  have he : (Aᴴ * Bᴴ).trace = 0 := by
    rw [← conjTranspose_mul,trace_conjTranspose,parallel_trace hb ha,star_zero]
  simp only [hsPair,reflectedMode,conjTranspose_add,conjTranspose_smul,
    conjTranspose_conjTranspose,Complex.star_def,starRingEnd_self_apply,add_mul,mul_add,
    Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul,parallel_trace ha hb,he,
    mul_zero,add_zero,zero_add,hs_adjoint_pair]
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem centre_orthogonal (p r : Site L) {A B : Op (Site L)}
    (ha : adOp (numOp _) A = A+A) (hb : adOp (numOp _) B = B+B) :
    ∑ z, hsPair (reflectedMode p z A) (reflectedMode r z B) =
      if p = r then 2 * volume L * hsPair A B else 0 := by
  simp only [reflected_product p r _ ha hb]
  rw [← Finset.mul_sum,← Complex.re_sum,← Finset.sum_mul,sum_conj_tone,hsPair]
  split <;> simp [mul_assoc]

end CubicXY.Heat
