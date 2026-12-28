module

public import CubicXY.Strike

/-! Sum rule for the transverse interlayer thermal response. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

theorem aux_odd (t T : ℝ) (L : ℕ) (k : Axis) :
    oddPart (rake (t/T) (fun x : Site L => crossover x (x+project L (step k)))) =
      T⁻¹ • auxiliary t L k := by
  rw [odd_rake,auxiliary,← Complex.coe_smul T⁻¹]
  simp only [rake,oddPart,Finset.smul_sum,smul_smul]
  rw [show ((T⁻¹:ℝ):ℂ) * (Complex.I * t) = ((t/T:ℝ):ℂ)*Complex.I by
    rw [div_eq_mul_inv,Complex.ofReal_mul]; ring]

theorem aux_response (hT : 0 < T) (ht : 0 ≤ t) (μ : ℝ) (L : ℕ) (k : Axis) :
    action (pairedGen t T μ L) none (auxiliary t L k) (auxiliary t L k) ≤
      4*t*T*volume L*G (gibbs t μ T⁻¹ L) := by
  have h := strike (div_nonneg ht hT.le) μ (cross_compatible L k) 0 1
  dsimp only at h
  simp only [zero_pow (by decide : 2 ≠ 0),one_pow,zero_add,zero_smul,one_smul,mul_zero,
    zero_mul,add_zero,aux_odd,pairedGen] at h
  rw [action_scale,← Complex.coe_smul T⁻¹ (lift2 _),moment_smul,lift_law (gen_herm _ _ _ _),
    real_mul_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero] at h
  have hq : admissible (Site L) none := by simp [admissible]
  have he := contact_eq hq t T μ k
  rw [transfer_signal hq,torus_full,contact,torusState,state_all,
    div_eq_iff (volume_pos L).ne'] at he
  rw [he] at h
  unfold pairedGen
  apply le_of_mul_le_mul_left _ (show 0 < T⁻¹ * T⁻¹ by positivity)
  exact h.trans_eq (by field_simp; ring)

theorem action_sum {ι : Type} [Fintype ι] (H : Op X) (A B : ι → Op X) :
    action H none (∑ i, A i) (∑ i, B i) =
      ∑ i, ∑ j, action H none (A i) (B j) := by
  simp only [action,map_sum,Matrix.mul_sum,Matrix.sum_mul,trace_sum,Complex.re_sum,
    Finset.sum_div]
  exact Finset.sum_comm

def modeCost (t T μ : ℝ) (p : Site L) := interCost (T/t) (gen t T μ L) (bMode p)

theorem sine_bound (hT : 0 < T) (ht : 0 < t) (μ : ℝ) (L : ℕ) (k : Axis) :
    ∑ p : Site L, sinP p k ^ 2 * modeCost t T μ p ≤ 1/4*volume L*G (gibbs t μ T⁻¹ L) := by
  have h := aux_response hT ht.le μ L k
  rw [auxiliary_eq,action_sum] at h
  simp only [Complex.coe_smul,action_scale,link_cross,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true] at h
  apply le_of_mul_le_mul_left _ (show 0 < 16*t*T by positivity)
  rw [Finset.mul_sum]
  convert h using 1
  · refine sum_congr rfl fun p _ => ?_
    unfold modeCost interCost pairedGen exchangeMode
    field_simp
    ring
  ring

theorem auxiliary_budget (hT : 0 < T) (ht : 0 < t) (μ : ℝ) (L : ℕ) :
    ∑ p : Site L, weightP p * modeCost t T μ p ≤ 3/4*volume L*G (gibbs t μ T⁻¹ L) := by
  simp only [weightP,add_mul,Finset.sum_add_distrib]
  linarith only [sine_bound hT ht μ L 0,sine_bound hT ht μ L 1,sine_bound hT ht μ L 2]

end CubicXY.Heat
