module

public import CubicXY.LetterCost

/-! The double commutator of a neutral product, ordered to expose the two outside letters. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {U F C : Op X}

theorem thermal_re_adj (hu : U.IsHermitian) (D : Op X) :
    (U*U*Dᴴ).trace.re = (U*U*D).trace.re := by
  rw [← Complex.conj_re (U*U*D).trace,starRingEnd_apply,← trace_conjTranspose,
    conjTranspose_mul,conjTranspose_mul,hu.eq,trace_mul_comm Dᴴ]

theorem cost2_reduce (hh : H.IsHermitian) (hu : U.IsHermitian)
    (hc : C = adOp H F) :
    cost2 H U (Fᴴ*F) = 2*(U*U*adOp (Fᴴ*C) (Fᴴ*F)).trace.re := by
  have he : adOp H (Fᴴ*F) = Fᴴ*C - (Fᴴ*C)ᴴ := by
    rw [hc,ad_product,conjTranspose_mul,ad_adjoint,hh.eq,conjTranspose_conjTranspose,
      ad_swap Fᴴ H,neg_mul,sub_neg_eq_add,add_comm]
  have hf : adOp (Fᴴ*C)ᴴ (Fᴴ*F) = -(adOp (Fᴴ*C) (Fᴴ*F))ᴴ := by
    simp only [ad_adjoint,conjTranspose_mul,conjTranspose_conjTranspose]
    rw [ad_swap]
  rw [cost2,he,sub_ad,hf,sub_neg_eq_add,mul_add,trace_add,Complex.add_re,
    thermal_re_adj hu,two_mul]

theorem reorder_four (F C : Op X) :
    adOp (Fᴴ*C) (Fᴴ*F) =
      Fᴴ * (adOp C Fᴴ * F) + Fᴴ * (adOp C F * Fᴴ) +
      Fᴴ * (adOp Fᴴ (adOp C F) * 1) + Fᴴ * (adOp Fᴴ F * C) := by
  unfold adOp
  noncomm_ring

theorem thermal_probe (hu : U.IsHermitian) (F J G : Op X) :
    (U*U*(Fᴴ*(J*G))).trace.re = hsPair (F*U) (J*(G*U)) := by
  rw [hsPair,conjTranspose_mul,hu.eq,← mul_assoc J,← mul_assoc (U*Fᴴ),trace_mul_cycle (U*Fᴴ) (J*G) U]
  simp only [mul_assoc]

theorem probe_price (hu : U.IsHermitian) (F G : Op X) {J : Op X} (hj : ‖J‖ ≤ a) :
    |(U*U*(Fᴴ*(J*G))).trace.re| ≤ hsSq (F*U) + a^2 * hsSq (G*U) := by
  rw [thermal_probe hu]
  refine (hs_young _ _).trans (add_le_add le_rfl ((hs_left _ _).trans ?_))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hj _) (hs_nn _)

def fourPrice (r : ℝ) := 2*(4*r^2 + (pairFee r)^2 * (3*r^2) + (tripleFee r)^2)

theorem cost2_point (hh : H.IsHermitian) (hu : U.IsHermitian) (hc : C = adOp H F)
    (h₁ : ‖adOp C Fᴴ‖ ≤ a) (h₂ : ‖adOp C F‖ ≤ a)
    (h₃ : ‖adOp Fᴴ (adOp C F)‖ ≤ b) (h₄ : ‖adOp Fᴴ F‖ ≤ a) :
    |cost2 H U (Fᴴ*F)| ≤ 2*(4*hsSq (F*U) + a^2*(hsSq (F*U)+hsSq (Fᴴ*U)+hsSq (C*U)) +
      b^2*hsSq U) := by
  rw [cost2_reduce hh hu hc,reorder_four,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simp only [mul_add,trace_add,Complex.add_re]
  have h₅ := abs_le.mp (probe_price hu F F h₁)
  have h₆ := abs_le.mp (probe_price hu F Fᴴ h₂)
  have h₇ := abs_le.mp (probe_price hu F 1 h₃)
  have h₈ := abs_le.mp (probe_price hu F C h₄)
  rw [one_mul] at h₇
  rw [abs_le]
  constructor <;> linarith only [h₅.1,h₅.2,h₆.1,h₆.2,h₇.1,h₇.2,h₈.1,h₈.2]

theorem four_price {H U : Op (Site L)} (hh : H.IsHermitian) (hu : U.IsHermitian)
    (hm : hsSq U ≤ 1) {F : Site L → Op (Site L)} {r : ℝ} (hr : 0 ≤ r)
    (hF : Letter r F) (ha : Letter r (fun p => (F p)ᴴ))
    (hC : Letter r (fun p => adOp H (F p))) :
    ∑ p, |cost2 H U ((F p)ᴴ * F p)| ≤ fourPrice r * volume L := by
  have h (p) := cost2_point hh hu (F:=F p) rfl (hC.pair ha p) (hC.pair hF p)
    (ha.triple hC hF p hr) (ha.pair hF p)
  refine (sum_le_sum (s:=univ) (fun p _ => h p)).trans ?_
  simp only [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,
    show (Fintype.card (Site L):ℝ) = volume L from rfl]
  have hl {G : Site L → Op (Site L)} (hg : Letter r G) :
      ∑ p, hsSq (G p * U) ≤ r^2 * volume L := by
    have := volume_pos L
    exact (hg.2 U).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (sq_nonneg _) hm) this.le)
  have hsum := add_le_add (add_le_add (hl hF) (hl ha)) (hl hC)
  have hp := mul_le_mul_of_nonneg_left hsum (sq_nonneg (pairFee r))
  have ht := mul_le_mul_of_nonneg_left hm
    (mul_nonneg (volume_pos L).le (sq_nonneg (tripleFee r)))
  unfold fourPrice
  linarith only [hl hF,hp,ht]

end CubicXY.Heat
