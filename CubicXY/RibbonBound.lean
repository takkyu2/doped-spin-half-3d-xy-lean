module

public import CubicXY.PlateClose

/-! Volume bounds for two ladders with an intervening Hilbert–Schmidt matrix. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {H U W : Op (Site L)} {s : ℝ}

theorem mode_size_sq (p : Site L) : ‖bMode p‖^2 ≤ volume L := by
  have hp := volume_pos L
  have hv := Real.sqrt_pos.mpr hp
  have hh := (packet_mode p).bound (fun _ => zero_le_one)
  rw [show (∑ x : Site L, (1 : Site L → ℝ) x) = volume L by simp [volume],
    inv_mul_eq_div,div_eq_iff hv.ne' |>.mpr
      (show volume L = √(volume L) * √(volume L) by rw [← pow_two,Real.sq_sqrt hp.le])] at hh
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (Real.sq_sqrt hp.le)

theorem matter_upper (U : Op (Site L)) (p : Site L) : matter U p ≤ volume L * hsSq U :=
  (hs_left _ _).trans (mul_le_mul_of_nonneg_right (mode_size_sq p) (hs_nn _))

theorem matter_sum (U : Op (Site L)) : ∑ p, matter U p ≤ volume L * hsSq U := by
  simp only [matter,bMode,hs_transform]
  calc
    _ ≤ ∑ _ : Site L, hsSq U := by
      refine sum_le_sum fun x _ => (hs_left _ _).trans ?_
      have h : ‖ladder x false‖ ≤ 1 := by
        simpa [deltaSite] using (packet_site x false).bound
          (by intro i; simp [deltaSite]; split <;> norm_num)
      exact mul_le_of_le_one_left (hs_nn U) (by
        simpa using pow_le_pow_left₀ (norm_nonneg _) h 2)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; rfl

theorem ribbon_upper (hu : U.IsHermitian) (p : Site L) :
    hsSq (ribbon U p) ≤ volume L * matter U p := by
  rw [ribbon,mul_assoc]
  refine (hs_left _ _).trans ?_
  rw [show ‖(bMode p)ᴴ‖ = ‖bMode p‖ from norm_star _,← hsSq_adj (U * _),
    conjTranspose_mul,hu.eq,conjTranspose_conjTranspose]
  exact mul_le_mul_of_nonneg_right (mode_size_sq p) (hs_nn _)

theorem ribbon_sum (hu : U.IsHermitian) : ∑ p, hsSq (ribbon U p) ≤ volume L^2 * hsSq U := by
  refine (sum_le_sum fun p _ => ribbon_upper hu p).trans ?_
  rw [← Finset.mul_sum,pow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left (matter_sum U) (volume_pos L).le

def tailSq (U : Op (Site L)) := ∑ p ∈ univ.erase 0, hsSq (ribbon U p)

theorem tail_move (hu : U.IsHermitian) (hw : W.IsHermitian) :
    tailSq U ≤ 2 * (tailSq W + volume L^2 * hsSq (U-W)) := by
  have hb : tailSq (U-W) ≤ volume L^2 * hsSq (U-W) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hs_nn _)).trans
      (ribbon_sum (hu.sub hw))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (by norm_num))
  rw [tailSq,tailSq,tailSq,← sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun p _ => ?_
  have he : ribbon W p + ribbon (U-W) p = ribbon U p := by
    rw [ribbon,ribbon,ribbon,Matrix.mul_sub,Matrix.sub_mul,add_sub_cancel]
  exact he ▸ hs_double (ribbon W p) (ribbon (U-W) p)

theorem peak_move (U W : Op (Site L)) :
    peak W ≤ 2 * (peak U + hsSq (W-U)) := by
  have hh := hs_double (bMode 0 * U) (bMode 0 * (W-U))
  rw [← Matrix.mul_add,add_sub_cancel] at hh
  rw [peak,peak,div_le_iff₀ (volume_pos L),mul_assoc,add_mul,
    div_mul_cancel₀ _ (volume_pos L).ne',mul_comm (hsSq (W-U))]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (matter_upper (W-U) 0)) (by norm_num))

theorem rising_sum (h : 0 ≤ t/T) (μ : ℝ) (hq : admissible (Site L) q)
    (k : Axis) (a : ℝ) (hs : |s| ≤ spanTime (sizeRate t T μ)) :
    let H := twisted t T μ L k a
    let U := plate t T μ L q k a
    ∑ p, hsSq (rising H U p s) ≤ chargeScale (sizeRate t T μ)^4 * volume L^2 := by
  intro H U
  let r := chargeScale (sizeRate t T μ)
  have hp := volume_pos L
  obtain ⟨S⟩ := levels_twisted t T μ L k a
  have hu : U.IsHermitian := S.half_herm _ _
  have hh : H.IsHermitian := S.selfadjoint
  have h₁ := letter_upper (twist_packet t T μ L k a) (size_min _ _ _) hs
  have h₂ := letter_lower (twist_packet t T μ L k a) (size_min _ _ _) hs
  calc
    _ ≤ ∑ p, (r*√(volume L))^2 * hsSq (evolve H s (bMode p) * U) := by
      refine sum_le_sum fun p _ => ?_
      rw [rising,mul_assoc]
      refine (hs_left _ _).trans ?_
      rw [← hsSq_adj (U * _),conjTranspose_mul,evolve_adj hh,neg_neg,
        conjTranspose_conjTranspose,hu.eq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h₁.size p) 2) (hs_nn _)
    _ ≤ (r*√(volume L))^2 * (r^2 * hsSq U * volume L) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h₂.2 U) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_pow,Real.sq_sqrt hp.le]
      have he : hsSq U ≤ 1 := plate_bound h μ hq k a
      change _ ≤ r^4 * volume L^2
      linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ r^4*volume L^2 by positivity)]

end CubicXY.Heat
