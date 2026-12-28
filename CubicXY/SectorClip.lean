module

public import CubicXY.SectorPeak

/-! Uniform truncation of all positive-weight modes in an arbitrary number projection. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

open Grid

variable {s R : ℝ}

def smoothPart (U : Op (Site L)) (p : Site L) :=
  if weightP p = 0 then 0 else matter U p

def pointPart (U : Op (Site L)) (p : Site L) :=
  if weightP p = 0 then matter U p else 0

theorem smooth_nn (U : Op (Site L)) (p : Site L) : 0 ≤ smoothPart U p := by
  unfold smoothPart; split
  · exact le_rfl
  exact hs_nn _

theorem point_nn (U : Op (Site L)) (p : Site L) : 0 ≤ pointPart U p := by
  unfold pointPart; split
  · exact hs_nn _
  exact le_rfl

theorem smooth_tail (U : Op (Site L)) (hs : 0 < s) (hR : 0 < R) (p : Site L) :
    smoothPart U p - min (R/s^2) (smoothPart U p) ≤
      R * singularPart s p + R⁻¹*(weightP p * matter U p ^ 2) := by
  have hn : 0 ≤ weightP p * matter U p ^ 2 := mul_nonneg (weightP_nonneg p) (sq_nonneg _)
  have hx := mul_nonneg (inv_pos.mpr hR).le hn
  have hy := mul_nonneg hR.le (singularPart_nonneg s p)
  rcases le_total (smoothPart U p) (R/s^2) with ha|ha
  · rw [min_eq_right ha,sub_self]; exact add_nonneg hy hx
  rw [min_eq_left ha]
  have hp : weightP p ≠ 0 := by
    intro hh
    rw [smoothPart,ite_eq_left hh] at ha
    exact ha.not_gt (by positivity)
  have hw : 0 < weightP p := lt_of_le_of_ne (weightP_nonneg p) hp.symm
  rw [smoothPart,ite_eq_right hp] at ha ⊢
  have hb : 0 ≤ matter U p := hs_nn _
  refine (sub_le_self _ (by positivity : 0 ≤ R/s^2)).trans ?_
  rcases le_or_gt R (weightP p * matter U p) with h|h
  · apply le_add_of_nonneg_of_le hy
    rw [inv_mul_eq_div,le_div_iff₀ hR]
    linarith only [mul_le_mul_of_nonneg_right h hb]
  have he : √(weightP p) ≤ s := by
    rw [Real.sqrt_le_iff]
    refine ⟨hs.le,?_⟩
    by_contra! he
    linarith only [(div_le_iff₀ (sq_pos_of_pos hs)).mp ha,h,
      mul_le_mul_of_nonneg_right he.le hb]
  apply le_add_of_le_of_nonneg _ hx
  rw [singularPart,ite_eq_left he,← div_eq_mul_inv,le_div_iff₀ hw,mul_comm]
  exact h.le

theorem sector_clip (ht : 0 < t) (hT : 0 < T) (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (q : Option ℕ), admissible (Site L) q →
      let U := anchor t T μ L q
      ∑ p, (smoothPart U p - min C (smoothPart U p)) ≤ ε * volume L := by
  let M := 3 * infraredPrice t T μ
  have hp := infrared_price_nn t T μ
  have hm : 0 ≤ M := by unfold M; positivity
  let R := 2*(M+1)/ε
  let s := ε/(3072*R)
  have hR : 0 < R := by unfold R; positivity
  have hs : 0 < s := by unfold s; positivity
  have ha : R*1536*s = ε/2 := by unfold s; field_simp; ring
  have hb : R⁻¹*M ≤ ε/2 := by rw [inv_mul_le_iff₀ hR]; unfold R; field_simp; linarith
  refine ⟨R/s^2,by positivity,fun L q hq => ?_⟩
  intro U
  refine (sum_le_sum fun p _ => smooth_tail U hs hR p).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hg : ∑ p, weightP p * matter U p ^ 2 ≤ M*volume L := matter_budget ht hT μ hq
  linarith only [mul_le_mul_of_nonneg_left (singularPart_sum hs.le L) hR.le,
    mul_le_mul_of_nonneg_left hg (inv_pos.mpr hR).le,congrArg (· * volume L) ha,
    mul_le_mul_of_nonneg_right hb (volume_pos L).le]

theorem sector_approx (ht : 0 < t) (hT : 0 < T) (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (q : Option ℕ), admissible (Site L) q →
      ∃ f : Site L → ℂ, (∑ x, ‖f x‖^2 ≤ C^2) ∧
        ∀ x, ‖seriesBox (smoothPart (anchor t T μ L q)) x - f x‖ ≤ ε := by
  obtain ⟨C,hc,hh⟩ := sector_clip ht hT μ hε
  refine ⟨C,hc,fun L q hq => ?_⟩
  let U := anchor t T μ L q
  let g p := min C (smoothPart U p)
  refine ⟨seriesBox g,?_,fun x => ?_⟩
  · rw [seriesBox_sum]
    have he (p : Site L) : g p ^ 2 ≤ C^2 :=
      pow_le_pow_left₀ (le_min hc.le (smooth_nn U p)) (min_le_left _ _) _
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => he p)
      (inv_nonneg.mpr (volume_pos L).le)).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (volume_pos _).ne' _
  refine (seriesBox_error _ _ (fun p => min_le_right C (smoothPart U p)) _).trans ?_
  have hv := volume_pos L
  exact (mul_le_mul_of_nonneg_left (hh L q hq) (inv_nonneg.mpr hv.le)).trans_eq
    (by rw [mul_comm ε,inv_mul_cancel_left₀ hv.ne'])

end CubicXY.Heat
