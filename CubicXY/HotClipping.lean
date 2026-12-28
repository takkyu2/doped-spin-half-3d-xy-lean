module

public import CubicXY.HotFourth

/-! Uniform clipping of every nonsingular mode. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {m : Table (Site L)} {ω : State}

def regular (t T μ : ℝ) (p : Site L) := if weightP p = 0 then 0 else occupation t T μ p
def truncation (t T μ C : ℝ) (p : Site L) := min C (regular t T μ p)

theorem regular_nn (t T μ : ℝ) (p : Site L) : 0 ≤ regular t T μ p := by
  unfold regular
  split
  · exact le_rfl
  exact occ_nn _ _ _ _

theorem regular_shift (t T μ : ℝ) (p : Site L) :
    occupation t T μ p ≤ smallMode t T μ p + 1 := by
  rw [small_shift,add_assoc]
  apply le_add_of_nonneg_right
  rw [← neg_le_iff_add_nonneg]
  apply le_min <;> linarith [grand_rho t T μ L]

def tailConstant (t T μ : ℝ) := ceiling t T μ + 2*(T/t)

theorem tailConstant_pos (ht : 0 < t) (hT : 0 < T) (μ : ℝ) : 0 < tailConstant t T μ := by
  unfold tailConstant ceiling
  positivity

theorem tail_point (ht : 0 < t) (hT : 0 < T) (μ : ℝ) {s R : ℝ} (hs : 0 < s)
    (hR : 0 < R) (p : Site L) :
    regular t T μ p - truncation t T μ (2+R/s^2) p ≤
      R * singularPart s p + tailConstant t T μ / R * chargeCost t T μ p := by
  have hk := tailConstant_pos ht hT μ
  have h₁ := mul_nonneg hR.le (singularPart_nonneg s p)
  have h₂ := mul_nonneg (div_nonneg hk.le hR.le) (chargeCost_nn ht hT μ p)
  rw [truncation]
  by_cases h : regular t T μ p ≤ 2+R/s^2
  · rw [min_eq_right h,sub_self]; exact add_nonneg h₁ h₂
  rw [min_eq_left (le_of_not_ge h)]
  have hp : weightP p ≠ 0 := by
    intro he
    exact h (by rw [regular,ite_eq_left he]; positivity)
  rw [regular,ite_eq_right hp] at h ⊢
  have hy := regular_shift t T μ p
  have ha := div_pos hR (sq_pos_of_pos hs)
  have hb : 1 ≤ smallMode t T μ p := by linarith
  apply le_trans (show occupation t T μ p - (2+R/s^2) ≤ smallMode t T μ p by linarith)
  rcases le_total R (weightP p * smallMode t T μ p) with hl | hl
  · apply le_add_of_nonneg_of_le h₁
    rw [div_mul_eq_mul_div,le_div_iff₀ hR,chargeCost]
    have hz : smallMode t T μ p ^ 2 ≤ tailConstant t T μ * modeCost t T μ p :=
      big_mode ht hT μ p hb
    linarith only [mul_le_mul_of_nonneg_left hl (small_nn t T μ p),
      mul_le_mul_of_nonneg_left hz (weightP_nonneg p)]
  apply le_add_of_le_of_nonneg _ h₂
  have hw : Real.sqrt (weightP p) ≤ s := by
    rw [Real.sqrt_le_iff]
    refine ⟨hs.le,?_⟩
    by_contra! he
    have hm := mul_le_mul_of_nonneg_right he.le (small_nn t T μ p)
    have hg := (div_lt_iff₀ (sq_pos_of_pos hs)).mp
      (show R/s^2 < smallMode t T μ p by linarith)
    linarith
  have hu : 0 < weightP p := lt_of_le_of_ne (weightP_nonneg p) hp.symm
  rw [singularPart,ite_eq_left hw,← div_eq_mul_inv,le_div_iff₀ hu,mul_comm]
  exact hl

theorem grand_clip (ht : 0 < t) (hT : 0 < T) (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ,
      ∑ p : Site L, (regular t T μ p - truncation t T μ C p) ≤ ε * volume L := by
  let R := 2*tailConstant t T μ / ε
  let s := ε/(3072*R)
  have hk := tailConstant_pos ht hT μ
  have hR : 0 < R := by unfold R; positivity
  have hs : 0 < s := by unfold s; positivity
  have ha : R*1536*s = ε/2 := by unfold s; field_simp; ring
  have hb : tailConstant t T μ/R = ε/2 := by unfold R; field_simp
  refine ⟨2+R/s^2,by positivity,fun L => ?_⟩
  refine (Finset.sum_le_sum fun p _ => tail_point ht hT μ hs hR p).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hb]
  have he := mul_le_mul_of_nonneg_left (singularPart_sum hs.le L) hR.le
  have hv := volume_pos L
  have hg := mul_le_mul_of_nonneg_left (G_upper (gibbs_bounded t μ T⁻¹ L)) hv.le
  have hf : ∑ p : Site L, chargeCost t T μ p ≤ volume L :=
    (auxiliary_budget hT ht μ L).trans (by linarith)
  linarith only [he,congrArg (· * volume L) ha,mul_le_mul_of_nonneg_left hf hε.le]

end CubicXY.Heat
