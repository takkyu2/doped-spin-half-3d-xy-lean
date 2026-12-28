module

public import CubicXY.HotCommutator

/-! Unconditional fourth power and a quadratic tail bound at fixed temperature. -/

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

theorem mode_identity (ht : 0 < t) (hT : 0 < T) (μ : ℝ) (p : Site L) :
    (smallMode t T μ p^2)^2 ≤
      (bandMoment t μ (gibbs t μ T⁻¹ L) (gamma p)+T/t)*smallMode t T μ p*modeCost t T μ p+
        4*(T/t)^2*modeCost t T μ p^2 := by
  rw [← thermal_identity ht hT μ p]
  refine fourth_both (gen_herm _ _ _ _) (gen_comm _ _ _ _) (div_pos hT ht) ?_
  rw [occ_vac,← show occupation t T μ p = strength (gen t T μ L) (bMode p) from rfl,abs_le]
  constructor <;> linarith [grand_rho t T μ L]

theorem mode_fourth (ht : 0 < t) (hT : 0 < T) (μ : ℝ) (p : Site L)
    {C : ℝ} (hc : bandMoment t μ (gibbs t μ T⁻¹ L) (gamma p)+T/t ≤ C) :
    (weightP p*smallMode t T μ p^2)^2 ≤
      C*smallMode t T μ p*weightP p*chargeCost t T μ p+4*(T/t)^2*chargeCost t T μ p^2 := by
  have hi := mode_identity ht hT μ p
  have ha := small_nn t T μ p
  have hb := modeCost_nn ht hT μ p
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ha) hb
  unfold chargeCost
  linear_combination weightP p^2 * hi + weightP p^2 * hh

theorem G_upper {ω : State} (h : ω ∈ bounded) : G ω ≤ 1 :=
  (Complex.re_le_norm _).trans (mem_bounded.mp h _)

theorem z_bound {ω : State} (h : ω ∈ bounded) (hr : 0 ≤ rho ω ∧ rho ω ≤ 1) :
    |longitudinal ω (step 0)| ≤ 9 := by
  have he := (Complex.abs_re_le_norm _).trans (mem_bounded.mp h
    [(0,true),(0,false),(step 0,true),(step 0,false)])
  rw [longitudinal,abs_le]
  constructor <;> linarith [abs_le.mp he]

def ceiling (t T μ : ℝ) := 66 + |μ/t| + T/t

theorem coarse (t T μ : ℝ) (p : Site L) :
    bandMoment t μ (gibbs t μ T⁻¹ L) (gamma p)+T/t ≤ ceiling t T μ := by
  have h := gibbs_bounded t μ T⁻¹ L
  have hr := grand_rho t T μ L
  have hm : |1-2*rho (gibbs t μ T⁻¹ L)| ≤ 1 :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have ha := abs_mul (μ/t) (1-2*rho (gibbs t μ T⁻¹ L))
  have hz := abs_mul (longitudinal (gibbs t μ T⁻¹ L) (step 0)) (gamma p)
  rw [bandMoment,ceiling]
  linarith only [G_upper h,neg_le_abs ((μ/t)*(1-2*rho (gibbs t μ T⁻¹ L))),ha,
    mul_le_of_le_one_right (abs_nonneg (μ/t)) hm,
    neg_le_abs (longitudinal (gibbs t μ T⁻¹ L) (step 0)*gamma p),hz,
    (mul_le_of_le_one_right (abs_nonneg _) (abs_gamma p)).trans (z_bound h hr)]

theorem square_tail {θ : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (he : (a^2)^2 ≤ c*a*b+4*θ^2*b^2) : a^2 ≤ (c+2*θ)*b := by
  rcases le_total (a^2) (2*θ*b) with h|h
  · linarith [mul_nonneg hc hb]
  apply le_of_mul_le_mul_left _ (by nlinarith : 0 < a^2)
  linarith only [he,mul_le_mul_of_nonneg_left (show a ≤ a^2 by nlinarith) (mul_nonneg hc hb),
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*θ*b)]

theorem big_mode (ht : 0 < t) (hT : 0 < T) (μ : ℝ) (p : Site L)
    (ha : 1 ≤ smallMode t T μ p) :
    smallMode t T μ p^2 ≤ (ceiling t T μ+2*(T/t))*modeCost t T μ p := by
  have hb := modeCost_nn ht hT μ p
  refine square_tail ha hb (by unfold ceiling; positivity) (div_pos hT ht).le
    ((mode_identity ht hT μ p).trans (add_le_add_left ?_ _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (coarse t T μ p)
    (small_nn _ _ _ _)) hb

end CubicXY.Heat
