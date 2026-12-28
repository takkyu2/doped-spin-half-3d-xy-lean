module

public import CubicXY.GrandBEC

/-! An explicit low-temperature width for every unsaturated field. -/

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

theorem xi_mem (ht : 0 < t) (hμ : μ ∈ band t) :
    1-|μ|/(6*t) ∈ Set.Ioc (0:ℝ) 1 := by
  have he : |μ| < 6*t := abs_lt.mpr ⟨by linarith [hμ.1],hμ.2⟩
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr he),
    sub_le_self _ (by positivity)⟩

theorem field_trial (h : Equilibrium t T μ ω) (hT : 0 < T) (ht : T ≤ t)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    6*t*x*(1-x)-|μ| * x ≤ (6*t-|μ|)*minority ω + T := by
  have hu := h.upper hT ht
  have he := mul_le_mul_of_nonneg_left (G_le_minority h.1) (hT.le.trans ht)
  rcases le_total μ 0 with hμ|hμ
  · rw [abs_of_nonpos hμ]
    have h₁ := mul_le_mul_of_nonpos_left (show minority ω ≤ rho ω from min_le_left _ _) hμ
    linarith only [hu,he,h₁,pressure_product hT t μ hx]
  rw [abs_of_nonneg hμ]
  have h₁ := mul_le_mul_of_nonneg_left (show minority ω ≤ 1-rho ω from min_le_right _ _) hμ
  have hx' : 1-x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  linarith only [hu,he,h₁,pressure_product hT t μ hx']

theorem width (hT : 0 < T) (ht : 0 < t) (hμ : μ ∈ band t)
    (hw : T/t ≤ (1-|μ|/(6*t))^2/25000) :
    T ≤ t ∧ (1-|μ|/(6*t))/5 ≤ minority (hotState t T μ) ∧
    T/t ≤ minority (hotState t T μ)^2/1000 := by
  let ξ := 1-|μ|/(6*t)
  obtain ⟨hp,hq⟩ : 0 < ξ ∧ ξ ≤ 1 := xi_mem ht hμ
  change T/t ≤ ξ^2/25000 at hw
  have ht' : T ≤ t := (div_le_one ht).mp (by nlinarith)
  have hv := field_trial (hot_eqm hT ht' μ) hT ht'
    (show ξ/2 ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
  have he : |μ| = 6*t*(1-ξ) := by unfold ξ; field_simp; ring
  rw [he] at hv
  have hb : ξ/5 ≤ minority (hotState t T μ) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 6*t*ξ)
    linarith only [hv,(div_le_iff₀ ht).mp hw,
      mul_pos ht (sq_pos_of_pos hp)]
  exact ⟨ht',hb,by linarith only [hw,pow_le_pow_left₀ (by positivity) hb 2]⟩

theorem temperature_le (ht : 0 < t) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0:ℝ) 1)
    (hw : T/t ≤ (min ρ (1-ρ))^2/1000) : T ≤ t := by
  have ha : 0 < min ρ (1-ρ) := lt_min hρ.1 (sub_pos.mpr hρ.2)
  have hb := (min_le_left ρ (1-ρ)).trans hρ.2.le
  apply (div_le_one ht).mp
  nlinarith

end CubicXY.Heat
