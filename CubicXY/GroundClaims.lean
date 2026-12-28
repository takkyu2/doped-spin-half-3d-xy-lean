module

public import CubicXY.Crossings

/-! Grand-canonical ground-state consequences, including arbitrary ground vectors. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

variable {t μ : ℝ} {ω : State}

theorem Minimizes.order_along {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 μ)) (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ ψ, Ground t (u L) L ψ → |finiteOrder L ψ - condensate ω| < ε := by
  have he : ∀ᶠ L : ℕ in atTop, (volume L)⁻¹ < ε/4 :=
    volume_atTop.inv_tendsto_atTop.eventually (gt_mem_nhds (by positivity))
  filter_upwards [Grid.low_atom_limit ht hμ h hu (by positivity : 0 < ε/4),
    Grid.low_atom_limit ht (neg_mem_band hμ) h.holes hu.neg (by positivity : 0 < ε/4),he]
    with L hl hu hv ψ hg
  apply lt_of_le_of_lt _ (half_lt_self hε)
  refine hg.order_convex ?_
  rintro v k ⟨m,hn⟩
  rcases le_total (rho (inBox L v)) (1/2) with hr|hr
  · rw [UniformWave.order_eq (k.invariant ht)]
    linarith [hl v k ⟨m,hn⟩ hr]
  have hh : rho (inBox L (holeWave v)) ≤ 1/2 := by rw [hole_density k.1]; linarith
  have hh' := hu (holeWave v) k.hole ⟨_,hn.hole⟩ hh
  rw [← UniformWave.order_eq (k.hole.invariant ht),h.hole_condensate ht hμ] at hh'
  have hd := abs_le.mp (hole_diff k ht)
  rw [abs_lt] at hh' ⊢
  constructor <;> linarith

theorem Minimizes.order_uniform (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ ψ, Ground t μ L ψ → |finiteOrder L ψ - condensate ω| < ε := by
  exact h.order_along (u := fun _ => μ) tendsto_const_nhds ht hμ ε hε

theorem separate_band (ht : 0 < t) : Separate t :=
  separate_order (fun _ hμ => neutral_agreement ht hμ) (fun _ hμ _ h => h.ordered ht hμ)

theorem Minimizes.filling_eq (h : Minimizes t μ ω) (ht : 0 < t) :
    filling t μ = rho ω := ((unique_density ht).deriv_at h).deriv

theorem filling_zero (ht : 0 < t) : filling t 0 = 1/2 := by
  obtain ⟨ω,h⟩ := ti_exists t 0
  have h' := h.holes
  rw [neg_zero] at h'
  have he := h'.filling_eq ht
  rw [rho_holes h.1.1] at he
  linarith [h.filling_eq ht]

theorem Minimizes.sign (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) :
    (μ < 0 → rho ω < 1/2) ∧ (μ = 0 → rho ω = 1/2) ∧ (0 < μ → 1/2 < rho ω) := by
  have hm : (0:ℝ) ∈ band t := ⟨by linarith,by linarith⟩
  have hs := (unique_density ht).strict (separate_band ht)
  rw [← h.filling_eq ht,← filling_zero ht]
  exact ⟨hs hμ hm,fun he => congrArg _ he,hs hm hμ⟩

theorem Minimizes.low_density_bound (h : Minimizes t μ ω) (ht : 0 < t)
    (hμ : μ ∈ band t) :
    (1+μ/(6*t))/4 ≤ rho ω := by
  let p := (6*t+μ)/(12*t)
  have hp : 0 < p := div_pos (by linarith [hμ.1]) (by positivity)
  have hq : p < 1 := (div_lt_one (by positivity : 0 < 12*t)).mpr (by linarith [hμ.2])
  have hv := pressure_trial t μ (show p ∈ Set.Icc (0:ℝ) 1 from ⟨hp.le,hq.le⟩)
  rw [h.energy_eq ht hμ] at hv
  have hb : G ω ≤ rho ω := (G_le_minority h.1).trans (min_le_left _ _)
  have he : 6*t+μ = p*(12*t) := (div_mul_cancel₀ _ (by positivity : 12*t ≠ 0)).symm
  rw [show (1+μ/(6*t))/4 = p/2 by unfold p; field_simp; ring]
  apply le_of_mul_le_mul_left _ (by linarith [hμ.1] : 0 < 6*t+μ)
  linarith only [hv,mul_le_mul_of_nonneg_left hb ht.le,congrArg (p * ·) he]

theorem Minimizes.xi_bound (h : Minimizes t μ ω) (ht : 0 < t)
    (hμ : μ ∈ band t) : (1-|μ|/(6*t))/4 ≤ minority ω := by
  apply le_min
  · have ht' := div_le_div_of_nonneg_right (neg_le_abs μ) (by positivity : 0 ≤ 6*t)
    rw [neg_div] at ht'
    linarith [h.low_density_bound ht hμ]
  have hh := h.holes.low_density_bound ht (neg_mem_band hμ)
  rw [rho_holes h.1.1,neg_div] at hh
  linarith [div_le_div_of_nonneg_right (le_abs_self μ) (by positivity : 0 ≤ 6*t)]

theorem Minimizes.strict_D (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) :
    0 < 2*t*minority ω/300^2 ∧
    2*t*minority ω/300^2 < 2*t*condensate ω^2/G ω := by
  have hr := (interior_density ht hμ h).2.2
  have hg := h.G_pos ht hμ
  have hc := pow_lt_pow_left₀ (h.bec ht hμ) (by positivity) (by decide : 2 ≠ (0:ℕ))
  refine ⟨by positivity,?_⟩
  have he := mul_le_mul_of_nonneg_left (G_le_minority h.1) hr.le
  field_simp
  linarith

end CubicXY
