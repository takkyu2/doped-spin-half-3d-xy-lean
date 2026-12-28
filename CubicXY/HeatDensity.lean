module

public import CubicXY.HotSymmetry

/-! The positive-temperature equation of state and sign of longitudinal magnetization. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {t T μ : ℝ} {L k : ℕ} {ω η : State} {m : Table (Site L)}

theorem density_cont (hT : 0 < T) (ht : T ≤ t) :
    Continuous (fun μ => rho (hotState t T μ)) :=
  continuous_rho.comp (state_cont hT ht)

theorem density_deriv (hT : 0 < T) (ht : T ≤ t) (μ : ℝ) :
    HasDerivAt (hotPressure t T) (rho (hotState t T μ)) μ := by
  let r := rho (hotState t T μ)
  rw [hasDerivAt_iff_tendsto_slope]
  have hv := (density_cont hT ht).continuousAt (x := μ).mono_left (nhdsWithin_le_nhds (s := {μ}ᶜ))
  have hm : Tendsto (fun ν => min r (rho (hotState t T ν))) (𝓝[≠] μ) (𝓝 r) := by
    simpa only [r,min_self] using (tendsto_const_nhds (x := r)).min hv
  have hM : Tendsto (fun ν => max r (rho (hotState t T ν))) (𝓝[≠] μ) (𝓝 r) := by
    simpa only [r,max_self] using (tendsto_const_nhds (x := r)).max hv
  have hsl : ∀ᶠ ν in 𝓝[≠] μ, slope (hotPressure t T) μ ν ∈ Set.Icc (min r (rho (hotState t T ν)))
      (max r (rho (hotState t T ν))) := by
    filter_upwards [self_mem_nhdsWithin] with ν hν
    have hne : ν ≠ μ := hν
    have hp := (hot_eqm hT ht μ).support hT ν
    have hq := (hot_eqm hT ht ν).support hT μ
    change hotPressure t T ν + (μ-ν)*rho (hotState t T ν) ≤ _ at hq
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hb := sub_neg.mpr hlt
      exact ⟨(min_le_right _ _).trans ((le_div_iff_of_neg hb).mpr (by linarith)),
        ((div_le_iff_of_neg hb).mpr (by linarith)).trans (le_max_left _ _)⟩
    · have hb := sub_pos.mpr hgt
      exact ⟨(min_le_left _ _).trans ((le_div_iff₀ hb).mpr (by linarith)),
        ((div_le_iff₀ hb).mpr (by linarith)).trans (le_max_right _ _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hM
    (hsl.mono fun _ h => h.1) (hsl.mono fun _ h => h.2)

theorem filling_eq (hT : 0 < T) (ht : T ≤ t) (μ : ℝ) :
    hotFilling t T μ = rho (hotState t T μ) := (density_deriv hT ht μ).deriv

theorem filling_cont (hT : 0 < T) (ht : T ≤ t) : Continuous (hotFilling t T) := by
  rw [show hotFilling t T = fun μ => rho (hotState t T μ) from funext (filling_eq hT ht)]
  exact density_cont hT ht

theorem smooth_pressure (hT : 0 < T) (ht : T ≤ t) : ContDiff ℝ 1 (hotPressure t T) :=
  contDiff_one_iff_deriv.mpr ⟨fun μ => (density_deriv hT ht μ).differentiableAt,filling_cont hT ht⟩

theorem increasing (hT : 0 < T) (ht : T ≤ t) : StrictMono (hotFilling t T) := by
  intro u v huv
  rw [filling_eq hT ht,filling_eq hT ht]
  exact strict_density (hT.le.trans ht) hT (hot_eqm hT ht u) (hot_eqm hT ht v) huv

theorem interior (hT : 0 < T) (ht : T ≤ t) (μ : ℝ) :
    hotFilling t T μ ∈ Set.Ioo (0:ℝ) 1 := by
  have lo := (rho_range (hot_eqm hT ht (μ-1)).1.1).1
  have hi := (rho_range (hot_eqm hT ht (μ+1)).1.1).2
  rw [← filling_eq hT ht] at lo hi
  exact ⟨lo.trans_lt (increasing hT ht (by linarith : μ-1 < μ)),
    (increasing hT ht (by linarith : μ < μ+1)).trans_le hi⟩

theorem filling_onto (hT : 0 < T) (ht : T ≤ t) :
    Set.SurjOn (hotFilling t T) Set.univ (Set.Ioo (0:ℝ) 1) := by
  intro q hq
  let C := hotPressure t T 0 + 1
  have hp (u) : 0 ≤ hotPressure t T u := by
    simpa using pressure_product hT t u (u := 0) (by simp)
  have hf (u) : u ≤ hotPressure t T u := by
    simpa using pressure_product hT t u (u := 1) (by simp)
  have hc : 0 < C := by unfold C; linarith [hp 0]
  have hq' := sub_pos.mpr hq.2
  have hq₀ := hq.1
  let u := C/q
  let v := C/(1-q)
  have hu : 0 < u := div_pos hc hq₀
  have hv : 0 < v := div_pos hc hq'
  have hl : hotFilling t T (-u) ≤ q := by
    rw [filling_eq hT ht]
    apply le_of_mul_le_mul_left _ hu
    have he : u*q = hotPressure t T 0 + 1 := div_mul_cancel₀ _ hq₀.ne'
    linarith [(hot_eqm hT ht (-u)).support hT 0,hp (-u)]
  have hh : q ≤ hotFilling t T v := by
    rw [filling_eq hT ht]
    apply le_of_mul_le_mul_left _ hv
    have he : v*(1-q) = hotPressure t T 0 + 1 := div_mul_cancel₀ _ hq'.ne'
    linarith [(hot_eqm hT ht v).support hT 0,hf v]
  obtain ⟨μ,_,hμ⟩ := intermediate_value_Icc (by linarith : -u ≤ v)
    (filling_cont hT ht).continuousOn (show q ∈ Set.Icc _ _ from ⟨hl,hh⟩)
  exact ⟨μ,Set.mem_univ _,hμ⟩

theorem filling_bij (hT : 0 < T) (ht : T ≤ t) :
    Set.BijOn (hotFilling t T) Set.univ (Set.Ioo (0:ℝ) 1) :=
  ⟨fun μ _ => interior hT ht μ,(increasing hT ht).injective.injOn,filling_onto hT ht⟩

theorem filling_zero (hT : 0 < T) (ht : T ≤ t) : hotFilling t T 0 = 1/2 := by
  have h := hot_eqm hT ht 0
  have k := h.holes
  rw [neg_zero] at k
  have he := same_density hT ht h k
  rw [rho_holes h.1.1] at he
  rw [filling_eq hT ht]
  linarith

theorem sign (hT : 0 < T) (ht : T ≤ t) (μ : ℝ) :
    (μ < 0 → rho (hotState t T μ) < 1/2) ∧ (μ = 0 → rho (hotState t T μ) = 1/2) ∧
    (0 < μ → 1/2 < rho (hotState t T μ)) := by
  rw [← filling_eq hT ht,← filling_zero hT ht]
  exact ⟨fun h => increasing hT ht h,fun h => congrArg _ h,fun h => increasing hT ht h⟩

end CubicXY.Heat
