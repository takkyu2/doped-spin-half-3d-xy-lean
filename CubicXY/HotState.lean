module

public import CubicXY.ThermalState
public import CubicXY.StrictHeat

/-! Uniqueness of the symmetric thermal state and its continuity with the field. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {t T μ : ℝ} {L k : ℕ} {ω η : State} {m : Table (Site L)}

theorem symmetric_limit {u : ℕ → State} (hu : Tendsto u atTop (𝓝 ω))
    (hs : ∀ i, Symmetric (u i)) : Symmetric ω := by
  intro w hw
  have h := tendsto_pi_nhds.mp hu w
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr (fun i => (hs i w hw).symm))

theorem equal_symmetric (hT : 0 < T) (ht : T ≤ t) (h : Equilibrium t T μ ω)
    (k : Equilibrium t T μ η) (hs : Symmetric ω) (hs' : Symmetric η) : ω = η := by
  funext w
  by_cases hw : charge w = 0
  · exact agree hT ht h k w hw
  · rw [hs w hw,hs' w hw]

theorem periodic_limit (hT : 0 < T) (ht : T ≤ t) (μ : ℝ) :
    Tendsto (gibbs t μ T⁻¹) atTop (𝓝 (hotState t T μ)) := by
  obtain ⟨ω,u,hu,hw⟩ := grand_subseq t T μ id
  have h := (grand_limit hT hu.tendsto_atTop hw).2
  have hs := symmetric_limit hw (fun i => gibbs_symmetric _ _ _ _)
  have hh : Tendsto (gibbs t μ T⁻¹) atTop (𝓝 ω) := by
    apply tendsto_of_subseq_tendsto
    intro v hv
    obtain ⟨η,w,hw',he⟩ := grand_subseq t T μ v
    have k := (grand_limit hT (hv.comp hw'.tendsto_atTop) he).2
    rw [equal_symmetric hT ht h k hs (symmetric_limit he (fun _ => gibbs_symmetric _ _ _ _))]
    exact ⟨w,he⟩
  rwa [hotState,hh.limUnder_eq]

theorem hot_eqm (hT : 0 < T) (ht : T ≤ t) (μ : ℝ) : Equilibrium t T μ (hotState t T μ) :=
  (grand_limit (l := id) hT tendsto_id (periodic_limit hT ht μ)).2

theorem hot_sym (hT : 0 < T) (ht : T ≤ t) (μ : ℝ) : Symmetric (hotState t T μ) :=
  symmetric_limit (periodic_limit hT ht μ) (fun _ => gibbs_symmetric _ _ _ _)

theorem eqm_limit {u : ℕ → State} {v : ℕ → ℝ} (hT : 0 < T) (hv : Tendsto v atTop (𝓝 μ))
    (hu : Tendsto u atTop (𝓝 ω)) (h : ∀ i, Equilibrium t T (v i) (u i)) :
    Equilibrium t T μ ω := by
  have hw := limit_ti hu (.of_forall fun i => (h i).1)
  refine ⟨hw,fun η hη => ?_⟩
  by_contra! he
  obtain ⟨k,A,ha,hb⟩ := find_test hw (b := (score t T μ η + densityEnergy t μ ω)/T)
    (by rw [lt_div_iff₀ hT]; unfold score at *; linarith)
  rw [lt_div_iff₀ hT] at hb
  let F (ν : ℝ) (ξ : State) := T * (Real.log 2 - 1/volume k * cost A ξ) -
    densityEnergy t ν ξ - score t T ν η
  have hc : Continuous (fun p : ℝ × State => F p.1 p.2) := by
    have hd := cost_cont A
    unfold F score densityEnergy rho corr
    fun_prop
  have hz : F μ ω < 0 := by unfold F; linarith
  have hd := hc.continuousAt.tendsto.comp (hv.prodMk_nhds hu)
  obtain ⟨i,hi⟩ := (hd.eventually (gt_mem_nhds hz)).exists
  change F (v i) (u i) < 0 at hi
  unfold F at hi
  have hg := (h i).2 η hη
  unfold score at hg hi
  linarith [mul_le_mul_of_nonneg_left (test_s (h i).1 ha) hT.le]

theorem state_cont (hT : 0 < T) (ht : T ≤ t) : Continuous (hotState t T) := by
  apply continuous_iff_continuousAt.mpr
  intro μ
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨η,w,_,hw,hη⟩ := ti_subseq (m := fun i => hotState t T (u i))
    (fun i => (hot_eqm hT ht _).1)
  have hk := eqm_limit hT (hu.comp hw.tendsto_atTop) hη (fun _ => hot_eqm hT ht _)
  have hh := equal_symmetric hT ht (hot_eqm hT ht μ) hk (hot_sym hT ht μ)
    (symmetric_limit hη (fun _ => hot_sym hT ht _))
  rw [hh]
  exact ⟨w,hη⟩

end CubicXY.Heat
