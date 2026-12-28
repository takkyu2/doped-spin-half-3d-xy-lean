module

public import CubicXY.EntropyRate

/-! Grand-canonical pressure and all periodic and near-equilibrium limits. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {t T μ : ℝ} {L k : ℕ} {ω η : State} {m : Table (Site L)}

def score (t T μ : ℝ) (ω : State) := T * s ω - densityEnergy t μ ω

def value (t T μ : ℝ) (m : Table (Site L)) :=
  T * (entropy m/volume L) - densityEnergy t μ (periodic m)

def Equilibrium (t T μ : ℝ) (ω : State) : Prop := TI ω ∧ ∀ η, TI η → score t T μ η ≤ score t T μ ω

theorem trial_all (hT : 0 < T) (t μ : ℝ) (h : TI ω) {b : ℝ} (hb : b < score t T μ ω) :
    ∀ᶠ L in atTop, b < hotBox t T μ L := by
  have he := (tendsto_const_nhds (x := score t T μ ω)).sub (boundary_zero t)
  rw [sub_zero] at he
  filter_upwards [he.eventually (lt_mem_nhds hb)] with L hL
  refine hL.trans_le (le_trans ?_ (trial_ti hT t μ L h))
  unfold score
  linarith [mul_le_mul_of_nonneg_left (s_le h L) hT.le]

variable {l : ℕ → ℕ} {r : ∀ i, Table (Site (l i))}

theorem above (hT : 0 < T) (t μ : ℝ) (hl : Tendsto l atTop atTop)
    (hr : ∀ i, Homogeneous (r i)) (h : Tendsto (fun i => periodic (r i)) atTop (𝓝 ω))
    {b : ℝ} (hb : score t T μ ω < b) :
    ∀ᶠ i in atTop, value t T μ (r i) < b := by
  have hw := Homogeneous.ti hl hr h
  let d := (b-score t T μ ω)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hb)
  have hs : s ω < s ω + d/T := lt_add_of_pos_right _ (div_pos hd hT)
  have hp := pack_limit hl (fun i => (hr i).1) (fun i _ j => (hr i).tile j) hw h hs
  have he := ((continuous_densityEnergy t μ).continuousAt.tendsto.comp h).eventually
    (lt_mem_nhds (sub_lt_self _ hd))
  filter_upwards [hp,he] with i hi hi'
  change densityEnergy t μ ω - d < densityEnergy t μ (periodic (r i)) at hi'
  have hm := mul_lt_mul_of_pos_left hi hT
  rw [mul_add,mul_div_cancel₀ _ hT.ne'] at hm
  unfold d score at *
  unfold value
  linarith

theorem grand_limit (hT : 0 < T) {t μ : ℝ} (hl : Tendsto l atTop atTop)
    (h : Tendsto (fun i => gibbs t μ T⁻¹ (l i)) atTop (𝓝 ω)) :
    Tendsto (fun i => hotBox t T μ (l i)) atTop (𝓝 (score t T μ ω)) ∧
    Equilibrium t T μ ω := by
  have hr (i) := homogeneous_grand t T μ (l i)
  have hw := Homogeneous.ti hl hr h
  have ht : Tendsto (fun i => hotBox t T μ (l i)) atTop (𝓝 (score t T μ ω)) := by
    refine tendsto_order.mpr ⟨fun _ hb => hl.eventually (trial_all hT _ _ hw hb),fun b hb => ?_⟩
    filter_upwards [above hT t μ hl hr h hb] with i hi
    rw [grand_opt hT]
    exact hi
  refine ⟨ht,hw,fun η hη => ?_⟩
  by_contra! hh
  obtain ⟨b,hb,hb'⟩ := exists_between hh
  obtain ⟨i,hi,hi'⟩ := ((ht.eventually (gt_mem_nhds hb)).and
    (hl.eventually (trial_all hT t μ hη hb'))).exists
  exact hi.not_ge hi'.le

theorem grand_subseq (t T μ : ℝ) (l : ℕ → ℕ) :
    ∃ (ω : State) (u : ℕ → ℕ), StrictMono u ∧
      Tendsto (fun i => gibbs t μ T⁻¹ (l (u i))) atTop (𝓝 ω) := by
  obtain ⟨ω,_,u,hu,hw⟩ := bounded_compact.tendsto_subseq
    (x := fun i => gibbs t μ T⁻¹ (l i)) (fun _ => gibbs_bounded _ _ _ _)
  exact ⟨ω,u,hu,hw⟩

theorem exists_eqm (hT : 0 < T) (t μ : ℝ) : ∃ ω, Equilibrium t T μ ω := by
  obtain ⟨ω,u,hu,hw⟩ := grand_subseq t T μ id
  exact ⟨ω,(grand_limit hT hu.tendsto_atTop hw).2⟩

theorem Equilibrium.limit (hw : Equilibrium t T μ ω) (hT : 0 < T) :
    Tendsto (hotBox t T μ) atTop (𝓝 (score t T μ ω)) := by
  apply tendsto_of_subseq_tendsto
  intro l hl
  obtain ⟨η,u,hu,hη⟩ := grand_subseq t T μ l
  obtain ⟨hp,hq⟩ := grand_limit hT (hl.comp hu.tendsto_atTop) hη
  rw [le_antisymm (hw.2 _ hq.1) (hq.2 _ hw.1)] at hp
  exact ⟨u,hp⟩

theorem Equilibrium.pressure (hw : Equilibrium t T μ ω) (hT : 0 < T) :
    hotPressure t T μ = score t T μ ω := (hw.limit hT).limUnder_eq

theorem hot_limit (hT : 0 < T) (t μ : ℝ) :
    Tendsto (hotBox t T μ) atTop (𝓝 (hotPressure t T μ)) := by
  obtain ⟨ω,hw⟩ := exists_eqm hT t μ
  rw [hw.pressure hT]
  exact hw.limit hT

theorem variational (hT : 0 < T) (t μ : ℝ) (hω : TI ω) :
    score t T μ ω ≤ hotPressure t T μ := by
  obtain ⟨η,he⟩ := exists_eqm hT t μ
  rw [he.pressure hT]
  exact he.2 _ hω

theorem near_limit (hT : 0 < T) (hl : Tendsto l atTop atTop)
    (hr : ∀ i, Homogeneous (r i)) (h : Tendsto (fun i => periodic (r i)) atTop (𝓝 ω))
    (hp : Tendsto (fun i => value t T μ (r i)) atTop (𝓝 (hotPressure t T μ))) :
    Equilibrium t T μ ω := by
  refine ⟨Homogeneous.ti hl hr h,fun η hη => (variational hT t μ hη).trans ?_⟩
  by_contra! hh
  obtain ⟨b,hb,hb'⟩ := exists_between hh
  obtain ⟨i,hi,hi'⟩ := ((above hT t μ hl hr h hb).and (hp.eventually (lt_mem_nhds hb'))).exists
  exact hi.not_ge hi'.le

end CubicXY.Heat
