module

public import CubicXY.AtomLimit

/-! Zero-temperature order from the microscopic finite Hamiltonian. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

variable {t μ : ℝ} {L : ℕ} {ψ : Wave (Site L)} {ω : State}

theorem neutral_seq (ht : 0 < t) (hμ : μ ∈ band t) (h : Minimizes t μ ω)
    {v : ∀ L, Wave (Site L)} (hg : ∀ L, Ground t μ L (v L)) (w : Word Cell) (hw : charge w = 0) :
    Tendsto (fun L => inBox L (v L) w) atTop (𝓝 (ω w)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [box_neutral ht (neutral_agreement ht hμ) h w hw ε hε] with L hL
  exact hL _ (hg L)

theorem Minimizes.trial_G (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) :
    Test.base (rho ω) ≤ G ω := by
  obtain ⟨hl,hu,_⟩ := interior_density ht hμ h
  have hp := pressure_trial t μ (show rho ω ∈ Set.Icc (0:ℝ) 1 from ⟨hl.le,hu.le⟩)
  rw [h.energy_eq ht hμ] at hp
  apply le_of_mul_le_mul_left _ ht
  unfold Test.base
  linarith

theorem Minimizes.moment_major (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t)
    (hm : μ ≤ 0) {A : ℝ} (hA : 1 ≤ A) (hg : G ω = A*Test.base (rho ω))
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    bandMoment t μ ω x < Test.shape (rho ω) A x := by
  have hr := (interior_density ht hμ h).1
  have hr' := h.half_le ht hm
  have h₁ : -(μ/t) ≤ 6+0/rho ω := by
    rw [zero_div,add_zero,← neg_div,div_le_iff₀ ht]
    linarith [hμ.1]
  have h₂ := Test.major_comparison hr hr' hx hx' hA (h.G_pos ht hμ).le hg.le
    (le_refl 0) h₁ (h.longitudinal_bound ht hμ (step_ne 0))
  rw [zero_div,add_zero] at h₂
  unfold bandMoment Test.shape
  have ha : 0 < A := by linarith
  linarith [mul_pos (sq_pos_of_pos ha) (Test.major_pos hr hr' hx hx')]

theorem moment_line {η : State} {r A : ℝ}
    (h₀ : bandMoment t μ η 0 ≤ Test.shape r A 0)
    (h₁ : bandMoment t μ η 1 ≤ Test.shape r A 1)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : bandMoment t μ η x ≤ Test.shape r A x := by
  unfold bandMoment Test.shape Test.major at *
  linear_combination (1-x)*h₀ + x*h₁

theorem Ground.mode_fourth (hg : Ground t μ L ψ) (ht : 0 < t)
    {m : ℤ} (hn : HasCount m ψ) (hr : rho (inBox L ψ) ≤ 1/2)
    (p : Site L) {C : ℝ} (hc : bandMoment t μ (inBox L ψ) (gamma p) ≤ C) :
    (weightP p*occP ψ p^2)^2 ≤ C*occP ψ p*weightP p*bubble t μ ψ p+
      4*(0:ℝ)^2*bubble t μ ψ p^2 := by
  have hv : occP ψ p ≤ vacP ψ p := by
    rw [UniformWave.vac_eq (hg.invariant ht) hg.1]; linarith
  have hw := weightP_nonneg p
  have ha := occ_nonneg ψ p
  have h₁ := hg.cubic_bound ht hn p hv
  rw [hg.first_identity ht] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hc (hg.bubble_nonneg ht.le p))
  have h₃ := mul_le_mul_of_nonneg_left hv (mul_nonneg hw (sq_nonneg (occP ψ p)))
  linear_combination (weightP p*occP ψ p)*(h₃.trans h₂)

theorem Ground.momentum_budget (hg : Ground t μ L ψ) (ht : 0 < t)
    {m : ℤ} (hn : HasCount m ψ) :
    block L (occP ψ) = rho (inBox L ψ) ∧
    block L (fun p => gamma p*occP ψ p) = G (inBox L ψ) ∧
    block L (bubble t μ ψ) ≤ 3*G (inBox L ψ)/4 := by
  have hv := volume_pos L
  rw [block_formula,block_formula,block_formula,UniformWave.occ_sum (hg.invariant ht),
    hg.gamma_sum ht,div_le_iff₀ hv]
  exact ⟨by field_simp,by field_simp,by linarith [hg.bubble_sum ht hn]⟩

theorem band_limit (ht : 0 < t) (hμ : μ ∈ band t) (h : Minimizes t μ ω)
    {v : ∀ L, Wave (Site L)} (hg : ∀ L, Ground t μ L (v L)) (x : ℝ) :
    Tendsto (fun L => bandMoment t μ (inBox L (v L)) x) atTop
      (𝓝 (bandMoment t μ ω x)) := by
  have hr : Tendsto (fun L => rho (inBox L (v L))) atTop (𝓝 (rho ω)) :=
    re_limit (neutral_seq ht hμ h hg [(0,true),(0,false)] rfl)
  have he : Tendsto (fun L => G (inBox L (v L))) atTop (𝓝 (G ω)) :=
    re_limit (neutral_seq ht hμ h hg [(0,true),(step 0,false)] rfl)
  have hz : Tendsto (fun L => longitudinal (inBox L (v L)) (step 0)) atTop
      (𝓝 (longitudinal ω (step 0))) :=
    (tendsto_const_nhds.sub (hr.const_mul (4:ℝ))).add
      ((re_limit (neutral_seq ht hμ h hg [(0,true),(0,false),(step 0,true),(step 0,false)]
        rfl)).const_mul (4:ℝ))
  exact ((he.const_mul 12).sub (((hr.const_mul 2).const_sub 1).const_mul (μ/t))).sub
    ((hz.const_mul 6).mul_const x)

set_option maxHeartbeats 700000 in
theorem Minimizes.bec_low (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t)
    (hm : μ ≤ 0) : rho ω / 300 < condensate ω := by
  let r := rho ω
  have hr : 0 < r := (interior_density ht hμ h).1
  have hr' : r ≤ 1/2 := h.half_le ht hm
  have hb : 0 < Test.base r := mul_pos hr (by linarith)
  let A := G ω / Test.base r
  have hA : 1 ≤ A := (one_le_div hb).mpr (h.trial_G ht hμ)
  have ha : G ω = A*Test.base r := (div_mul_cancel₀ _ hb.ne').symm
  obtain ⟨n,a,hi⟩ := Test.choose hr
  apply Test.close (θ:=0) hr hr' hi hA ha.le (by linarith) le_rfl (by positivity)
    (h.condensate_bounds ht hμ).1
  choose v m hg hn hd hx using Grid.ground_for_peak ht hm
  let η (L : ℕ) := inBox L (v L)
  have h₀ : Tendsto (fun L => rho (η L)) atTop (𝓝 r) :=
    re_limit (neutral_seq ht hμ h hg [(0,true),(0,false)] rfl)
  have h₁ : Tendsto (fun L => G (η L)) atTop (𝓝 (G ω)) :=
    re_limit (neutral_seq ht hμ h hg [(0,true),(step 0,false)] rfl)
  have h₂ : Tendsto (fun L => peakMass (v L)) atTop (𝓝 (condensate ω)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Grid.low_atom_limit ht hμ h (u := fun _ => μ) tendsto_const_nhds hε] with L hL
    rw [Real.dist_eq]
    exact hL _ (hg L) ⟨m L,hn L⟩ (hd L)
  have hstep {x : ℝ} (hxl : 0 ≤ x) (hxu : x ≤ 1) :
      ∀ᶠ L in atTop, bandMoment t μ (η L) x ≤ Test.shape r A x := by
    exact (band_limit ht hμ h hg x).eventually
      (ge_mem_nhds (h.moment_major ht hμ hm hA ha hxl hxu))
  have even : Tendsto (fun i : ℕ => 2*i) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun i => by change i ≤ 2*i; omega) tendsto_id
  have hl := h₀.add ((h₁.sub (h₀.mul_const (1-r))).const_mul (Test.slope r n))
  have hu := (((h₂.const_mul (Test.test r n 1+3*Test.test r n (1/3))).add
    (((h₁.const_mul 3).div_const 4).const_mul (Test.price r))).add_const
      (Test.cost r A a*a)).add_const (0/(2*Test.price r)*(9/8))
  refine le_of_tendsto_of_tendsto (hl.comp even) (hu.comp even) ?_
  filter_upwards [even.eventually (Test.total_budget hr hr' hi hA (le_refl 0)),
    even.eventually (hstep le_rfl zero_le_one),even.eventually (hstep zero_le_one le_rfl)]
    with i hi' hj hk
  let L := 2*i
  obtain ⟨hρ,hg',hc⟩ := (hg L).momentum_budget ht (hn L)
  refine hi' (show Even (L+4) from ⟨i+2,by unfold L; omega⟩) _ _ _ _ (occ_nonneg _) (hx L)
    ((hg L).bubble_nonneg ht.le) hρ hg' hc ?_
  intro p _ hp
  exact (hg L).mode_fourth ht (hn L) (hd L) p
    (moment_line hj hk hp.le ((le_abs_self _).trans (abs_gamma _)))

theorem Minimizes.bec (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) :
    minority ω / 300 < condensate ω := by
  rcases le_total μ 0 with he|he
  · exact lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      (h.bec_low ht hμ he)
  have hh := h.holes.bec_low ht (neg_mem_band hμ) (neg_nonpos.mpr he)
  rw [rho_holes h.1.1,h.hole_condensate ht hμ] at hh
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) hh

theorem Minimizes.ordered (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) :
    0 < condensate ω :=
  (div_pos (interior_density ht hμ h).2.2 (by norm_num)).trans (h.bec ht hμ)

end CubicXY
