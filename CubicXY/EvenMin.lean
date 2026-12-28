module

public import CubicXY.AnalyticRoot
public import CubicXY.TwistModel

/-! An even analytic branch wins throughout a neighborhood of zero. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

section Even

variable {f g : ℝ → ℝ}

theorem even_sign {δ : ℝ} (hδ : 0 < δ) (hf : ∀ s, f (-s) = f s) (hc : ContinuousAt f 0)
    (hl : ∀ x ∈ Set.Ioo (0:ℝ) δ, f x ≤ 0) : ∀ᶠ x in 𝓝 (0:ℝ), f x ≤ 0 := by
  have h0 : f 0 ≤ 0 := by
    refine le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
      with x hx hx'
    exact hl x ⟨hx,hx'⟩
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hδ) hδ] with x hx
  rcases lt_trichotomy x 0 with h|h|h
  · rw [← hf x]
    exact hl _ ⟨neg_pos.mpr h,neg_lt.mp hx.1⟩
  · exact h.symm ▸ h0
  · exact hl x ⟨h,hx.2⟩

theorem analytic_sign (hf : ∀ s, f (-s) = f s) (ha : AnalyticAt ℝ f 0) :
    (∀ᶠ s in 𝓝 (0:ℝ), f s ≤ 0) ∨ (∀ᶠ s in 𝓝 (0:ℝ), 0 ≤ f s) := by
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h|h
  · exact .inl (h.mono fun _ he => he.le)
  have he := h.and (ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp he
  have hp (x) (hx : x ∈ Set.Ioo (0:ℝ) δ) : f x ≠ 0 ∧ AnalyticAt ℝ f x := by
    apply hd
    exact ⟨by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hx.1]; exact hx.2,hx.1.ne'⟩
  have hc : ContinuousOn f (Set.Ioo 0 δ) := fun x hx => (hp x hx).2.continuousAt.continuousWithinAt
  by_cases hneg : ∃ x ∈ Set.Ioo (0:ℝ) δ, f x < 0
  · obtain ⟨x,hx,ht⟩ := hneg
    refine .inl (even_sign hδ hf ha.continuousAt ?_)
    intro y hy
    by_contra! hpos
    obtain ⟨z,hz,hze⟩ := isPreconnected_Ioo.intermediate_value hx hy hc
      (show (0:ℝ) ∈ Set.Icc (f x) (f y) from ⟨ht.le,hpos.le⟩)
    exact (hp z hz).1 hze
  push Not at hneg
  have hn := even_sign (f:=fun s => -f s) hδ (fun s => congrArg Neg.neg (hf s))
    ha.continuousAt.neg (fun x hx => neg_nonpos.mpr (hneg x hx))
  exact .inr (hn.mono fun _ he => neg_nonpos.mp he)

theorem analytic_order (hf : ∀ s, f (-s) = f s) (hg : ∀ s, g (-s) = g s)
    (ha : AnalyticAt ℝ f 0) (hb : AnalyticAt ℝ g 0) :
    (∀ᶠ s in 𝓝 (0:ℝ), f s ≤ g s) ∨ (∀ᶠ s in 𝓝 (0:ℝ), g s ≤ f s) := by
  simpa only [Pi.sub_apply,sub_nonpos,sub_nonneg] using
    analytic_sign (f:=f-g) (fun s => by simp [hf,hg]) (ha.sub hb)

theorem least_analytic {ι : Type} (S : Finset ι) (hS : S.Nonempty) (F : ι → ℝ → ℝ)
    (h : ∀ i ∈ S, AnalyticAt ℝ (F i) 0) (he : ∀ i s, F i (-s) = F i s) :
    ∃ i ∈ S, ∀ᶠ s in 𝓝 (0:ℝ), ∀ j ∈ S, F i s ≤ F j s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hS
  | @insert i S hi ih =>
    rcases S.eq_empty_or_nonempty with rfl|hS'
    · exact ⟨i,by simp,Eventually.of_forall fun _ => by simp⟩
    obtain ⟨j,hj,hmin⟩ := ih hS' (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have h₁ := Finset.mem_insert_self i S
    have h₂ : j ∈ insert i S := Finset.mem_insert_of_mem hj
    rcases analytic_order (he i) (he j) (h i h₁) (h j h₂) with hle|hle
    · refine ⟨i,h₁,?_⟩
      filter_upwards [hle,hmin] with s hs hm k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact le_rfl
      · exact hs.trans (hm k hk)
    refine ⟨j,h₂,?_⟩
    filter_upwards [hle,hmin] with s hs hm k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact hs
    · exact hm _ hk

theorem even_deriv (hf : ∀ s, f (-s) = f s) (h : DifferentiableAt ℝ f 0) : HasDerivAt f 0 0 := by
  have hd : HasDerivAt (fun s : ℝ => -s) (-1) 0 := (hasDerivAt_id' 0).neg
  have hg : HasDerivAt f (deriv f 0) (-(0:ℝ)) := by rw [neg_zero]; exact h.hasDerivAt
  have he : HasDerivAt f (deriv f 0 * -1) 0 :=
    (hg.comp 0 hd).congr_of_eventuallyEq (Eventually.of_forall fun s => (hf s).symm)
  have hz : deriv f 0 = 0 := by linarith [he.unique h.hasDerivAt]
  simpa only [hz] using h.hasDerivAt

theorem twist_regular (L : ℕ) (hf : ∀ s, f (-s) = f s) (ha : ContDiffAt ℝ ⊤ f 0) :
    TwistRegular L f := by
  have hd := (ha.eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)
  have hh : DifferentiableAt ℝ (deriv f) 0 := ha.analyticAt.deriv.differentiableAt
  refine ⟨hd,even_deriv hf hd.self_of_nhds,hh,?_⟩
  let p : ℝ → ℝ := fun x => x / (L+4:ℝ)
  have h0 : p 0 = 0 := zero_div _
  have hp (x) : HasDerivAt p (1/(L+4:ℝ)) x := (hasDerivAt_id' x).div_const _
  have ht : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [h0] using (hp 0).continuousAt.tendsto
  have he : deriv (fun φ => f (p φ)) =ᶠ[𝓝 0] fun x => deriv f (p x) * (1/(L+4:ℝ)) := by
    filter_upwards [ht.eventually hd] with x hx
    exact (hx.hasDerivAt.comp x (hp x)).deriv
  have hy := (show HasDerivAt (deriv f) (deriv (deriv f) 0) (p 0) by
    rw [h0]; exact hh.hasDerivAt).comp 0 (hp 0)
  have hz := (hy.mul_const (1/(L+4:ℝ))).congr_of_eventuallyEq he
  rw [helicity,hz.deriv]
  simp [volume,Site,Coord,ZMod.card]
  field_simp

end Even

end CubicXY
