module

public import CubicXY.FieldIndependence
public import CubicXY.Moving
public import CubicXY.OpticalResponse

/-! Thermodynamic current response for varying supporting fields. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

variable {t μ η ν P : ℝ} {L : ℕ} {ψ : Wave (Site L)} {ω : State}

theorem Ground.probe_at (hg : Ground t η L ψ) (ht : 0 < t) (μ : ℝ) (k : Axis)
    {n : ℕ} (hn : Odd n) :
    (hg.toField.lines k).moment n =
      Interaction.probe (Interaction.field t μ 0) (Interaction.flux t k) n (inBox L ψ) := by
  rw [hg.toField.moment_odd k hn,Interaction.probe_eq (hg.invariant ht),
    Interaction.field_total,Interaction.flux_total]
  simp only [fieldOp,Complex.ofReal_zero,zero_smul,sub_zero,(number_ad t η μ L k n).2]

theorem Ground.controlled_at (hg : Ground t η L ψ) (ht : 0 < t) (μ : ℝ) (k : Axis) :
    (hg.toField.lines k).Controlled (8*(Interaction.B t μ)^2) (16*Interaction.B t μ) := by
  intro n hn
  rw [hg.probe_at ht μ k hn]
  exact Interaction.probe_bound (Interaction.field_within t μ ⟨le_rfl,zero_le_one⟩)
    (Interaction.flux_within t μ k) (Interaction.B_pos _ _) (inBox_bound hg.1) n

section Growing

variable {u : ℕ → ℝ} {l : ℕ → ℕ} {v : ∀ i, Wave (Site (l i))}

theorem moving_local {α : Type} [TopologicalSpace α] {F : State → α} {a : α}
    (ht : 0 < t) (hl : Tendsto l atTop atTop) (hu : Tendsto u atTop (𝓝 μ))
    (hg : ∀ i, Ground t (u i) (l i) (v i))
    (hc : Continuous F) (he : ∀ ω, Minimizes t μ ω → F ω = a) :
    Tendsto (fun i => F (inBox (l i) (v i))) atTop (𝓝 a) := by
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨U,hsub,hopen,ha⟩ := mem_nhds_iff.mp hs
  by_contra hn
  change ¬∀ᶠ i in atTop, F (inBox (l i) (v i)) ∈ s at hn
  rw [not_eventually] at hn
  obtain ⟨f,hf,hd⟩ := exists_seq_forall_of_frequently hn
  obtain ⟨η,_,g,hg',hw⟩ := bounded_compact.tendsto_subseq
    (x := fun n => averaged (l (f n)) (v (f n))) (fun n => averaged_bound (hg _).1)
  have hm := moving_minimizes (ψ := fun i => v (f (g i))) (hl.comp (hf.comp hg'.tendsto_atTop))
    (hu.comp (hf.comp hg'.tendsto_atTop)) (fun n => hg _) hw
  have hlim := hc.continuousAt.tendsto.comp hw
  rw [he _ hm] at hlim
  obtain ⟨n,hmem⟩ := (hlim.eventually (hopen.mem_nhds ha)).exists
  change F (averaged (l (f (g n))) (v (f (g n)))) ∈ U at hmem
  rw [(hg _).averaged_eq ht] at hmem
  exact hd _ (hsub hmem)

theorem moving_moment (ht : 0 < t) (hμ : μ ∈ band t) (h : Minimizes t μ ω)
    (hl : Tendsto l atTop atTop) (hu : Tendsto u atTop (𝓝 μ))
    (hg : ∀ i, Ground t (u i) (l i) (v i)) (k : Axis) {n : ℕ} (hn : Odd n) :
    Tendsto (fun i => ((hg i).toField.lines k).moment n) atTop
      (𝓝 (Interaction.probe (Interaction.field t μ 0) (Interaction.flux t k) n ω)) := by
  simp only [fun i => (hg i).probe_at ht μ k hn]
  refine moving_local ht hl hu hg ((Interaction.continuous_probe t μ k n).comp
    (continuous_const.prodMk continuous_id)) ?_
  intro η hη
  have he : Interaction.Same η ω := neutral_agreement ht hμ η ω hη h
  exact he.probe_eq (Interaction.field_neutral t μ) (Interaction.flux_neutral t k) n

theorem Common.moving_response (hc : Common t μ ν P) (ht : 0 < t) (hμ : μ ∈ band t)
    (hν : 0 < ν) (hl : Tendsto l atTop atTop) (hu : Tendsto u atTop (𝓝 μ))
    (hg : ∀ i, Ground t (u i) (l i) (v i)) (k : Axis) :
    Tendsto (fun i => ((hg i).toField.lines k).response ν) atTop (𝓝 P) := by
  choose ψ hψ using exists_ground t μ
  let b := fun i => ProbeBox.pure ht (hψ i)
  have hb : Exhausts b := pure_exhausts ht tendsto_id hψ
  have hp := Interaction.B_pos t μ
  have he : Tendsto (fun i => ((hg i).toField.lines k).response ν - ((b i).lines k).response ν)
      atTop (𝓝 0) := by
    refine Lines.response_match (A:=fun i => (hg i).toField.lines k) (B:=fun i => (b i).lines k)
      ?_ ?_ hν (fun i => (hg i).controlled_at ht μ k) (fun i => (b i).controlled k) ?_
    · positivity
    · positivity
    intro n hn
    have hw := chosen_min t μ
    simpa only [sub_self] using (moving_moment ht hμ hw hl hu hg k hn).sub
      (hb.moments ht hμ hw k hn)
  simpa only [zero_add,sub_add_cancel] using he.add (hc b hb k)

theorem Common.moving_kubo (hc : Common t μ ν P) (ht : 0 < t) (hμ : μ ∈ band t)
    (hν : 0 < ν) (h : Minimizes t μ ω) (hu : Tendsto u atTop (𝓝 μ)) (k : Axis)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ ψ, Ground t (u L) L ψ → |kubo t (u L) k ν L ψ - (2*t*G ω - 2*P)| < ε := by
  by_contra hh
  rw [not_eventually] at hh
  obtain ⟨l,hl,hf⟩ := exists_seq_forall_of_frequently hh
  push Not at hf
  choose ψ hψ hn using hf
  have hg : Tendsto (fun i => G (inBox (l i) (ψ i))) atTop (𝓝 (G ω)) := by
    refine moving_local ht hl (hu.comp hl) hψ (by unfold G corr; fun_prop) ?_
    intro η hη
    exact congrArg Complex.re (neutral_agreement ht hμ η ω hη h _ (by rfl))
  have ha := (hg.const_mul (2*t)).sub ((hc.moving_response ht hμ hν hl (hu.comp hl) hψ k).const_mul 2)
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp ha ε he).exists
  rw [Real.dist_eq] at hi
  have hj := hn i
  rw [(hψ i).kubo_eq ht hν] at hj
  exact (not_lt.mpr hj) hi

end Growing

end CubicXY
