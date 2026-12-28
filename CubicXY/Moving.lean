module

public import CubicXY.Agreement
public import CubicXY.Symmetry

/-! Moving longitudinal fields and neutral thermodynamic limits. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

variable {t μ : ℝ} {ω : State} {u : ℕ → ℝ}

theorem energy_along {s : ℕ → State} (hu : Tendsto u atTop (𝓝 μ))
    (hs : Tendsto s atTop (𝓝 ω)) (t : ℝ) :
    Tendsto (fun n => densityEnergy t (u n) (s n)) atTop (𝓝 (densityEnergy t μ ω)) := by
  have hc : Continuous (fun p : ℝ × State => densityEnergy t p.1 p.2) := by
    unfold densityEnergy corr rho
    fun_prop
  exact hc.continuousAt.tendsto.comp (hu.prodMk_nhds hs)

theorem moving_minimizes {L : ℕ → ℕ} {ψ : ∀ n, Wave (Site (L n))}
    (hL : Tendsto L atTop atTop) (hu : Tendsto u atTop (𝓝 μ))
    (hψ : ∀ n, Ground t (u n) (L n) (ψ n))
    (hw : Tendsto (fun n => averaged (L n) (ψ n)) atTop (𝓝 ω)) : Minimizes t μ ω := by
  refine ⟨averaged_limit hL (fun n => (hψ n).1) hw, ?_⟩
  intro η hη
  have hv := (boundary_zero t).comp hL
  have hp := le_of_tendsto_of_tendsto (energy_along hu hw t)
    ((energy_along hu (tendsto_const_nhds (x := η)) t).add hv)
    (Eventually.of_forall fun n => (hψ n).comparison hη)
  simpa using hp

theorem moving_eventually (ht : 0 < t) (hu : Tendsto u atTop (𝓝 μ))
    {s : Set State} (hs : IsOpen s) (h : ∀ ω, Minimizes t μ ω → ω ∈ s) :
    ∀ᶠ L in atTop, ∀ ψ, Ground t (u L) L ψ → inBox L ψ ∈ s := by
  by_contra he
  rw [not_eventually] at he
  obtain ⟨L,hL,hf⟩ := exists_seq_forall_of_frequently he
  push Not at hf
  choose ψ hψ hn using hf
  obtain ⟨η,_,v,hv,hω⟩ := bounded_compact.tendsto_subseq
    (x := fun n => averaged (L n) (ψ n)) (fun n => averaged_bound (hψ _).1)
  have hl := hL.comp hv.tendsto_atTop
  have hm : Minimizes t μ η := moving_minimizes (ψ := fun n => ψ (v n)) hl
    (hu.comp hl) (fun n => hψ _) hω
  obtain ⟨n,hmem⟩ := (hω.eventually (hs.mem_nhds (h _ hm))).exists
  change averaged (L (v n)) (ψ (v n)) ∈ s at hmem
  rw [(hψ (v n)).averaged_eq ht] at hmem
  exact hn _ hmem

theorem moving_neutral (ht : 0 < t) (hμ : μ ∈ band t) (h : Minimizes t μ ω)
    (hu : Tendsto u atTop (𝓝 μ)) (w : Word Cell) (hw : charge w = 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ ψ, Ground t (u L) L ψ → dist (inBox L ψ w) (ω w) < ε := by
  refine moving_eventually (s := {η | dist (η w) (ω w) < ε}) ht hu
    (isOpen_lt ((continuous_apply _).dist continuous_const) continuous_const) ?_
  intro η hη
  change dist (η w) (ω w) < ε
  rwa [neutral_agreement ht hμ η ω hη h w hw,dist_self]

end CubicXY
