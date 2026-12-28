module

public import CubicXY.SectorModel
public import CubicXY.Selection
public import CubicXY.GroundClaims

/-! Selection of any prescribed sequence and convergence of its supporting fields. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

variable {t μ ρ : ℝ} {N : ℕ → ℕ} {L n : ℕ} {ψ φ : Wave (Site L)}

theorem Fixed.count (h : Fixed n ψ) : HasCount n ψ := h

theorem Canonical.ground (h : Canonical t L n ψ) (hμ : μ ∈ selects t L n) :
    Ground t μ L ψ := by
  obtain ⟨φ,hg,hp⟩ := hμ
  refine ⟨h.2.1,fun v hv => le_trans ?_ (hg.2 v hv)⟩
  rw [h.1.count.energy_field h.2.1,hp.energy_field hg.1]
  exact sub_le_sub (h.2.2 φ hp hg.1) le_rfl

theorem Ground.canonical (hg : Ground t μ L ψ) (hp : HasCount n ψ) :
    Canonical t L n ψ := by
  refine ⟨hp,hg.1,?_⟩
  intro φ hq hu
  have he := hg.2 φ hu
  rw [hp.energy_field hg.1,hq.count.energy_field hu] at he
  linarith

theorem canonical_exists (ht : 0 < t) (L n : ℕ) (hn : n ≤ Fintype.card (Site L)) :
    ∃ ψ, Canonical t L n ψ := by
  obtain ⟨_,ψ,hg,hp⟩ := field_for_count ht L n (by positivity) (by exact_mod_cast hn)
  exact ⟨ψ,hg.canonical hp⟩

theorem selected_fraction (ht : 0 < t) (hμ : μ ∈ band t) {m : ℕ → ℤ}
    (hm : ∀ L, μ ∈ selects t L (m L)) :
    Tendsto (fun L => (m L:ℝ)/volume L) atTop (𝓝 (filling t μ)) := by
  choose v hv hp using (show ∀ L, ∃ v, Ground t μ L v ∧ HasCount (m L) v from hm)
  have h := chosen_min t μ
  have he := re_limit (neutral_seq ht hμ h hv [(0,true),(0,false)] rfl)
  have hw (L) : (m L:ℝ) / volume L = rho (inBox L (v L)) := by
    rw [← (hv L).averaged_eq ht,(hp L).density (hv L).1]
  simp_rw [hw]
  rw [h.filling_eq ht]
  exact he

theorem selects_order {η : ℝ} {i j : ℤ} (hμ : μ ∈ selects t L i) (hη : η ∈ selects t L j)
    (h : (i:ℝ) / volume L < (j:ℝ) / volume L) : μ ≤ η := by
  obtain ⟨ψ,hg,hp⟩ := hμ
  obtain ⟨φ,hf,hq⟩ := hη
  by_contra! hh
  exact (not_le_of_gt h) (div_le_div_of_nonneg_right (by exact_mod_cast hf.count_mono hq hg hp hh)
    (volume_pos _).le)

theorem selected_field_limit (ht : 0 < t) (hμ : μ ∈ band t)
    (hN : DensitySeq N (filling t μ)) {u : ℕ → ℝ}
    (hu : ∀ L, u L ∈ selects t L (N L)) : Tendsto u atTop (𝓝 μ) := by
  have hρ : Tendsto (fun L => ((N L:ℤ):ℝ) / volume L) atTop (𝓝 (filling t μ)) := by
    simpa using hN.2
  have hs := (unique_density ht).strict (separate_band ht)
  obtain ⟨hl,hr⟩ := hμ
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨η,he,hm⟩ := exists_between (max_lt hl hx)
    choose v m hg hp using sector_ground t η
    have ha (L) : η ∈ selects t L (m L) := ⟨v L,hg L,hp L⟩
    have hη : η ∈ band t := ⟨(max_lt_iff.mp he).1,hm.trans hr⟩
    filter_upwards [Filter.Tendsto.eventually_lt (selected_fraction ht hη ha) hρ
      (hs hη ⟨hl,hr⟩ hm)] with L hL
    exact (max_lt_iff.mp he).2.trans_le (selects_order (ha L) (hu L) hL)
  · intro x hx
    obtain ⟨η,hm,he⟩ := exists_between (lt_min hr hx)
    choose v m hg hp using sector_ground t η
    have ha (L) : η ∈ selects t L (m L) := ⟨v L,hg L,hp L⟩
    have hη : η ∈ band t := ⟨hl.trans hm,(lt_min_iff.mp he).1⟩
    filter_upwards [Filter.Tendsto.eventually_lt hρ (selected_fraction ht hη ha)
      (hs ⟨hl,hr⟩ hη hm)] with L hL
    exact (selects_order (hu L) (ha L) hL).trans_lt (lt_min_iff.mp he).2

theorem supporting_fields (ht : 0 < t) (hμ : μ ∈ band t) (hN : DensitySeq N (filling t μ)) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 μ) ∧ ∀ L, u L ∈ selects t L (N L) := by
  choose u hu using fun L => field_for_count ht L (N L) (by positivity) (by exact_mod_cast hN.1 L)
  exact ⟨u,selected_field_limit ht hμ hN hu,hu⟩

end CubicXY
