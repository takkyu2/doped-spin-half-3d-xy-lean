module

public import CubicXY.Far
public import CubicXY.PairFloor

/-! Uniformity over all states allowed in each box, including at number crossings. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

/-- A family of box states to which both limit arguments apply. -/
def Tracks (P : ∀ L, Table (Site L) → Prop) (ω : State) : Prop :=
  ∀ {l : ℕ → ℕ} {m : ∀ i, Table (Site (l i))}, Tendsto l atTop atTop → (∀ i, P (l i) (m i)) →
    OptimalBoxes l m ω ∧ ∃ B : ℕ → ℝ, (∀ i, SpectrumAt (m i) (B i)) ∧
      Tendsto B atTop (𝓝 (condensate ω))

variable {P : ∀ L, Table (Site L) → Prop} {ω : State} {ε : ℝ}

theorem Tracks.outside (h : Tracks P ω)
    (hl : Tendsto (corr ω 0) cofinite (𝓝 (condensate ω:ℂ))) (hε : 0 < ε) :
    ∃ F : Finset Cell, ∀ᶠ L : ℕ in atTop, ∀ m, P L m →
      ∀ x, x ∉ F.image (project L) → dist (boxPair m x) (condensate ω:ℂ) < ε := by
  by_contra! he
  have hh (i : ℕ) : ∃ L : ℕ, i ≤ L ∧ ∃ m, P L m ∧ ∃ x, x ∉ (neighbourhood i).image (project L)
      ∧ ε ≤ dist (boxPair m x) (condensate ω:ℂ) := by
    obtain ⟨L,hL,hg⟩ := ((he (neighbourhood i)).and_eventually (eventually_ge_atTop i)).exists
    exact ⟨L,hg,hL⟩
  choose l hk m hm z hz hx using hh
  have hv := tendsto_atTop_mono (f:=id) hk tendsto_id
  have hf : Escapes l z := by
    intro x
    filter_upwards [neighbourhood_exhaust x] with i hi hi'
    exact hz i (mem_image.mpr ⟨x,hi,hi'.symm⟩)
  obtain ⟨ha,B,hb,hc⟩ := h hv hm
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp (ha.far hf hb hc hl) ε hε).exists
  exact (hx i).not_gt hi

theorem Tracks.inside (h : Tracks P ω) (x : Cell) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ m, P L m →
      dist (boxPair m (project L x)) (corr ω 0 x) < ε := by
  by_contra he
  rw [not_eventually] at he
  obtain ⟨l,hl,hf⟩ := exists_seq_forall_of_frequently he
  push Not at hf
  choose m hm hx using hf
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp ((h hl hm).1.pair_limit x) ε hε).exists
  exact (hx i).not_gt hi

theorem near_re {z w : ℂ} (h : dist z w < ε) : w.re - ε < z.re := by
  rw [dist_eq_norm] at h
  have he := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h)
  rw [Complex.sub_re] at he
  linarith

theorem Tracks.lower (h : Tracks P ω)
    (hl : Tendsto (corr ω 0) cofinite (𝓝 (condensate ω:ℂ)))
    (hp : ∀ x, 0 ≠ x → condensate ω ≤ (corr ω 0 x).re) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ m, P L m →
      ∀ x, 0 ≠ x → condensate ω - ε < (boxPair m x).re := by
  obtain ⟨F,hF⟩ := h.outside hl hε
  have hi : ∀ᶠ L : ℕ in atTop, ∀ y ∈ F, ∀ m, P L m →
      dist (boxPair m (project L y)) (corr ω 0 y) < ε :=
    (eventually_all_finset _).mpr fun y _ => h.inside y hε
  filter_upwards [hF,hi] with L ho hh m hm x hx
  by_cases he : x ∈ F.image (project L)
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    have hn : 0 ≠ y := fun h => hx (by rw [← h,project_zero])
    exact (sub_le_sub_right (hp y hn) ε).trans_lt (near_re (hh y hy _ hm))
  exact near_re (ho _ hm x he)

end CubicXY.Heat
