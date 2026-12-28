module

public import CubicXY.RowWindow
public import CubicXY.TrackModels

/-! The off-diagonal minimum, distant pairs and the single macroscopic mode in both ensembles. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {P : ∀ L, Table (Site L) → Prop} {ω : State} {ε M : ℝ} {F : Finset Cell}
  {u : ℕ → ℝ} {N : ℕ → ℕ} {Q : ℕ → Option ℕ}

theorem row_minimum {v : Site L → ℂ} (hε : 0 < ε)
    (hp : ∀ x, 0 ≤ v x) (hl : ∀ x, 0 ≠ x → M - ε < (v x).re)
    (hh : F.card + 1 < Fintype.card (Site L))
    (ho : ∀ y, y ∉ F.image (project L) → dist (v y) (M:ℂ) < ε/2) :
    ∃ y, 0 ≠ y ∧ dist (v y) (M:ℂ) < ε ∧ ∀ x, 0 ≠ x → (v y).re ≤ (v x).re := by
  obtain ⟨w,hw,hf⟩ := sample_outside hh
  obtain ⟨y,hy,hm⟩ := (univ.erase (0:Site L)).exists_min_image (fun x => (v x).re)
    ⟨w,mem_erase.mpr ⟨hw.symm,mem_univ _⟩⟩
  have hn := (mem_erase.mp hy).1.symm
  refine ⟨y,hn,?_,fun x hx => hm x (mem_erase.mpr ⟨hx.symm,mem_univ _⟩)⟩
  have hu := hm w (mem_erase.mpr ⟨hw.symm,mem_univ _⟩)
  have he := near_re (by rw [dist_comm]; exact ho w hf : dist (M:ℂ) (v w) < ε/2)
  rw [Complex.ofReal_re] at he
  have hr : v y = ((v y).re:ℂ) := by
    refine Complex.ext ?_ ?_
    · rfl
    exact (Complex.nonneg_iff.mp (hp y)).2.symm
  rw [hr,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
  constructor <;> linarith [hl y hn]

theorem Tracks.spatial (h : Tracks P ω)
    (hl : Tendsto (corr ω 0) cofinite (𝓝 (condensate ω:ℂ)))
    (hp : ∀ x, 0 ≠ x → condensate ω ≤ (corr ω 0 x).re) (hε : 0 < ε) :
    ∃ F : Finset Cell, ∀ᶠ L in atTop, ∀ m, P L m → Homogeneous m →
      (∀ x, 0 ≤ boxPair m x) → ∀ g : Site L → Site L → ℂ,
      (∀ x y, g x y = boxPair m (y-x)) → SpatialAt L g (condensate ω) ε F := by
  obtain ⟨F,hF⟩ := h.outside hl (half_pos hε)
  refine ⟨F,?_⟩
  filter_upwards [hF,h.lower hl hp hε,room F (condensate ω) hε] with L ho hb hh m hm hi hn g he
  have hz (y : Site L) : g 0 y = boxPair m y := by rw [he,sub_zero]
  have hs (x y : Site L) : g x y = g 0 (y-x) := by rw [hz,he]
  obtain ⟨y,hy,hd,hu⟩ := row_minimum hε hn (hb _ hm) hh.1 (ho _ hm)
  refine ⟨fun x z => ⟨hs x z,?_⟩,fun x z hx => ?_,
    ⟨0,y,hy,by rwa [hz],fun a b hab => ?_⟩,orthogonal_control hs (M:=condensate ω) ?_⟩
  · rw [he]
    exact ⟨(Complex.nonneg_iff.mp (hn _)).2.symm,(Complex.nonneg_iff.mp (hn _)).1⟩
  · rw [he]
    exact (ho m hm _ hx).trans (half_lt_self hε)
  · rw [hz,he]
    exact hu _ (fun hh => hab (sub_eq_zero.mp hh.symm).symm)
  simp only [hz]
  exact small_row hε (boxPair_bound hi) hh.2 (ho m hm)

theorem cold_spatial (ht : 0 < t) (hμ : μ ∈ band t) (h : Minimizes t μ ω)
    (hu : Tendsto u atTop (𝓝 μ)) (hε : 0 < ε) :
    ∃ F : Finset Cell, ∀ᶠ L in atTop, ∀ ψ, Ground t (u L) L ψ →
      SpatialAt L (fun x y => ev ψ (hop x y)) (condensate ω) ε F := by
  obtain ⟨η,hη,hs⟩ := symmetric_exists t μ
  rw [(neutral_agreement ht hμ).condensate_eq h hη]
  obtain ⟨F,hF⟩ := Tracks.spatial (track_cold ht hμ hη hs hu) (hη.long_range ht hμ)
    (fun x hx => cold_floor hη ht hμ hx) hε
  refine ⟨F,?_⟩
  filter_upwards [hF] with L hL ψ hg
  have hi : UniformWave ψ := hg.invariant ht
  refine hL _ ⟨ψ,hg,rfl⟩ (blocks_uniform hg.1 hi) (fun x => ?_) _ (fun x y => ?_)
  · rw [blocks_pair]
    exact block_positive hg ht _ _
  rw [blocks_pair,← hi.hop_ev x,add_sub_cancel]

theorem hot_matrix (hq : admissible (Site L) q) (t T μ : ℝ) (x y : Site L) :
    hotMatrix L (periodic (torusState t T μ L q)) x y =
    boxPair (torusState t T μ L q) (y-x) := by
  have hh := hom hq t T μ
  rw [← hh.pair x,add_sub_cancel,← hop_word,hh.rep.word]
  simp [hotMatrix,corr,periodic,project]

theorem hot_spatial (hT : 0 < T) (ht : T ≤ t) (hs : ThermalSeq t T μ Q (hotState t T ν))
    (hv : Tendsto (fun L => value t T ν (torusState t T μ L (Q L))) atTop (𝓝 (hotPressure t T ν)))
    (hε : 0 < ε) :
    ∃ F : Finset Cell, ∀ᶠ L in atTop,
      SpatialAt L (hotMatrix L (sequence t T μ Q L)) (condensate (hotState t T ν)) ε F := by
  obtain ⟨F,hF⟩ := Tracks.spatial (P:=fun L m => m = torusState t T μ L (Q L))
    (track_hot hT ht hs hv) (long_range hT ht ν)
    (fun _ hx => hot_floor hT ht ν hx) hε
  refine ⟨F,?_⟩
  filter_upwards [hF] with L hL
  exact hL _ rfl (hom (hs.1 L) _ _ _) (positive_pair (div_nonneg (hT.le.trans ht) hT.le)
    (hs.1 L) μ) _ (hot_matrix (hs.1 L) t T μ)

end CubicXY.Heat
