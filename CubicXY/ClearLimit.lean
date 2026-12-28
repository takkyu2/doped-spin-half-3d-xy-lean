module

public import CubicXY.ClearLine

/-! Uniform positive stiffness from the Bessel estimate and the condensate. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

variable {L : ℕ} {ψ : Wave (Site L)} {t μ : ℝ} {ω : State} {u : ℕ → ℝ}

theorem UniformWave.singular_error (hi : UniformWave ψ) (x : Site L) :
    ‖cBox ψ x - seriesBox (background ψ) x - (peakMass ψ:ℂ)‖ ≤
      (Grid.cornerCorr ψ 0).re - peakMass ψ := by
  let g (p : Site L) := if p = 0 then occP ψ 0 else 0
  have he : cBox ψ x - seriesBox (background ψ) x = seriesBox (Grid.singular ψ) x := by
    rw [hi.occ_inv,seriesBox,seriesBox,← mul_sub,← Finset.sum_sub_distrib]
    apply congrArg ((volume L:ℂ)⁻¹ * ·)
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : weightP p = 0 <;> simp [Grid.singular,background,hp]
  have hg : seriesBox g x = (peakMass ψ:ℂ) := by
    simp [seriesBox,g,peakMass,div_eq_inv_mul,apply_ite Complex.ofReal,mul_ite]
  have hl (p : Site L) : g p ≤ Grid.singular ψ p := by
    by_cases hp : p = 0
    · simp [g,hp,Grid.origin_singular]
    simpa [g,hp] using Grid.singular_nonneg ψ p
  rw [he,← hg]
  refine (seriesBox_error _ _ hl x).trans_eq ?_
  simp [Grid.corner_zero,g,Finset.sum_sub_distrib,mul_sub,peakMass,div_eq_inv_mul]

theorem clear_bessel {b M C : ℝ} (hi : UniformWave ψ) (hb : 0 < b) (hm : 6*b ≤ M)
    (hc : 0 ≤ C) (hC : C^2/b^2 + 1 < (L+4:ℝ)^2)
    (hp : |peakMass ψ - M| < b) (hs : ‖Grid.cornerCorr ψ 0 - (M:ℂ)‖ < b)
    (ht : ∑ p, (background ψ p - clipped ψ C p) ≤ b * volume L) (k : Axis) :
    Clear ψ k b := by
  apply clear_of_background hb hC _ (clipped_bessel ψ hc)
  intro x _ hx
  have he := (seriesBox_error (background ψ) (clipped ψ C) (fun _ => min_le_right _ _) x).trans
    ((mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (volume_pos L).le)).trans_eq
      (show _ = b by rw [mul_comm b,inv_mul_cancel_left₀ (volume_pos L).ne']))
  have ha := (Complex.abs_re_le_norm _).trans (hi.singular_error x)
  have hd := (Complex.abs_re_le_norm _).trans he
  have hf := Complex.abs_re_le_norm (seriesBox (clipped ψ C) x)
  have hg := (Complex.abs_re_le_norm _).trans_lt hs
  simp only [Complex.sub_re,Complex.ofReal_re,abs_lt,abs_le] at ha hd hg hf hp
  unfold point at hx
  linarith only [ha,hd,hg,hf,hp,hx,hm]

theorem Minimizes.clear_low (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t)
    (hu : Tendsto u atTop (𝓝 μ)) :
    ∀ᶠ L in atTop, ∀ φ, Ground t (u L) L φ → (∃ m, HasCount m φ) →
      rho (inBox L φ) ≤ 1/2 → ∀ k, Clear φ k (condensate ω / 6) := by
  let b := condensate ω/6
  have hb : 0 < b := div_pos (h.ordered ht hμ) (by norm_num)
  obtain ⟨C,hC,hc⟩ := clip_fields ht hb
  have hl : ∀ᶠ L : ℕ in atTop, C^2/b^2 + 1 < (L+4:ℝ)^2 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (C^2/b^2+1))]
      with L hL
    nlinarith [show 0 ≤ (L:ℝ) by positivity]
  filter_upwards [hl,Grid.low_atom_limit ht hμ h hu hb,Grid.corner_limit ht hμ h hu 0 hb,
    hu.eventually (isOpen_Ioo.mem_nhds hμ)] with L hL ha hs hband φ hg hn hr k
  exact clear_bessel (hg.invariant ht) hb (by unfold b; linarith : 6*b ≤ condensate ω)
    hC.le hL (ha φ hg hn hr) (hs φ hg hn hr) (hc _ hband L φ hg hn hr) k

theorem Minimizes.clear (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t)
    (hu : Tendsto u atTop (𝓝 μ)) :
    ∀ᶠ L in atTop, ∀ φ, Ground t (u L) L φ → (∃ m, HasCount m φ) →
      ∀ k, Clear φ k (condensate ω/6) := by
  filter_upwards [h.clear_low ht hμ hu,h.holes.clear_low ht (neg_mem_band hμ) hu.neg]
    with L hl hh φ hg hn k
  rcases le_total (rho (inBox L φ)) (1/2) with hr|hr
  · exact hl φ hg hn hr k
  have he : rho (inBox L (holeWave φ)) ≤ 1/2 := by rw [hole_density hg.1]; linarith
  obtain ⟨m,hm⟩ := hn
  have hb := hh _ hg.hole ⟨_,hm.hole⟩ he k
  rw [h.hole_condensate ht hμ] at hb
  exact clear_holes hg.1 hb

theorem Minimizes.stiff_lower (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t)
    (hu : Tendsto u atTop (𝓝 μ)) :
    ∀ᶠ L in atTop, ∀ k F φ v, StaticProbe t (u L) L k F φ v →
      2*t*(condensate ω/6)^4 ≤ helicity L F := by
  filter_upwards [h.clear ht hμ hu] with L hc k F φ v hs
  obtain ⟨m,hm,_⟩ := hs.count
  exact hs.clear ht (div_pos (h.ordered ht hμ) (by norm_num)) (hc _ hs.ground ⟨m,hm⟩ k)

end CubicXY
