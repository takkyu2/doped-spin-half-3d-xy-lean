module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import CubicXY.Total

/- Adapted from takkyu2/square-xy-bec-lean (XY/Condensation.lean). -/

/-!
# Nonzero Fourier modes and the pointwise limit of the one-body kernel
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

section Clip

variable {L : ℕ} {t μ : ℝ} {ψ : Wave (Site L)} {m : ℤ}

def peakMass (ψ : Wave (Site L)) := occP ψ 0 / volume L
def background (ψ : Wave (Site L)) (p : Site L) := if weightP p = 0 then 0 else occP ψ p
def clipped (ψ : Wave (Site L)) (C : ℝ) (p : Site L) := min C (background ψ p)

theorem background_nonneg (ψ : Wave (Site L)) (p) : 0 ≤ background ψ p := by
  unfold background
  split
  · exact le_rfl
  exact occ_nonneg _ _

theorem Ground.peak_range (hg : Ground t μ L ψ) (ht : 0 < t) :
    peakMass ψ ∈ Set.Icc 0 1 := by
  have hh := Finset.single_le_sum (f := occP ψ) (fun _ _ => occ_nonneg _ _) (Finset.mem_univ 0)
  rw [UniformWave.occ_sum (hg.invariant ht)] at hh
  refine ⟨div_nonneg (occ_nonneg _ _) (volume_pos _).le,?_⟩
  exact (div_le_one (volume_pos L)).mpr (hh.trans
    (mul_le_of_le_one_right (volume_pos _).le (hg.rho_box ht).2))

theorem Ground.total_cost (hg : Ground t μ L ψ) (ht : 0 < t) (hn : HasCount m ψ) (hr : rho (inBox L ψ) ≤ 1/2) :
    ∑ p, bubble t μ ψ p ≤ volume L / 2 :=
  (hg.bubble_sum ht hn).trans (by
    have he := mul_le_mul_of_nonneg_left ((hg.G_le_box ht).trans hr) (volume_pos L).le
    linarith [volume_pos L])

theorem Ground.tail_point (hg : Ground t μ L ψ) (ht : 0 < t) (hμ : μ ∈ band t)
    (hn : HasCount m ψ) (hr : rho (inBox L ψ) ≤ 1/2)
    {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (p : Site L) :
    background ψ p - clipped ψ (R/s) p ≤
      (2*R) * singularPart s p + 24 / R^2 * bubble t μ ψ p := by
  have h₁ := mul_nonneg (by positivity : 0 ≤ 2*R) (singularPart_nonneg s p)
  have h₂ := mul_nonneg (by positivity : 0 ≤ 24/R^2) (hg.bubble_nonneg ht.le p)
  rw [clipped]
  by_cases h : background ψ p ≤ R/s
  · rw [min_eq_right h,sub_self]; exact add_nonneg h₁ h₂
  rw [min_eq_left (le_of_not_ge h)]
  have hp : weightP p ≠ 0 := by
    intro he
    exact h (by rw [background,ite_eq_left he]; positivity)
  rw [background,ite_eq_right hp] at h ⊢
  apply le_trans (sub_le_self _ (div_pos hR hs).le)
  rcases _root_.le_total R (Real.sqrt (weightP p) * occP ψ p) with hl | hl
  · apply le_add_of_nonneg_of_le h₁
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hR)]
    refine le_trans ?_ (hg.cube ht hμ hn hr p)
    have he := pow_le_pow_left₀ hR.le hl 2
    rw [mul_pow,Real.sq_sqrt (weightP_nonneg _)] at he
    linarith only [mul_le_mul_of_nonneg_left he (occ_nonneg ψ p)]
  apply le_add_of_le_of_nonneg _ h₂
  have hw : Real.sqrt (weightP p) ≤ s := by
    by_contra! he
    have hm := mul_le_mul_of_nonneg_right he.le (occ_nonneg ψ p)
    exact h ((le_div_iff₀ hs).mpr (by linarith))
  have hu : 0 < weightP p := lt_of_le_of_ne (weightP_nonneg p) hp.symm
  have hq : Real.sqrt (weightP p) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [Grid.weight_eq p,(Grid.spread_mem p).1]⟩
  rw [singularPart,ite_eq_left hw,← div_eq_mul_inv,le_div_iff₀ hu]
  have he := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (weightP p))
  rw [← mul_assoc,← sq,Real.sq_sqrt hu.le] at he
  linarith [mul_le_mul_of_nonneg_right hq hR.le]

theorem clip_fields (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ ∈ band t, ∀ L (ψ : Wave (Site L)), Ground t μ L ψ →
      (∃ m, HasCount m ψ) → rho (inBox L ψ) ≤ 1/2 →
      ∑ p, (background ψ p - clipped ψ C p) ≤ ε * volume L := by
  let R := 1 + 24/ε
  let s := ε/(6144*R)
  have hR : 0 < R := by unfold R; positivity
  have hs : 0 < s := by unfold s; positivity
  have ha : (2*R)*1536*s = ε/2 := by unfold s; field_simp; ring
  have hb : 24/R^2 ≤ ε := by
    have he : 24/ε ≤ R := by unfold R; linarith
    have hh : 1 ≤ R := le_add_of_nonneg_right (by positivity)
    rw [div_le_iff₀ (sq_pos_of_pos hR)]
    have hk : R ≤ R^2 := by nlinarith
    linarith only [(div_le_iff₀ hε).mp he,mul_le_mul_of_nonneg_left hk hε.le]
  refine ⟨R/s,div_pos hR hs,?_⟩
  rintro μ hμ L ψ hg ⟨m,hn⟩ hr
  refine (Finset.sum_le_sum fun p _ => hg.tail_point ht hμ hn hr hs hR p).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hv := volume_pos L
  have he := mul_le_mul_of_nonneg_left (singularPart_sum hs.le L) (by positivity : 0 ≤ 2*R)
  have hf := mul_le_mul_of_nonneg_left (hg.total_cost ht hn hr) (by positivity : 0 ≤ 24/R^2)
  linarith only [he,hf,congrArg (· * volume L) ha,mul_le_mul_of_nonneg_right hb hv.le]

theorem clip_uniform (ht : 0 < t) (hμ : μ ∈ band t) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L (ψ : Wave (Site L)), Ground t μ L ψ →
      (∃ m, HasCount m ψ) → rho (inBox L ψ) ≤ 1/2 →
      ∑ p, (background ψ p - clipped ψ C p) ≤ ε * volume L := by
  obtain ⟨C,hc,h⟩ := clip_fields ht hε
  exact ⟨C,hc,h μ hμ⟩

end Clip

section Bessel

variable {L : ℕ} {ψ : Wave (Site L)}

def seriesBox (f : Site L → ℝ) (x : Site L) :=
  (volume L : ℂ)⁻¹ * ∑ p, conj (tone p x) * (f p:ℂ)

theorem seriesBox_sum (f : Site L → ℝ) :
    ∑ x, ‖seriesBox f x‖^2 = (volume L)⁻¹ * ∑ p, (f p)^2 := by
  have hx (p) :
      ∑ x, tone p x * seriesBox f x = f p := by
    simp only [seriesBox,Finset.mul_sum]
    rw [Finset.sum_comm]
    have he (q : Site L) :
        ∑ x, tone p x * ((volume L:ℂ)⁻¹ * (conj (tone q x) * (f q:ℂ))) =
          (volume L:ℂ)⁻¹ * (∑ x, conj (tone q x)*tone p x) * (f q:ℂ) := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp [he,sum_conj_tone,ite_mul,mul_ite,volume_ne L]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.conj_mul']
  have he (x : Site L) :
      conj (seriesBox f x) * seriesBox f x =
      ∑ p, (volume L:ℂ)⁻¹ * (f p:ℂ) * (tone p x * seriesBox f x) := by
    conv_lhs => arg 1; rw [seriesBox,map_mul,map_inv₀,Complex.conj_ofReal,map_sum]
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
    ring
  simp only [he]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,hx,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_sum,sq,mul_assoc]

theorem seriesBox_error (f g : Site L → ℝ) (h : ∀ p, g p ≤ f p) (x : Site L) :
    ‖seriesBox f x - seriesBox g x‖ ≤ (volume L)⁻¹ * ∑ p, (f p - g p) := by
  have hv := volume_pos L
  rw [seriesBox,seriesBox,← mul_sub,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg hv.le,← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun p _ => le_of_eq ?_)) (by positivity)
  rw [← mul_sub,norm_mul,Complex.norm_conj,norm_tone,one_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (h p))]

theorem UniformWave.off_peak (hi : UniformWave ψ) (ho : Odd (L+4)) (x : Site L) :
    cBox ψ x - (peakMass ψ:ℂ) = seriesBox (background ψ) x := by
  have he (p : Site L) :
      conj (tone p x) * (background ψ p : ℂ) =
      conj (tone p x) * (occP ψ p:ℂ) - if p=0 then (occP ψ 0:ℂ) else 0 := by
    by_cases hp : p=0
    · simp [background,hp,weightP,sinP]
    simp [background,hp,(weightP_pos ho hp).ne']
  rw [hi.occ_inv,seriesBox]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,peakMass,Complex.ofReal_inv,Complex.ofReal_mul,mul_sub,div_eq_inv_mul]

theorem clipped_bessel (ψ : Wave (Site L)) {C : ℝ} (hc : 0 ≤ C) :
    ∑ x, ‖seriesBox (clipped ψ C) x‖^2 ≤ C^2 := by
  rw [seriesBox_sum]
  have he (p) : clipped ψ C p ^ 2 ≤ C^2 :=
    pow_le_pow_left₀ (le_min hc (background_nonneg _ _)) (min_le_left _ _) _
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => he p)
    (inv_nonneg.mpr (volume_pos L).le)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (volume_pos _).ne' _

end Bessel

section Boxes

/-- The odd side and the choice of a number sector are used for estimates
only. The local limit below agrees with every minimizing state on neutral words. -/
structure Boxes (t μ : ℝ) where
  size : ℕ → ℕ
  vec : ∀ n, Wave (Site (size n))
  large : Tendsto size atTop atTop
  odd : ∀ n, Odd (size n + 4)
  ground : ∀ n, Ground t μ (size n) (vec n)
  fixed : ∀ n, ∃ m, HasCount m (vec n)
  low : ∀ n, rho (inBox (size n) (vec n)) ≤ 1/2

variable {t μ : ℝ} {ω : State}

theorem boxes_exist (ht : 0 < t) (hm : μ ≤ 0) : Nonempty (Boxes t μ) := by
  choose ψ m hg hn hr using sector_ground_low ht hm
  refine ⟨⟨fun n => 2*n+1,fun n => ψ (2*n+1),?_,fun n => ⟨n+2,by omega⟩,
    fun n => hg _,fun n => ⟨_,hn _⟩,fun n => hr _⟩⟩
  exact tendsto_atTop_mono (f := id) (fun n => by change n ≤ 2*n+1; omega) tendsto_id

def Boxes.along (b : Boxes t μ) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) : Boxes t μ where
  size n := b.size (u n)
  vec n := b.vec (u n)
  large := b.large.comp hu
  odd n := b.odd (u n)
  ground n := b.ground (u n)
  fixed n := b.fixed (u n)
  low n := b.low (u n)

def Boxes.state (b : Boxes t μ) (n) := inBox (b.size n) (b.vec n)
def Boxes.atom (b : Boxes t μ) (n) := peakMass (b.vec n)

theorem Boxes.neutral_limit (b : Boxes t μ) (ht : 0 < t) (hμ : μ ∈ band t)
    (h : Minimizes t μ ω) (w : Word Cell) (hw : charge w = 0) :
    Tendsto (fun n => b.state n w) atTop (𝓝 (ω w)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [b.large.eventually (box_neutral ht (neutral_agreement ht hμ) h w hw ε hε)]
    with n hn
  exact hn _ (b.ground n)

theorem Boxes.pair_limit (b : Boxes t μ) (ht : 0 < t) (hμ : μ ∈ band t)
    (h : Minimizes t μ ω) (x : Cell) :
    Tendsto (fun n => corr (b.state n) 0 x) atTop (𝓝 (corr ω 0 x)) :=
  b.neutral_limit ht hμ h _ rfl

theorem Boxes.rho_limit (b : Boxes t μ) (ht : 0 < t) (hμ : μ ∈ band t)
    (h : Minimizes t μ ω) :
    Tendsto (fun n => rho (b.state n)) atTop (𝓝 (rho ω)) :=
  re_limit (b.pair_limit ht hμ h 0)

theorem Boxes.G_limit (b : Boxes t μ) (ht : 0 < t) (hμ : μ ∈ band t)
    (h : Minimizes t μ ω) :
    Tendsto (fun n => G (b.state n)) atTop (𝓝 (G ω)) :=
  re_limit (b.pair_limit ht hμ h (step 0))

theorem Boxes.z_limit (b : Boxes t μ) (ht : 0 < t) (hμ : μ ∈ band t)
    (h : Minimizes t μ ω) :
    Tendsto (fun n => longitudinal (b.state n) (step 0)) atTop
      (𝓝 (longitudinal ω (step 0))) :=
  (tendsto_const_nhds.sub ((b.rho_limit ht hμ h).const_mul (4:ℝ))).add
    ((re_limit (b.neutral_limit ht hμ h
      [(0,true),(0,false),(step 0,true),(step 0,false)] rfl)).const_mul (4:ℝ))

theorem Boxes.approximation (b : Boxes t μ) (ht : 0 < t) (hμ : μ ∈ band t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ∃ f : Site (b.size n) → ℂ, (∑ x, ‖f x‖^2 ≤ C^2) ∧
      ∀ x : Cell, ‖corr (b.state n) 0 x - (b.atom n:ℂ) - f (project (b.size n) x)‖ ≤ ε := by
  obtain ⟨C,hc,he⟩ := clip_uniform ht hμ hε
  refine ⟨C,hc,fun n => ⟨_,clipped_bessel (b.vec n) hc.le,?_⟩⟩
  intro x
  have hi : UniformWave (b.vec n) := (b.ground n).invariant ht
  rw [state,atom,← cBox_project,hi.off_peak (b.odd n)]
  refine (seriesBox_error _ _ (fun p => min_le_right C (background (b.vec n) p)) _).trans ?_
  have hv := volume_pos (b.size n)
  exact (mul_le_mul_of_nonneg_left (he _ _ (b.ground n) (b.fixed n) (b.low n))
    (inv_nonneg.mpr hv.le)).trans_eq (by rw [mul_comm ε,inv_mul_cancel_left₀ hv.ne'])

end Boxes

section Decay

variable {t μ c : ℝ} {ω : State}

theorem Boxes.decay (b : Boxes t μ) (ht : 0 < t) (hμ : μ ∈ band t) (h : Minimizes t μ ω)
    (ha : Tendsto b.atom atTop (𝓝 c)) : Tendsto (corr ω 0) cofinite (𝓝 (c:ℂ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  change {x : Cell | ¬dist (corr ω 0 x) (c:ℂ) < ε}.Finite
  by_contra hf
  obtain ⟨C,_,hC⟩ := b.approximation ht hμ (by positivity : 0 < ε/4)
  obtain ⟨N,hN⟩ := exists_nat_gt (C^2 / (ε/4)^2)
  obtain ⟨F,hF,hcard⟩ := Set.Infinite.exists_subset_card_eq hf N
  have hl : ∀ᶠ n in atTop, ∀ x : F,
      ε/2 < ‖corr (b.state n) 0 x.val - (b.atom n:ℂ)‖ := by
    apply eventually_all.mpr
    intro x
    have hs : ε ≤ ‖corr ω 0 x.val - (c:ℂ)‖ := by
      rw [← dist_eq_norm]
      exact le_of_not_gt (hF x.property)
    have hlim := ((b.pair_limit ht hμ h x.val).sub
      (Complex.continuous_ofReal.continuousAt.tendsto.comp ha)).norm
    exact hlim.eventually (lt_mem_nhds ((half_lt_self hε).trans_le hs))
  obtain ⟨n,hn,hj⟩ := (hl.and (b.large.eventually
    (project_eventually_injective (inPatch F)))).exists
  obtain ⟨f,hf',he⟩ := hC n
  let j : F ↪ Site (b.size n) := ⟨_,hj⟩
  have hb (x : F) : (ε/4)^2 ≤ ‖f (j x)‖^2 := by
    apply pow_le_pow_left₀ (by positivity)
    have hs := norm_sub_norm_le (corr (b.state n) 0 x.val - (b.atom n:ℂ)) (f (j x))
    change _ ≤ ‖corr (b.state n) 0 x.val - (b.atom n:ℂ) - f (j x)‖ at hs
    have hv : ‖corr (b.state n) 0 x.val - (b.atom n:ℂ) - f (j x)‖ ≤ ε/4 := he _
    linarith only [hs,hv,hn x]
  have hs : ∑ x ∈ Finset.univ.map j, ‖f x‖^2 ≤ C^2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)).trans hf'
  rw [Finset.sum_map] at hs
  have ht' := (Finset.sum_le_sum (fun x _ => hb x)).trans hs
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,hcard,nsmul_eq_mul] at ht'
  exact (not_lt.mpr ht') ((div_lt_iff₀ (by positivity)).mp hN)

theorem sample_converges {f : Cell → ℂ} {z : ℂ} (h : Tendsto f cofinite (𝓝 z)) :
    Tendsto (fun L => sample L f) atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let g (x : Cell) := if ‖f x - z‖ < ε/2 then 0 else f x - z
  have hg : ∀ᶠ x in cofinite, g x = 0 := by
    filter_upwards [Metric.tendsto_nhds.mp h (ε/2) (half_pos hε)] with x hx
    rw [dist_eq_norm] at hx
    exact ite_eq_left hx
  filter_upwards [Metric.tendsto_nhds.mp (sample_finite hg) _ (half_pos hε)] with L hL
  rw [dist_zero_right] at hL
  have hk : ‖sample L (fun x => (f x-z) - g x)‖ ≤ ε/2 := by
    refine (norm_sample _ _).trans ?_
    conv_rhs => rw [← sample_const L (ε/2)]
    apply sample_le
    intro x
    unfold g
    split
    · rename_i he; rw [sub_zero]; exact he.le
    rw [sub_self,norm_zero]; exact (half_pos hε).le
  rw [sample_sub,sample_sub,sample_const] at hk
  rw [dist_eq_norm]
  linarith only [norm_sub_norm_le (sample L f - z) (sample L g),hk,hL]

theorem Minimizes.identify (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t)
    (hc : Tendsto (corr ω 0) cofinite (𝓝 (c:ℂ))) : c = condensate ω := by
  obtain ⟨η,hη⟩ := extreme_exists t μ
  have ha := neutral_agreement ht hμ
  rw [ha.corr_eq h hη.1] at hc
  have he := re_limit (sample_converges hc)
  simp only [sample_re,← step_window hη.1.1,Complex.ofReal_re] at he
  rw [ha.condensate_eq h hη.1,hη.condensed]
  exact tendsto_nhds_unique he hη.window_limit

end Decay

section ODLRO

variable {t μ : ℝ} {ω : State}

theorem neg_mem_band (hμ : μ ∈ band t) : -μ ∈ band t :=
  ⟨by linarith [hμ.2],by linarith [hμ.1]⟩

theorem Boxes.atom_limit (b : Boxes t μ) (ht : 0 < t) (hμ : μ ∈ band t) (h : Minimizes t μ ω) :
    Tendsto b.atom atTop (𝓝 (condensate ω)) := by
  apply tendsto_of_subseq_tendsto
  intro v hv
  obtain ⟨c,_,u,hu,hc⟩ := isCompact_Icc.tendsto_subseq
    (x := b.atom ∘ v) (fun n => (b.ground (v n)).peak_range ht)
  have hl : Tendsto (b.along (hv.comp hu.tendsto_atTop)).atom atTop (𝓝 c) := hc
  rw [← h.identify ht hμ ((b.along (hv.comp hu.tendsto_atTop)).decay ht hμ h hl)]
  exact ⟨u,hc⟩

theorem Minimizes.low_limit (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) (hm : μ ≤ 0) :
    Tendsto (corr ω 0) cofinite (𝓝 (condensate ω:ℂ)) := by
  obtain ⟨b⟩ := boxes_exist ht hm
  exact b.decay ht hμ h (b.atom_limit ht hμ h)

theorem Minimizes.hole_corr (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t)
    {x : Cell} (hx : 0 ≠ x) : corr (CubicXY.holes ω) 0 x = corr ω 0 x := by
  rw [← h.holes.real ht (neg_mem_band hμ),← h.real ht hμ]
  exact congrArg Complex.ofReal (local_holes_pair h.1.1 hx)

theorem Minimizes.long_range (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) :
    Tendsto (corr ω 0) cofinite (𝓝 (condensate ω:ℂ)) := by
  rcases _root_.le_total μ 0 with hm | hm
  · exact h.low_limit ht hμ hm
  have hc := h.holes.low_limit ht (neg_mem_band hμ) (neg_nonpos.mpr hm)
  have he : corr (CubicXY.holes ω) 0 =ᶠ[cofinite] corr ω 0 := by
    filter_upwards [Finset.eventually_cofinite_notMem ({0} : Finset Cell)] with x hx
    exact h.hole_corr ht hμ (by simpa [ne_comm] using hx)
  have hl := hc.congr' he
  rwa [h.identify ht hμ hl] at hl

theorem Minimizes.hole_condensate (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) :
    condensate (CubicXY.holes ω) = condensate ω := by
  apply h.identify ht hμ
  apply (h.holes.long_range ht (neg_mem_band hμ)).congr'
  filter_upwards [Finset.eventually_cofinite_notMem ({0} : Finset Cell)] with x hx
  exact h.hole_corr ht hμ (by simpa [ne_comm] using hx)

theorem Minimizes.condensate_bounds (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) :
    0 ≤ condensate ω ∧ condensate ω ≤ minority ω := by
  obtain ⟨η,hη⟩ := extreme_exists t μ
  constructor
  · rw [(neutral_agreement ht hμ).condensate_eq h hη.1,hη.condensed]
    exact sq_nonneg _
  have hl := Complex.continuous_re.continuousAt.tendsto.comp (h.long_range ht hμ)
  rw [Complex.ofReal_re] at hl
  apply le_of_tendsto hl
  filter_upwards [Finset.eventually_cofinite_notMem ({0} : Finset Cell)] with x hx
  exact pair_le_minority h.1 (by simpa [ne_comm] using hx)

end ODLRO

end CubicXY
