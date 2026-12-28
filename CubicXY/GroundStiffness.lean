module

public import CubicXY.ClearLimit
public import CubicXY.CanonicalClaims

/-! Positive periodic stiffness and the upper comparison, volume before frequency. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

variable {t μ D : ℝ} {ω : State} {k : Axis} {u : ℕ → ℝ} {N : ℕ → ℕ}

theorem squeeze_stiffness (F : ℕ → ℝ → ℝ) (K : ℝ → ℕ → ℝ) (f : ℝ → ℝ) {c : ℝ}
    (hF : ∀ L, TwistRegular L (F L))
    (hk : ∀ ν, 0 < ν → Tendsto (K ν) atTop (𝓝 (f ν))) (hd : Tendsto f (𝓝[>] 0) (𝓝 D))
    (he : ∀ ν, 0 < ν → ∀ L, helicity L (F L) ≤ K ν L) (hc : 0 < c)
    (hl : ∀ᶠ L in atTop, c ≤ helicity L (F L)) :
    Stiffness F D ∧ c ≤ liminf (fun L => helicity L (F L)) atTop := by
  let Y (L) := helicity L (F L)
  have hm : IsBoundedUnder (· ≥ ·) atTop Y := isBoundedUnder_of_eventually_ge hl
  have ha : IsBoundedUnder (· ≤ ·) atTop Y := by
    obtain ⟨C,hC⟩ := (hk 1 one_pos).isBoundedUnder_le
    exact isBoundedUnder_of_eventually_le (a:=C)
      ((show ∀ᶠ L in atTop, K 1 L ≤ C from hC).mono fun L h => (he 1 one_pos L).trans h)
  have hl' := le_liminf_of_le ha.isCoboundedUnder_ge hl
  refine ⟨⟨hF,hc.trans_le hl',liminf_le_limsup ha hm,?_⟩,hl'⟩
  apply ge_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin] with ν hν
  rw [← (hk ν hν).limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall (he ν hν)) hm.isCoboundedUnder_le
    (hk ν hν).isBoundedUnder_le

theorem Optical.moving (ho : Optical t μ k D) (ht : 0 < t) (hμ : μ ∈ band t)
    (hu : Tendsto u atTop (𝓝 μ)) {v : ∀ L, Wave (Site L)} (hg : ∀ L, Ground t (u L) L (v L)) :
    ∃ f : ℝ → ℝ, (∀ ν, 0 < ν → Tendsto (fun L => kubo t (u L) k ν L (v L)) atTop (𝓝 (f ν))) ∧
      Tendsto f (𝓝[>] 0) (𝓝 D) := by
  obtain ⟨f,hf,hd⟩ := ho
  refine ⟨f,?_,hd⟩
  intro ν hν
  obtain ⟨P,hp⟩ := common_exists ht hμ hν
  choose ψ hψ using exists_ground t μ
  have h := chosen_min t μ
  have he := tendsto_nhds_unique (BoxResponse.tendsto (hf ν hν) hψ)
    ((hp.kubo_limit ht hμ hν h k).tendsto hψ)
  rw [he]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hp.moving_kubo ht hμ hν h hu k ε hε] with L hL
  rw [Real.dist_eq]
  exact hL _ (hg L)

theorem Optical.stiff (ho : Optical t μ k D) (ht : 0 < t) (hμ : μ ∈ band t)
    (h : Minimizes t μ ω) (hu : Tendsto u atTop (𝓝 μ)) (F : ℕ → ℝ → ℝ)
    (hw : ∀ L, ∃ ψ v, StaticProbe t (u L) L k (F L) ψ v) :
    Stiffness F D ∧ 2*t*(condensate ω/6)^4 ≤ liminf (fun L => helicity L (F L)) atTop := by
  choose ψ v hp using hw
  obtain ⟨f,hf,hd⟩ := ho.moving ht hμ hu (fun L => (hp L).ground)
  have hm := h.ordered ht hμ
  refine squeeze_stiffness F (fun ν L => kubo t (u L) k ν L (ψ L)) f
    (fun L => (hp L).regular) hf hd (fun _ hν L => (hp L).kubo hν) (by positivity) ?_
  filter_upwards [h.stiff_lower ht hμ hu] with L hL
  exact hL _ _ _ _ (hp L)

theorem Optical.grand_stiff (ho : Optical t μ k D) (ht : 0 < t) (hμ : μ ∈ band t)
    (h : Minimizes t μ ω) :
    Stiffness (fun L => groundFree t μ L none k) D ∧
      2*t*(condensate ω/6)^4 ≤ liminf (fun L => helicity L (groundFree t μ L none k)) atTop :=
  ho.stiff ht hμ h (u:=fun _ => μ) tendsto_const_nhds _ (fun L => full_probe ht μ L k)

theorem Optical.canonical_stiff (ho : Optical t μ k D) (ht : 0 < t) (hμ : μ ∈ band t)
    (h : Minimizes t μ ω) (hN : DensitySeq N (filling t μ)) :
    Stiffness (fun L => groundFree t 0 L (some (N L)) k) D ∧
      2*t*(condensate ω/6)^4 ≤
        liminf (fun L => helicity L (groundFree t 0 L (some (N L)) k)) atTop := by
  obtain ⟨u,hu,hn⟩ := supporting_fields ht hμ hN
  refine ho.stiff ht hμ h hu _ ?_
  intro L
  obtain ⟨ψ,hc⟩ := hN.can ht L
  exact ⟨ψ,(hc.ground (hn L)).static ht hc.1 k 0⟩

end CubicXY
