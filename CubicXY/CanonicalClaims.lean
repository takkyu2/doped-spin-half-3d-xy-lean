module

public import CubicXY.Canonical
public import CubicXY.MovingResponse

/-! Canonical local state, condensate and optical limit. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

variable {t μ D E : ℝ} {N : ℕ → ℕ} {L : ℕ} {ψ : Wave (Site L)} {ω : State} {k : Axis}

theorem UniformWave.row_sum (hi : UniformWave ψ) :
    (∑ x, ev ψ (hop 0 x)) / (volume L:ℂ) = (finiteOrder L ψ : ℂ) := by
  have he : ∑ x, cBox ψ x = (occP ψ 0:ℂ) := by
    simp only [hi.occ_inv,← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,← map_sum,sum_tone]
    simp [apply_ite (starRingEnd ℂ),ite_mul,volume_ne L]
  change (∑ x, cBox ψ x) / _ = _
  rw [he,hi.order_eq,peakMass,Complex.ofReal_div]

theorem DensitySeq.can (h : DensitySeq N (filling t μ)) (ht : 0 < t) (L : ℕ) :
    ∃ ψ, Canonical t L (N L) ψ := canonical_exists ht L _ (h.1 L)

theorem DensitySeq.local (hN : DensitySeq N (filling t μ)) (ht : 0 < t) (hμ : μ ∈ band t)
    (h : Minimizes t μ ω) (hs : Symmetric ω) (w : Word Cell) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ ψ, Canonical t L (N L) ψ → dist (inBox L ψ w) (ω w) < ε := by
  by_cases hw : charge w = 0
  · obtain ⟨u,hu,hn⟩ := supporting_fields ht hμ hN
    filter_upwards [moving_neutral ht hμ h hu w hw ε hε] with L hL φ hf
    exact hL _ (hf.ground (hn L))
  refine Eventually.of_forall fun L φ hf => ?_
  rw [inBox,hf.1.count.neutral _ (by rw [diff_relabel]; exact hw),hs w hw,dist_self]
  exact hε

theorem DensitySeq.order (hN : DensitySeq N (filling t μ)) (ht : 0 < t) (hμ : μ ∈ band t)
    (h : Minimizes t μ ω) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ ψ, Canonical t L (N L) ψ → |finiteOrder L ψ - condensate ω| < ε := by
  obtain ⟨u,hu,hn⟩ := supporting_fields ht hμ hN
  filter_upwards [h.order_along hu ht hμ ε hε] with L hL φ hf
  exact hL _ (hf.ground (hn L))

theorem Optical.fixed (ho : Optical t μ k D) (ht : 0 < t) (hμ : μ ∈ band t)
    (hN : DensitySeq N (filling t μ)) : FixedOptical t N k D := by
  obtain ⟨u,hu,hn⟩ := supporting_fields ht hμ hN
  obtain ⟨f,hf,hd⟩ := ho
  refine ⟨f,?_,hd⟩
  intro ν hν ε hε
  have h := chosen_min t μ
  obtain ⟨P,hp⟩ := common_exists ht hμ hν
  choose ψ hg using exists_ground t μ
  have he := tendsto_nhds_unique (BoxResponse.tendsto (hf ν hν) hg)
    ((hp.kubo_limit ht hμ hν h k).tendsto hg)
  rw [he]
  filter_upwards [hp.moving_kubo ht hμ hν h hu k ε hε] with L hL φ hf
  rw [← hf.1.count.kubo_bare hf.2.1 t (u L) k hν]
  exact hL _ (hf.ground (hn L))

theorem FixedOptical.unique (h : FixedOptical t N k D) (e : FixedOptical t N k E)
    (ht : 0 < t) (hn : ∀ L, N L ≤ Fintype.card (Site L)) : D = E := by
  obtain ⟨f,hf,hd⟩ := h
  obtain ⟨g,hg,he⟩ := e
  choose ψ hψ using fun L => canonical_exists ht L _ (hn L)
  have hfg : f =ᶠ[𝓝[>] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with ν hν
    have htend (x : ℝ) (hx : ∀ ε, 0 < ε →
        ∀ᶠ L in atTop, ∀ v, Canonical t L (N L) v → |kubo t 0 k ν L v - x| < ε) :
        Tendsto (fun L => kubo t 0 k ν L (ψ L)) atTop (𝓝 x) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hx ε hε] with L hL
      rw [Real.dist_eq]
      exact hL _ (hψ L)
    exact tendsto_nhds_unique (htend _ (hf ν hν)) (htend _ (hg ν hν))
  exact tendsto_nhds_unique (hd.congr' hfg) he

end CubicXY
