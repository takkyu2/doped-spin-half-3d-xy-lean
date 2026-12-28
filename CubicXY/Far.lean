module

public import CubicXY.Spread

/-! Identifying the correlation at any escaping point from its spatial average. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {l : ℕ → ℕ} {m : ∀ i, Table (Site (l i))} {z : ∀ i, Site (l i)}
  {ω : State} {w : ℂ} {B : ℕ → ℝ} {M : ℝ}

theorem OptimalBoxes.pair_limit (h : OptimalBoxes l m ω) (x : Cell) :
    Tendsto (fun i => boxPair (m i) (project (l i) x)) atTop (𝓝 (corr ω 0 x)) := by
  refine (tendsto_pi_nhds.mp h.localLimit [(0,true),(x,false)]).congr ?_
  intro i
  exact ((h.uniform i).project x).symm

theorem OptimalBoxes.window (h : OptimalBoxes l m ω) (hz : Escapes l z)
    (hw : Tendsto (fun i => boxPair (m i) (z i)) atTop (𝓝 w))
    (hb : ∀ i, SpectrumAt (m i) (B i)) (hm : Tendsto B atTop (𝓝 M)) (x : Fin n → ℕ) :
    (n:ℝ) * (n * ‖w - (M:ℂ)‖) ≤
      (∑ j, ∑ k, (corr ω 0 (place (x j) - place (x k)) - (M:ℂ))).re := by
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hm
  have hf := tendsto_finsetSum univ fun j _ => tendsto_finsetSum univ fun k _ =>
    (h.spread hz hw (x j) (x k)).sub hc
  have hg := tendsto_finsetSum univ fun j _ => tendsto_finsetSum univ fun k _ =>
    (h.pair_limit (place (x j) - place (x k))).sub hc
  simp only [project_sub] at hg
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hf
  have hd := hf.norm
  simp only [norm_mul,Complex.norm_natCast] at hd
  exact le_of_tendsto_of_tendsto hd (re_limit hg)
    (Eventually.of_forall fun i => (hb i).control (fun j => project (l i) (place (x j))) (z i))

theorem OptimalBoxes.window_bound (h : OptimalBoxes l m ω) (hz : Escapes l z)
    (hw : Tendsto (fun i => boxPair (m i) (z i)) atTop (𝓝 w))
    (hb : ∀ i, SpectrumAt (m i) (B i)) (hm : Tendsto B atTop (𝓝 M))
    (hg : Tendsto (corr ω 0) cofinite (𝓝 (M:ℂ))) (n : ℕ) :
    (n:ℝ) * (n * ‖w - (M:ℂ)‖) ≤ n * (corr ω 0 0 - M).re := by
  have hs := re_limit (tendsto_finsetSum univ fun j _ => tendsto_finsetSum univ
    fun k _ => sample_separation (n:=n) hg j k)
  simp only [sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at hs
  exact ge_of_tendsto hs (Eventually.of_forall fun r => h.window hz hw hb hm (fun j => r*j.val))

theorem OptimalBoxes.identify (h : OptimalBoxes l m ω) (hz : Escapes l z)
    (hw : Tendsto (fun i => boxPair (m i) (z i)) atTop (𝓝 w))
    (hb : ∀ i, SpectrumAt (m i) (B i)) (hm : Tendsto B atTop (𝓝 M))
    (hg : Tendsto (corr ω 0) cofinite (𝓝 (M:ℂ))) : w = M := by
  by_contra hn
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨n,hn'⟩ := exists_nat_gt ((corr ω 0 0 - M).re/‖w-(M:ℂ)‖)
  have hl := h.window_bound hz hw hb hm hg (n+1)
  have he := le_of_mul_le_mul_left hl (by positivity)
  rw [Nat.cast_add,Nat.cast_one] at he
  exact not_lt.mpr he ((div_lt_iff₀ hd).mp (by linarith))

theorem OptimalBoxes.far (h : OptimalBoxes l m ω) (hz : Escapes l z)
    (hb : ∀ i, SpectrumAt (m i) (B i)) (hm : Tendsto B atTop (𝓝 M))
    (hg : Tendsto (corr ω 0) cofinite (𝓝 (M:ℂ))) :
    Tendsto (fun i => boxPair (m i) (z i)) atTop (𝓝 (M:ℂ)) := by
  apply tendsto_of_subseq_tendsto
  intro v hv
  obtain ⟨p,_,u,hu,hp⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq
    (x:=fun i => boxPair (m (v i)) (z (v i)))
    (fun i => by simpa [Metric.mem_closedBall] using boxPair_bound (h.uniform (v i)) (z (v i)))
  have hvu := hv.comp hu.tendsto_atTop
  have hx : Escapes (l ∘ (v ∘ u)) (fun i => z (v (u i))) := fun x => hvu.eventually (hz x)
  have he := (h.comp hvu).identify hx hp (fun i => hb _) (hm.comp hvu) hg
  rw [← he]
  exact ⟨u,hp⟩

end CubicXY.Heat
