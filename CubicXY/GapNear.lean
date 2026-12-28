module

public import CubicXY.Branch

/-! A compactness argument on the orthogonal complement of a fixed sector ground vector. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

variable {X : Type} [Fintype X] {m : ℤ} {ψ v : Wave X} {A : Op X}

theorem wave_null (hz : mass v = 0) : v = 0 := by
  funext σ
  by_contra hn
  exact (mass_pos_at hn).ne' hz

theorem count_closed (m : ℤ) : IsClosed {v : Wave X | HasCount m v} := by
  have h : {v : Wave X | HasCount m v} = {v | sector m v = v} :=
    Set.ext fun _ => ⟨HasCount.fixed,HasCount.of_fixed⟩
  rw [h]
  refine isClosed_eq (continuous_pi fun i => ?_) continuous_id
  by_cases he : countBits i = m <;> simp [sector,he] <;> fun_prop

theorem ray_extend (h : ∀ v, HasCount m v → mass v = 1 → br ψ v = 0 → 0 ≤ (ev v A).re)
    (hv : HasCount m v) (hp : br ψ v = 0) : 0 ≤ (ev v A).re := by
  rcases (mass_nonneg v).eq_or_lt with hz|hz
  · simp [wave_null hz.symm,ev]
  obtain ⟨z,hz'⟩ := normalize_wave _ hz
  have he := h _ (hv.smul z) hz' (by rw [br_smul,hp,mul_zero])
  rw [ev_scale,Complex.smul_re,smul_eq_mul] at he
  have hn : z ≠ 0 := by intro h; simp [h,mass] at hz'
  exact nonneg_of_mul_nonneg_right he (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))

theorem ev_separate {w : Wave X} (hh : A.IsHermitian) (hz : A *ᵥ w = 0) (z : ℂ) (v : Wave X) :
    ev (v - z • w) A = ev v A := by
  rw [← br_ev,Matrix.mulVec_sub,Matrix.mulVec_smul,hz,smul_zero,sub_zero,sub_br,
    smul_br,← hh.eq,← br_adj,← br_adj,hz,zero_br,mul_zero,sub_zero,br_adj,hh.eq,br_ev]

theorem ray_adjust (hh : A.IsHermitian) {w : Wave X} (hz : A *ᵥ w = 0)
    (hw : HasCount m w) (hn : br ψ w = 1)
    (h : ∀ v, HasCount m v → mass v = 1 → br ψ v = 0 → 0 ≤ (ev v A).re)
    (hv : HasCount m v) : 0 ≤ (ev v A).re := by
  rw [← ev_separate hh hz (br ψ v) v]
  exact ray_extend h (hv.sub (hw.smul _)) (by rw [br_sub,br_smul,hn,mul_one,sub_self])

theorem positive_near {B : ℝ → Op X} (hc : ∀ i j, ContinuousAt (fun s => B s i j) 0)
    (hp : ∀ v, HasCount m v → mass v = 1 → br ψ v = 0 → 0 < (ev v (B 0)).re) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ v, HasCount m v → mass v = 1 → br ψ v = 0 → 0 < (ev v (B s)).re := by
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨s,hs,hf⟩ := exists_seq_forall_of_frequently hn
  push Not at hf
  choose v hv hn hb he using hf
  obtain ⟨w,hw,l,hl,ht⟩ := (unit_compact X).tendsto_subseq (x := v) hn
  have hm := (count_closed m).mem_of_tendsto ht (Eventually.of_forall fun n => hv (l n))
  have hbr : Continuous (br ψ) := by unfold br; fun_prop
  have hq : br ψ w = 0 := tendsto_nhds_unique (hbr.continuousAt.tendsto.comp ht)
    (tendsto_const_nhds.congr (fun n => (hb (l n)).symm))
  have hh : Tendsto (fun n => ev (v (l n)) (B (s (l n)))) atTop (𝓝 (ev w (B 0))) := by
    simp only [ev,Matrix.mulVec,dotProduct]
    have hvl (i) := tendsto_pi_nhds.mp ht i
    exact tendsto_finsetSum _ fun i _ => (continuous_star.continuousAt.tendsto.comp
      (hvl i)).mul (tendsto_finsetSum _ fun j _ => ((hc i j).tendsto.comp
        (hs.comp hl.tendsto_atTop)).mul (hvl j))
  exact (hp w hm hw hq).not_ge (le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hh)
    (Eventually.of_forall fun n => he (l n)))

theorem ev_minus (v : Wave X) (A : Op X) (E : ℝ) :
    (ev v (A - (E:ℂ) • (1 : Op X))).re = (ev v A).re - E * mass v := by
  rw [ev_sub,ev_smul,ev_one]
  simp

end CubicXY
