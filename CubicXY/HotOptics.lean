module

public import CubicXY.HotMeasure
public import CubicXY.LocalEquivalence
public import CubicXY.GroundStiffness

/-! One optical limit for all axes in both ensembles, with volume before frequency. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Interaction

variable {t T μ η ν D : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ} {ω : State}
  {Q : ℕ → Option ℕ} {M P : ℕ → Lines} {N : ℕ → ℕ}

def lineLimit (M : ℕ → Lines) (ν : ℝ) := limUnder atTop fun L => (M L).response ν
def responseLimit (t : ℝ) (ω : State) (M : ℕ → Lines) (ν : ℝ) :=
  2*t*G ω - 2*lineLimit M ν

theorem Profile.limit (h : Profile t ω M) (hν : 0 < ν) :
    Tendsto (fun L => (M L).response ν) atTop (𝓝 (lineLimit M ν)) := by
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (h.cauchy hν)
  rwa [lineLimit,hx.limUnder_eq]

theorem Profile.optical (h : Profile t ω M) (hs : ThermalSeq t T μ Q ω)
    (hT : 0 < T) (k : Axis) (hν : 0 < ν) :
    Tendsto (fun L => hotKubo t T μ (Q L) k ν L) atTop (𝓝 (responseLimit t ω M ν)) := by
  obtain ⟨P,hp,he⟩ := hs.profile hT k
  have hr : Tendsto (fun L => (P L).response ν) atTop (𝓝 (lineLimit M ν)) := by
    simpa only [sub_add_cancel,zero_add] using (hp.matching h hν).add (h.limit hν)
  have hc : Continuous G := Complex.continuous_re.comp (continuous_corr 0 (step 0))
  have hg := hc.continuousAt.tendsto.comp hs.2
  exact ((hg.const_mul (2*t)).sub (hr.const_mul 2)).congr (fun L => (he L ν hν).symm)

theorem Profile.zero (h : Profile t ω M) (hs : ThermalSeq t T μ Q ω)
    (hT : 0 < T) (ht : 0 ≤ t) :
    ∃ D, Tendsto (responseLimit t ω M) (𝓝[>] 0) (𝓝 D) ∧ 0 ≤ D ∧ D ≤ 2*t*G ω := by
  have hm : MonotoneOn (responseLimit t ω M) (Set.Ioi 0) := by
    intro x hx y hy hxy
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
      (le_of_tendsto_of_tendsto' (h.limit hy) (h.limit hx)
        (fun L => (M L).decreasing hx hxy)) (by norm_num))
  have hl (x : ℝ) (hx : 0 < x) : 0 ≤ responseLimit t ω M x :=
    ge_of_tendsto' (h.optical hs hT 0 hx) fun L =>
      (static_response hT ht (hs.1 L) μ 0).2.1.trans (kubo_static hT ht hx (hs.1 L) μ 0)
  obtain ⟨D,hd,hn⟩ := right_limit hm hl
  refine ⟨D,hd,hn,le_of_tendsto hd ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact sub_le_self _ (mul_nonneg (by norm_num)
    (ge_of_tendsto' (h.limit hx) fun L => (M L).nonneg _))

theorem full_seq (hT : 0 < T) (ht : T ≤ t) (μ : ℝ) :
    ThermalSeq t T μ (fun _ => none) (hotState t T μ) := by
  refine ⟨fun _ => admissible_all _,?_⟩
  exact (periodic_limit hT ht μ).congr (fun L => (torus_full t T μ L).symm)

theorem fixed_seq (hT : 0 < T) (ht : T ≤ t) (hn : DensitySeq N (hotFilling t T μ)) :
    ThermalSeq t T 0 (fun L => some (N L)) (hotState t T μ) := by
  refine ⟨fun L => admissible_num (hn.1 L),?_⟩
  exact (prescribed_state hT ht hn).congr (fun L => (torus_fixed t T L (N L)).symm)

theorem optical (hT : 0 < T) (ht : T ≤ t) (μ : ℝ) :
    ∃ D, 0 ≤ D ∧ D ≤ 2*t*G (hotState t T μ) ∧
      (∀ k, HotOptical t T μ (fun _ => none) k D) ∧
      ∀ N, DensitySeq N (hotFilling t T μ) →
        ∀ k, HotOptical t T 0 (fun L => some (N L)) k D := by
  have hs := full_seq hT ht μ
  obtain ⟨M,h,_⟩ := hs.profile hT 0
  obtain ⟨D,hd,hD⟩ := h.zero hs hT (hT.le.trans ht)
  exact ⟨D,hD.1,hD.2,fun k => ⟨responseLimit t (hotState t T μ) M,fun _ => h.optical hs hT k,hd⟩,
    fun _ hn k => ⟨responseLimit t (hotState t T μ) M,fun _ => h.optical (fixed_seq hT ht hn) hT k,hd⟩⟩

end CubicXY.Heat
