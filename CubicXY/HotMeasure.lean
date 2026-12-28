module

public import CubicXY.CubicMotion

/-! Control of all odd moments and convergence from the local thermal limit. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Interaction

variable {t T μ η ν D : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ} {ω : State}
  {Q : ℕ → Option ℕ} {M P : ℕ → Lines} {N : ℕ → ℕ}

def Profile (t : ℝ) (ω : State) (M : ℕ → Lines) : Prop :=
  (∀ L, (M L).Controlled (8*(B t 0)^2) (16*B t 0)) ∧
  ∀ n, Odd n → Tendsto (fun L => (M L).moment n) atTop (𝓝 (localMoment t 0 n ω))

def sequence (t T μ : ℝ) (Q : ℕ → Option ℕ) (L : ℕ) :=
  periodic (torusState t T μ L (Q L))

def ThermalSeq (t T μ : ℝ) (Q : ℕ → Option ℕ) (ω : State) : Prop :=
  (∀ L, admissible (Site L) (Q L)) ∧ Tendsto (sequence t T μ Q) atTop (𝓝 ω)

theorem continuous_localMoment (t : ℝ) (k : Axis) (n : ℕ) :
    Continuous (localMoment t k n) :=
  (continuous_probe t 0 k n).comp ((continuous_const (y:=(0:ℝ))).prodMk continuous_id)

theorem ThermalSeq.profile (hs : ThermalSeq t T μ Q ω) (hT : 0 < T) (k : Axis) :
    ∃ M, Profile t ω M ∧ ∀ L ν, 0 < ν → hotKubo t T μ (Q L) k ν L =
      2*t*G (sequence t T μ Q L)-2*(M L).response ν := by
  choose l hl hk using fun L => finite_probe hT (hs.1 L) t μ k
  have he (L n) (hn : Odd n) : (l L).moment n = localMoment t 0 n (sequence t T μ Q L) :=
    (hl L n hn).trans (axis_probe (hs.1 L) _ _ _ _ _)
  refine ⟨l,⟨?_,?_⟩,fun L ν hν => ?_⟩
  · intro L n hn
    rw [he L n hn]
    exact probe_bound (field_within t 0 ⟨le_rfl,zero_le_one⟩) (flux_within t 0 0)
      (B_pos _ _) (mem_bounded.mp (hom (hs.1 L) t T μ).bounded) n
  · intro n hn
    simp only [fun L => he L n hn]
    exact (continuous_localMoment t 0 n).continuousAt.tendsto.comp hs.2
  · rw [hk L ν hν,transfer_signal (hs.1 L)]; rfl

theorem Profile.cauchy (h : Profile t ω M) (hν : 0 < ν) :
    CauchySeq (fun i => (M i).response ν) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have hp := B_pos t 0
  have he : Tendsto (fun i : ℕ × ℕ => (M i.1).response ν - (M i.2).response ν) atTop (𝓝 0) := by
    refine Lines.response_match (A:=fun i : ℕ × ℕ => M i.1) (B:=fun i => M i.2)
      ?_ ?_ hν (fun i => h.1 i.1) (fun i => h.1 i.2) ?_
    · positivity
    · positivity
    intro n hn
    have hh := h.2 n hn
    rw [← prod_atTop_atTop_eq]
    simpa only [sub_self,Function.comp_def] using
      (hh.comp (tendsto_fst (g:=atTop (α:=ℕ)))).sub (hh.comp tendsto_snd)
  simpa only [Real.dist_eq,abs_zero] using he.abs

theorem Profile.matching (h : Profile t ω M) (hp : Profile t ω P) (hν : 0 < ν) :
    Tendsto (fun i => (M i).response ν - (P i).response ν) atTop (𝓝 0) := by
  have hh := B_pos t 0
  refine Lines.response_match ?_ ?_ hν h.1 hp.1 ?_
  · positivity
  · positivity
  intro n hn
  simpa only [sub_self] using (h.2 n hn).sub (hp.2 n hn)

end CubicXY.Heat
