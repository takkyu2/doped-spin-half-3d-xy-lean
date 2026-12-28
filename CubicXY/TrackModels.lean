module

public import CubicXY.BlockState
public import CubicXY.UniformFar
public import CubicXY.SectorAtom

/-! All ground vectors and both types of torus Gibbs law meet the spatial hypotheses. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {ω : State} {u : ℕ → ℝ} {N : ℕ → ℕ} {Q : ℕ → Option ℕ}

def groundFamily (t : ℝ) (u : ℕ → ℝ) (L : ℕ) (m : Table (Site L)) :=
  ∃ ψ, Ground t (u L) L ψ ∧ m = blocks ψ

theorem track_cold (ht : 0 < t) (hμ : μ ∈ band t) (h : Minimizes t μ ω) (hs : Symmetric ω)
    (hu : Tendsto u atTop (𝓝 μ)) : Tracks (groundFamily t u) ω := by
  intro l m hl hm
  choose ψ hg he using hm
  have hv (i : ℕ) : UniformWave (ψ i) := (hg i).invariant ht
  refine ⟨⟨hl,?_,?_,?_,Or.inl ⟨t,μ,ht,hμ,h⟩⟩,fun i => finiteOrder (l i) (ψ i),?_,?_⟩
  · intro i; rw [he]; exact blocks_uniform (hg i).1 (hv i)
  · intro i; rw [he]; exact blocks_single _
  · refine tendsto_pi_nhds.mpr fun w => Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hl.eventually (blocks_limit ht hμ h hs hu w ε hε)] with i hi
    rw [he]; exact hi _ (hg i)
  · intro i; rw [he]; exact blocks_spectrum (hv i)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hl.eventually (h.order_along hu ht hμ ε hε)] with i hi
  rw [Real.dist_eq]
  exact hi _ (hg i)

theorem hot_single (hq : admissible (Site L) q) (t T μ : ℝ) :
    NoSingle (torusState t T μ L q) := by
  intro x b
  exact (levels _ _ _ _).neutral hq _ (by cases b <;> simp [diff])

theorem track_hot (hT : 0 < T) (ht : T ≤ t) (hs : ThermalSeq t T μ Q (hotState t T ν))
    (hv : Tendsto (fun L => value t T ν (torusState t T μ L (Q L))) atTop (𝓝 (hotPressure t T ν))) :
    Tracks (fun L m => m = torusState t T μ L (Q L)) (hotState t T ν) := by
  intro l m hl hm
  have he : m = fun i => torusState t T μ (l i) (Q (l i)) := funext hm
  subst m
  refine ⟨⟨hl,fun i => hom (hs.1 _) _ _ _,fun i => hot_single (hs.1 _) _ _ _,hs.2.comp hl,
    Or.inr ⟨t,T,ν,hT,ht,hv.comp hl⟩⟩,
    fun i => peak (anchor t T μ (l i) (Q (l i))),?_,(hs.peak_limit hT ht).comp hl⟩
  intro i
  exact remove_atom _ (fun _ => hs_nn _) (sector_inverse t T μ (hs.1 _))

theorem full_value (hT : 0 < T) (t μ : ℝ) :
    Tendsto (fun L => value t T μ (torusState t T μ L none)) atTop (𝓝 (hotPressure t T μ)) := by
  refine (hot_limit hT t μ).congr fun L => ?_
  rw [torusState,state_all,grand_opt hT]
  rfl

theorem selected_value (hT : 0 < T) (ht : T ≤ t) (hn : DensitySeq N (hotFilling t T μ)) :
    Tendsto (fun L => value t T μ (torusState t T 0 L (some (N L)))) atTop
      (𝓝 (hotPressure t T μ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (prescribed_value hT ht hn) (hot_limit hT t μ)
    (fun L => value_fixed hT t μ (hn.1 L)) (fun L => ?_)
  have hh := hom (admissible_num (hn.1 L)) t T 0
  have hv := trial hh.1 hT t μ
  rw [hh.total_eq] at hv
  rw [value,← mul_le_mul_iff_right₀ (volume_pos L),mul_sub,mul_left_comm,
    mul_div_cancel₀ _ (volume_pos L).ne']
  exact hv

end CubicXY.Heat
