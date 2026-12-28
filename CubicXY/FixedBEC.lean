module

public import CubicXY.SectorAtom
public import CubicXY.GrandWidth

/-! The same thermal atom in the local distance limit and in every prescribed-count sequence. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

theorem fixed_low_order {ρ : ℝ} (ht : 0 < t) (hT : 0 < T) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1)
    (hw : T/t ≤ (min ρ (1-ρ))^2/1000) :
    ∃ μ, hotFilling t T μ = ρ ∧
      0 < min ρ (1-ρ)/300 ∧ min ρ (1-ρ)/300 < condensate (hotState t T μ) ∧
      Tendsto (corr (hotState t T μ) 0) cofinite (𝓝 (condensate (hotState t T μ):ℂ)) ∧
      ∀ N, DensitySeq N ρ →
        Tendsto (fun L => fixedHeat t T L (N L)) atTop (𝓝 (hotState t T μ)) ∧
        Tendsto (fun L => hotRowMean L (fixedHeat t T L (N L))) atTop
          (𝓝 (condensate (hotState t T μ):ℂ)) := by
  have hl := temperature_le ht hρ hw
  obtain ⟨μ,_,he⟩ := filling_onto hT hl hρ
  have hr : min ρ (1-ρ) = minority (hotState t T μ) := by
    rw [minority,← filling_eq hT hl μ,he]
  have hp := lt_min hρ.1 (sub_pos.mpr hρ.2)
  have hb := bec hT hl (μ:=μ) (by rw [← hr]; exact hw)
  refine ⟨μ,he,by positivity,by linarith, long_range hT hl μ,fun N hn => ?_⟩
  rw [← he] at hn
  exact ⟨prescribed_state hT hl hn,fixed_atom hT hl hn⟩

end CubicXY.Heat
