module

public import CubicXY.BestSector

/-! Equivalence on every prescribed sequence of single number sectors. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {t T μ : ℝ} {L k : ℕ} {ω η : State} {m : Table (Site L)}

variable {ρ : ℝ} {N M : ℕ → ℕ}

theorem log_diff_limit (ha : 0 ≤ t/T) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1)
    (hn : DensitySeq N ρ) (hm : DensitySeq M ρ) :
    Tendsto (fun L => (sectorLog t T L (N L)-sectorLog t T L (M L)) / volume L) atTop (𝓝 0) := by
  let δ := (min ρ (1-ρ))/2
  have hd : 0 < δ := half_pos (lt_min hρ.1 (sub_pos.mpr hρ.2))
  have hi : Set.Icc δ (1-δ) ∈ 𝓝 ρ := by
    have hf : δ < min ρ (1-ρ) := by unfold δ at *; linarith
    exact Icc_mem_nhds (hf.trans_le (min_le_left _ _))
      (by linarith [hf.trans_le (min_le_right _ _)])
  have hh := ((hn.2.sub hm.2).abs).const_mul (ratioCost t T δ)
  rw [sub_self,abs_zero,mul_zero] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero,Real.norm_eq_abs]
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hh
  filter_upwards [hn.2.eventually hi,hm.2.eventually hi] with L hN hM
  have h := ratios ha hd (hm.1 L) (hn.1 L) hM hN
  simp only [← sub_div,abs_div,abs_of_pos (volume_pos L),
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (volume_pos L).le

theorem prescribed_value (hT : 0 < T) (ht : T ≤ t) (hn : DensitySeq N (hotFilling t T μ)) :
    Tendsto (fun L => sectorValue t T μ L (N L)) atTop (𝓝 (hotPressure t T μ)) := by
  obtain ⟨M,hm,hs⟩ := best_density hT ht μ
  have hh := log_diff_limit (div_nonneg (hT.le.trans ht) hT.le) (interior hT ht μ) hn hm
  have he := (hs.add (hh.const_mul T)).add ((hn.2.sub hm.2).const_mul μ)
  rw [mul_zero,add_zero,sub_self,mul_zero,add_zero] at he
  refine he.congr fun L => ?_
  unfold sectorValue countAt
  ring

theorem prescribed_state (hT : 0 < T) (ht : T ≤ t) (hn : DensitySeq N (hotFilling t T μ)) :
    Tendsto (fun L => fixedHeat t T L (N L)) atTop (𝓝 (hotState t T μ)) :=
  sector_limit hT ht hn.1 (prescribed_value hT ht hn)

theorem prescribed_pressure (hT : 0 < T) (ht : T ≤ t) (hn : DensitySeq N (hotFilling t T μ)) :
    Tendsto (fun L => T * Real.log (hotWeight t T 0 L (some (N L))).trace.re / volume L)
      atTop (𝓝 (hotPressure t T μ - μ * hotFilling t T μ)) := by
  refine ((prescribed_value hT ht hn).sub (hn.2.const_mul μ)).congr fun L => ?_
  change sectorValue t T μ L (N L) - μ * countAt L (N L) = _
  rw [sectorValue,add_sub_cancel_right,sectorLog,Z,restricted,mask_eq]
  rfl

end CubicXY.Heat
