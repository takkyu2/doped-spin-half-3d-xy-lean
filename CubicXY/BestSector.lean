module

public import CubicXY.SectorSums

/-! A maximizing count has asymptotically full pressure and the correct local limit. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {t T μ : ℝ} {L k : ℕ} {ω η : State} {m : Table (Site L)}

open Real

def penalty (T : ℝ) (L : ℕ) := T * log (volume L + 1) / volume L

theorem penalty_zero (T : ℝ) : Tendsto (penalty T) atTop (𝓝 0) := by
  have h := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_atTop_add_const_right _ 1 volume_atTop)
  have he := (h.mul (tendsto_const_nhds (x := (1:ℝ)) |>.add volume_atTop.inv_tendsto_atTop)).const_mul T
  rw [zero_mul,mul_zero] at he
  refine he.congr fun L => ?_
  change T * (log (volume L+1) / (volume L+1) * (1+(volume L)⁻¹)) = _
  unfold penalty
  have hv := volume_pos L
  field_simp

theorem best (hT : 0 < T) (t μ : ℝ) (L : ℕ) :
    ∃ n ≤ Fintype.card (Site L), hotBox t T μ L - penalty T L ≤ sectorValue t T μ L n := by
  let X := Site L
  let H := gen t T μ L
  obtain ⟨n,hn,hu⟩ := (counts X).exists_max_image (fun n => Z H (some n))
    ⟨0,counts_iff.mpr (Nat.zero_le _)⟩
  have he := sum_le_sum hu
  rw [Z_sum,Finset.sum_const,nsmul_eq_mul,counts,card_range,Nat.cast_add,Nat.cast_one] at he
  have hn' : n ≤ Fintype.card (Site L) := counts_iff.mp hn
  have hv := log_le_log (part_pos (gen_herm _ _ _ _)) he
  change log (part H) ≤ log ((volume L+1)*Z H (some n)) at hv
  rw [log_mul (by have := volume_pos L; positivity) (Z_pos _ _ _ hn').ne'] at hv
  refine ⟨n,hn',?_⟩
  rw [sectorValue_eq hT _ _ hn']
  change T * log (part H) / volume L - T * log (volume L + 1) / volume L ≤
    T * log (Z H (some n)) / volume L
  rw [← sub_div,← mul_sub]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith only [hv]) hT.le) (volume_pos _).le

theorem best_sequence (hT : 0 < T) (t μ : ℝ) :
    ∃ N : ℕ → ℕ, (∀ L, N L ≤ Fintype.card (Site L)) ∧
      Tendsto (fun L => sectorValue t T μ L (N L)) atTop (𝓝 (hotPressure t T μ)) := by
  choose N hn hs using best hT t μ
  refine ⟨N,hn,?_⟩
  have h := (hot_limit hT t μ).sub (penalty_zero T)
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h (hot_limit hT t μ) hs
    (fun _ => sectorValue_le hT t μ (hn _))

theorem sector_limit (hT : 0 < T) (ht : T ≤ t) {N : ℕ → ℕ}
    (hn : ∀ L, N L ≤ Fintype.card (Site L))
    (hs : Tendsto (fun L => sectorValue t T μ L (N L)) atTop (𝓝 (hotPressure t T μ))) :
    Tendsto (fun L => fixedHeat t T L (N L)) atTop (𝓝 (hotState t T μ)) := by
  let p (L) := torusState t T 0 L (some (N L))
  have hp (L) : Homogeneous (p L) := hom (admissible_num (hn L)) _ _ _
  have h : Tendsto (fun L => value t T μ (p L)) atTop (𝓝 (hotPressure t T μ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hs (hot_limit hT t μ)
      (fun L => value_fixed hT t μ (hn L)) (fun L => ?_)
    have he := trial (hp L).1 hT t μ
    rw [(hp L).total_eq] at he
    apply (mul_le_mul_iff_right₀ (volume_pos L)).mp
    rw [value,mul_sub,mul_left_comm, mul_div_cancel₀ _ (volume_pos L).ne']
    exact he
  suffices Tendsto (fun L => periodic (p L)) atTop (𝓝 (hotState t T μ)) by
    simpa only [p,torus_fixed] using this
  apply tendsto_of_subseq_tendsto
  intro l hl
  obtain ⟨ω,_,u,hu,hw⟩ := bounded_compact.tendsto_subseq
    (x := fun i => periodic (p (l i))) (fun _ => (hp _).bounded)
  have hv := hl.comp hu.tendsto_atTop
  have he := near_limit (r := fun i => p (l (u i))) hT hv (fun _ => hp _) hw (h.comp hv)
  have hy := symmetric_limit hw (fun i => torus_sym (admissible_num (hn (l (u i)))) _ _ _)
  rw [equal_symmetric hT ht (hot_eqm hT ht μ) he (hot_sym hT ht μ) hy]
  exact ⟨u,hw⟩

theorem best_density (hT : 0 < T) (ht : T ≤ t) (μ : ℝ) :
    ∃ N : ℕ → ℕ, DensitySeq N (hotFilling t T μ) ∧
      Tendsto (fun L => sectorValue t T μ L (N L)) atTop (𝓝 (hotPressure t T μ)) := by
  obtain ⟨N,hn,hs⟩ := best_sequence hT t μ
  refine ⟨N,⟨hn,?_⟩,hs⟩
  rw [filling_eq hT ht]
  refine (continuous_rho.continuousAt.tendsto.comp (sector_limit hT ht hn hs)).congr fun L => ?_
  rw [Function.comp_apply,← torus_fixed,density_fixed _ _ _ (hn L)]

end CubicXY.Heat
