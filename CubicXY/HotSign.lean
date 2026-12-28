module

public import CubicXY.RotateLoss

/-! Local signs for any two-copy equilibrium, with arbitrary magnetic field. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset
open scoped ComplexOrder

variable {X Y : Type} [Fintype X] [Fintype Y] {L k : ℕ}
  {f : X ↪ Cell} {j : X ↪ Site k} {z : Cell} {t T μ : ℝ} {r : Table Layers}

def error (t T μ : ℝ) (L : ℕ) :=
  (2 * (hotBox t T μ L - hotPressure t T μ + 12*|t|/(L+4:ℝ))) / T

theorem error_limit (hT : 0 < T) (t μ : ℝ) : Tendsto (error t T μ) atTop (𝓝 0) := by
  have h := ((((hot_limit hT t μ).sub (tendsto_const_nhds (x := hotPressure t T μ))).add
    (boundary_zero t)).const_mul 2).div_const T
  rw [sub_self,add_zero,mul_zero,zero_div] at h
  exact h

theorem Paired.energy (h : Paired t T μ r) (hT : 0 < T) (L : ℕ) :
    -T * (moment (pairBox L r) (lift2 (gen t T μ L))).re ≤
    volume L * pairEnergy t μ r + 2 * (12*|t|/(L+4:ℝ)) * volume L := by
  have hu : (12*|t|/(L+4:ℝ)) * volume L = 12 * |t| * (L+4:ℝ)^2 := by
    rw [volume_eq]; field_simp
  have hr : Rep (pairBox L r) := ensemble_family (pair_mem h.1.1 L)
  have hc (b : Bool) := gen_value (ensemble_family ((h.1.marginal b).1 _ (liftSite L))) hT t μ
  rw [lift2,Fintype.sum_bool,moment_add,hr.embed,hr.embed,pull_layer,pull_layer,
    Complex.add_re,pairEnergy,mul_assoc 2 _ (volume L),hu,neg_mul,mul_add]
  unfold pull
  rw [hc,hc]
  linarith [seam_total t μ L (h.1.marginal false),seam_total t μ L (h.1.marginal true)]

theorem Paired.loss_bound (h : Paired t T μ r) (hT : 0 < T) (L : ℕ) :
    loss (folded (pairBox L r)) (twice t T μ L) ≤ volume L * error t T μ L := by
  refine (twice_loss _ (pair_mem h.1.1 L)).trans ?_
  have ha := (le_div_iff₀ (volume_pos L)).mp (two_le h.1.1 L)
  have hb := mul_le_mul_of_nonneg_left h.2 (volume_pos L).le
  have he : volume L * hotBox t T μ L = T * Real.log (part (gen t T μ L)) :=
    mul_div_cancel₀ _ (volume_pos L).ne'
  rw [error,← mul_div_assoc,le_div_iff₀ hT]
  linarith [h.energy hT L,mul_le_mul_of_nonneg_left ha hT.le]

theorem Paired.repeat (h : Paired t T μ r) (ht : 0 < t) (hT : 0 < T) (f : X ↪ Cell) :
    Repeat (face r f) (core f (t/T)) := by
  obtain ⟨k,j,z,hj⟩ := fit f
  refine ⟨k,8 * Fintype.card X * (4*(t/T) + 4*|μ/T|),error t T μ,
    error_limit hT _ _,.of_forall fun L => ?_⟩
  obtain ⟨K,R,hp⟩ := hj.build h.1 ht hT μ L
  exact ⟨Site L × Bool,inferInstance,_,_,_,K,R,hp,h.loss_bound hT L⟩

theorem Paired.linked_nonneg (h : Paired t T μ r) (ht : 0 < t) (hT : 0 < T)
    {σ τ : Row X} (he : Linked f σ τ) : 0 ≤ localAmp r f σ τ :=
  (h.repeat ht hT f).sign (ensemble_family (face_ensemble h.1.1 f))
    (core_pos _ (div_pos ht hT).le) (core_reach (div_pos ht hT) he)
    (core_reach (div_pos ht hT) he.symm)

end CubicXY.Heat
