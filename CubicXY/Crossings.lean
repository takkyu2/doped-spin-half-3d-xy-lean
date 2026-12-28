module

public import CubicXY.BEC

/-! One-body observables at crossings and the finite zero-mode normalization. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

open Finset
variable {t μ : ℝ} {L : ℕ} {ψ : Wave (Site L)} {ω : State}

/-- Spatial row sum of the physical one-body matrix divided by the volume. -/
def finiteOrder (L : ℕ) (ψ : Wave (Site L)) :=
  (∑ x, (ev ψ (hop 0 x)).re) / volume L

theorem UniformWave.order_eq (hi : UniformWave ψ) : finiteOrder L ψ = peakMass ψ := by
  have h : ∑ x, cBox ψ x = (occP ψ 0:ℂ) := by
    simp only [hi.occ_inv,← mul_sum]
    rw [sum_comm]
    simp only [← sum_mul,← map_sum,sum_tone]
    simp [apply_ite (starRingEnd ℂ),ite_mul,volume_ne L]
  change (∑ x, (cBox ψ x).re)/volume L = _
  rw [← Complex.re_sum,h,Complex.ofReal_re,peakMass]

theorem finiteOrder_scale (z : ℂ) (ψ : Wave (Site L)) :
    finiteOrder L (z • ψ) = ‖z‖^2 * finiteOrder L ψ := by
  simp only [finiteOrder,ev_scale,Complex.smul_re,smul_eq_mul,← mul_sum,mul_div_assoc]

theorem hole_twice {X : Type} (ψ : Wave X) : holeWave (holeWave ψ) = ψ := by
  funext σ
  change ψ (fun x => !(!σ x)) = ψ σ
  simp

theorem energy_flip (hu : mass ψ = 1) (t μ : ℝ) :
    energy t (-μ) L (holeWave ψ) = energy t μ L ψ + volume L * μ := by
  have h := pure_ensemble hu
  rw [← total_pure,← total_pure,← hole_moments]
  simp only [total,holes_number h,holes_pair h (neighbor_ne L _ _),mul_sub,
    sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,volume,neg_mul,sum_neg_distrib]
  ring

theorem Ground.hole (hg : Ground t μ L ψ) : Ground t (-μ) L (holeWave ψ) := by
  refine ⟨(hole_mass _).trans hg.1,?_⟩
  intro v hv
  have hu := (hole_mass v).trans hv
  have hh := energy_flip hu t μ
  rw [hole_twice] at hh
  rw [energy_flip hg.1]
  exact (add_le_add_left (hg.2 _ hu) _).trans_eq hh.symm

theorem hole_density (hu : mass ψ = 1) :
    rho (inBox L (holeWave ψ)) = 1 - rho (inBox L ψ) := by
  simp only [rho,inBox,← hole_moments,relabel_cons,relabel_nil,project_zero]
  exact holes_number (pure_ensemble hu) 0

theorem hole_order (hu : mass ψ = 1) :
    finiteOrder L (holeWave ψ) = finiteOrder L ψ + (1-2*rho (inBox L ψ))/volume L := by
  have h (x : Site L) : (ev (holeWave ψ) (hop 0 x)).re =
      (ev ψ (hop 0 x)).re + if x=0 then (1-2*rho (inBox L ψ)) else 0 := by
    rw [← pair_pure,← pair_pure,← hole_moments]
    by_cases e : x=0
    · subst x
      rw [ite_eq_left rfl,holes_number (pure_ensemble hu) 0]
      have he : rho (inBox L ψ) = pair (pureMoments ψ) 0 0 := by simp [rho,inBox,pair]
      rw [he]; ring
    rw [ite_eq_right e,add_zero,holes_pair (pure_ensemble hu) (Ne.symm e)]
  simp [finiteOrder,h,sum_add_distrib,add_div]

theorem hole_diff (hg : Ground t μ L ψ) (ht : 0 < t) :
    |finiteOrder L (holeWave ψ) - finiteOrder L ψ| ≤ (volume L)⁻¹ := by
  rw [hole_order hg.1,add_sub_cancel_left,abs_div,abs_of_pos (volume_pos _),← one_div]
  apply div_le_div_of_nonneg_right _ (volume_pos _).le
  obtain ⟨hl,hu⟩ := hg.rho_box ht
  rw [abs_le]
  constructor <;> linarith

section Particles

variable {X : Type} [Fintype X]

def allCounts (X : Type) [Fintype X] : Finset ℤ := univ.image (countBits (X:=X))

theorem count_mem (σ : Config X) : countBits σ ∈ allCounts X :=
  mem_image_of_mem countBits (mem_univ σ)

theorem sector_mass (v : Wave X) :
    ∑ m ∈ allCounts X, mass (sector m v) = mass v := by
  unfold mass
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_eq_single_of_mem (countBits σ) (count_mem σ)]
  · simp [sector]
  intro m _ he
  simp [sector,Ne.symm he]

theorem sector_pair (v : Wave X) (x y : X) :
    ∑ m ∈ allCounts X, (ev (sector m v) (hop x y)).re = (ev v (hop x y)).re := by
  simp only [ev,Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_eq_single_of_mem (countBits σ) (count_mem σ)]
  · by_cases h : x=y
    · subst y
      rw [number_action,number_action]
      simp [sector]
    rw [hop_action h,hop_action h]
    simp [sector,count_perm]
  intro m _ he
  have h : sector m v σ = 0 := ite_eq_right (Ne.symm he)
  rw [h,map_zero,zero_mul,Complex.zero_re]

theorem sector_order (ψ : Wave (Site L)) :
    ∑ m ∈ allCounts (Site L), finiteOrder L (sector m ψ) = finiteOrder L ψ := by
  unfold finiteOrder
  rw [← sum_div,sum_comm]
  simp only [sector_pair]

end Particles

theorem Ground.order_convex (hg : Ground t μ L ψ) {c ε : ℝ}
    (h : ∀ v, Ground t μ L v → (∃ m, HasCount m v) → |finiteOrder L v - c| < ε) :
    |finiteOrder L ψ - c| ≤ ε := by
  have hp (m : ℤ) : |finiteOrder L (sector m ψ) - mass (sector m ψ)*c| ≤
      mass (sector m ψ)*ε := by
    let v := sector m ψ
    rcases (mass_nonneg v).eq_or_lt with he|he
    · have hv : sector m ψ = 0 := by
        funext σ
        by_contra hn
        exact (mass_pos_at (v:=v) (σ:=σ) hn).ne he
      simp [hv,finiteOrder,ev,mass]
    obtain ⟨z,hz⟩ := normalize_wave _ he
    have he' : AtEnergy t μ (energy t μ L ψ) L (z • v) := by
      rw [AtEnergy,Matrix.mulVec_smul,show _ *ᵥ v = _ from hg.sector_eigen m,smul_comm]
    have hk := (hg.iff_eigen _).mpr he'
    rw [hz,mul_one] at hk
    have hv : Ground t μ L (z • v) := ⟨hz,fun _ hu => hk.trans_le (hg.2 _ hu)⟩
    have hu := h _ hv ⟨m,(sector_count m ψ).smul z⟩
    rw [finiteOrder_scale] at hu
    rw [mass_smul] at hz
    have hh := mul_le_mul_of_nonneg_left hu.le he.le
    rw [← abs_of_pos he,← abs_mul,abs_of_pos he, mul_sub,← mul_assoc,mul_comm (mass v),hz,one_mul] at hh
    exact hh
  have ha := (abs_sum_le_sum_abs (fun m => finiteOrder L (sector m ψ) -
    mass (sector m ψ)*c) (allCounts (Site L))).trans (sum_le_sum fun m _ => hp m)
  rwa [sum_sub_distrib,sector_order,← sum_mul,← sum_mul,sector_mass,hg.1,one_mul,one_mul] at ha

end CubicXY
