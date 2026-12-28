module

public import CubicXY.ThermalDisk

/-! Maximum of the partition function and curvature of the total Helmholtz energy. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

theorem second_at_max {w z : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt w (z x) x) (hm : ∀ x, w x ≤ w 0) (he : HasDerivAt z c 0) :
    z 0 = 0 ∧ c ≤ 0 := by
  have hz := IsLocalMax.hasDerivAt_eq_zero (f:=w) (.of_forall hm) (hd 0)
  refine ⟨hz,?_⟩
  by_contra! hp
  obtain ⟨x,hx,hl⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (slope_right he hz hp)
  obtain ⟨y,hy,hv⟩ := exists_hasDerivAt_eq_slope w z hx
    (fun u _ => (hd u).continuousAt.continuousWithinAt) (fun u _ => hd u)
  have hy' : 0 < z y := hl ⟨hy.1,hy.2.le⟩
  rw [hv,sub_zero] at hy'
  exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm _)) hx.le).not_gt hy'

theorem twist_of_deriv {f : ℝ → ℝ} (L : ℕ)
    (hd : ∀ᶠ a in 𝓝 (0:ℝ), DifferentiableAt ℝ f a) (h : HasDerivAt f 0 0)
    (hh : DifferentiableAt ℝ (deriv f) 0) : TwistRegular L f := by
  refine ⟨hd,h,hh,?_⟩
  let p : ℝ → ℝ := fun x => x / (L+4:ℝ)
  have h0 : p 0 = 0 := zero_div _
  have hp (x) : HasDerivAt p (1/(L+4:ℝ)) x := (hasDerivAt_id' x).div_const _
  have ht : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [h0] using (hp 0).continuousAt.tendsto
  have he : deriv (fun φ => f (p φ)) =ᶠ[𝓝 0] fun x => deriv f (p x) * (1/(L+4:ℝ)) := by
    filter_upwards [ht.eventually hd] with x hx
    exact (hx.hasDerivAt.comp x (hp x)).deriv
  have hy := (show HasDerivAt (deriv f) (deriv (deriv f) 0) (p 0) by
    rw [h0]; exact hh.hasDerivAt).comp 0 (hp 0)
  have hz := (hy.mul_const (1/(L+4:ℝ))).congr_of_eventuallyEq he
  rw [helicity,hz.deriv]
  simp [volume,Site,Coord,ZMod.card]
  field_simp

theorem curvature {w z F : ℝ → ℝ} (L : ℕ) (hT : 0 < T)
    (hF : ∀ a, F a = -T * log (w a)) (hp : ∀ a, 0 < w a)
    (hd : ∀ a, HasDerivAt w (z a) a) (hm : ∀ a, w a ≤ w 0)
    (he : HasDerivAt z (w 0*c) 0) :
    TwistRegular L F ∧ 0 ≤ helicity L F ∧ helicity L F = -T*c / volume L := by
  obtain ⟨hz,hc⟩ := second_at_max hd hm he
  have hf (a : ℝ) : HasDerivAt F (-T*(z a / w a)) a := by
    rw [funext hF]
    exact ((hd a).log (hp a).ne').const_mul _
  have hzero := hf 0
  rw [hz,zero_div,mul_zero] at hzero
  have h2 : HasDerivAt (deriv F) (-T*c) 0 := by
    rw [show deriv F = (fun a => -T*(z a / w a)) from funext fun a => (hf a).deriv]
    have h := (he.div (hd 0) (hp 0).ne').const_mul (-T)
    have hq : w 0 ≠ 0 := (hp 0).ne'
    rw [hz,zero_mul,sub_zero,show w 0*c*w 0/w 0^2 = c by field_simp] at h
    exact h
  refine ⟨twist_of_deriv L (.of_forall fun a => (hf a).differentiableAt) hzero
    h2.differentiableAt,?_⟩
  rw [helicity,h2.deriv]
  exact ⟨div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hT.le)
    (nonpos_of_mul_nonpos_right hc (hp 0))) (volume_pos _).le,rfl⟩

end CubicXY.Heat
