module

public import CubicXY.GapNear
public import CubicXY.Canonical

/-! The analytic branch is the exact finite-volume sector minimum. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

open scoped ContDiff

variable {t μ η : ℝ} {L n : ℕ} {ψ v : Wave (Site L)} {k : Axis}

theorem Fixed.phase_energy (hp : Fixed n v) (hu : mass v = 1) (t μ : ℝ) (k : Axis) (a : ℝ) :
    (ev v (phaseH t μ L k a)).re =
      (ev v (phaseH t 0 L k a)).re - μ * n := by
  have he := hp.count.energy_field hu t μ
  simp only [energy,Int.cast_natCast] at he
  simp only [phaseH,ev_sub,ev_add,Complex.sub_re,Complex.add_re,he]
  ring

theorem Fixed.gap_shift (hp : Fixed n ψ) (hu : mass ψ = 1) (t μ η : ℝ) (k : Axis) (a : ℝ)
    (hv : Fixed n v) (hw : mass v = 1) :
    (ev v (phaseH t η L k a)).re - energy t η L ψ =
      (ev v (phaseGap t μ (energy t μ L ψ) L k a)).re := by
  rw [phaseGap,ev_minus,hw,hv.phase_energy hw t η,hv.phase_energy hw t μ,
    hp.count.energy_field hu t η,hp.count.energy_field hu t μ,Int.cast_natCast]
  ring

theorem allowed_some : allowed (some n) ψ ↔ Fixed n ψ := by
  simp [allowed]

theorem phase_value {a E : ℝ} (hp : Fixed n v) (hu : mass v = 1)
    (he : (ev v (phaseH t μ L k a)).re = E)
    (hl : ∀ w, Fixed n w → mass w = 1 → E ≤ (ev w (phaseH t μ L k a)).re) :
    groundFree t μ L (some n) k a = E := by
  apply IsLeast.csInf_eq
  refine ⟨⟨v,allowed_some.mpr hp,hu,he.symm⟩,?_⟩
  rintro _ ⟨w,hw,hv,rfl⟩
  exact hl _ (allowed_some.mp hw) hv

structure FollowsBranch (t μ : ℝ) (L n : ℕ) (ψ : Wave (Site L)) (k : Axis)
    (u : ℝ → Wave (Site L)) (e : ℝ → ℝ) : Prop where
  vector : u 0 = ψ
  level : e 0 = 0
  smooth : ContDiffAt ℝ ⊤ u 0
  analytic : ContDiffAt ℝ ⊤ e 0
  equation : ∀ᶠ s in 𝓝 0, br ψ (u s) = 1 ∧ HasCount n (u s) ∧
    phaseGap t μ (energy t μ L ψ) L k s *ᵥ u s = (e s:ℂ) • u s
  minimum : ∀ᶠ s in 𝓝 0, ∀ w, Fixed n w → mass w = 1 →
    e s ≤ (ev w (phaseGap t μ (energy t μ L ψ) L k s)).re

theorem Ground.branch (hg : Ground t μ L ψ) (ht : 0 < t) (hp : Fixed n ψ) (k : Axis) :
    ∃ u e, FollowsBranch t μ L n ψ k u e := by
  have hl := hg.simpleLevel ht hp.count k
  obtain ⟨u,e,hu,he,hc,ha,hv⟩ := hl.continuation
  let B (s : ℝ) := phaseGap t μ (energy t μ L ψ) L k s - (e s:ℂ) • (1 : Op (Site L))
  have hb (i j) : ContinuousAt (fun s => B s i j) 0 := by
    simp only [B,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    exact (hl.smooth i j).continuous.continuousAt.sub
      ((Complex.continuous_ofReal.continuousAt.comp ha.continuousAt).mul continuousAt_const)
  have hz (v : Wave (Site L)) (hv : HasCount n v) (hw : mass v = 1) (hn : br ψ v = 0) :
      0 < (ev v (B 0)).re := by
    simp only [B,he,Complex.ofReal_zero,zero_smul,sub_zero,phaseGap_zero]
    have hle : 0 ≤ (ev v (shifted t μ (energy t μ L ψ) L)).re := by
      rw [ev_shifted]
      exact sub_nonneg.mpr (hg.rayleigh _)
    refine hle.lt_of_ne fun h0 => ?_
    have hk := (quadratic_kernel hg.positive).mp h0.symm
    rw [shifted,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at hk
    obtain ⟨z,rfl⟩ := hg.simple ht hp.count hk hv
    rw [br_smul,br_self,hg.1,Complex.ofReal_one,mul_one] at hn
    simp [hn,mass] at hw
  refine ⟨u,e,hu,he,hc,ha,hv,?_⟩
  filter_upwards [positive_near hb hz,hv] with s hs hv v hn hw
  have hh : (B s).IsHermitian := by
    apply (hl.self s).sub
    simp [Matrix.IsHermitian,Matrix.conjTranspose_smul]
  have hk : B s *ᵥ u s = 0 := by
    unfold B
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hv.2.2,sub_self]
  have hi := ray_adjust hh hk hv.2.1 hv.1 (fun w a b c => (hs w a b c).le) hn.count
  unfold B at hi
  rwa [ev_minus,hw,mul_one,sub_nonneg] at hi

theorem FollowsBranch.value {u e} (h : FollowsBranch t μ L n ψ k u e)
    (hp : Fixed n ψ) (hu : mass ψ = 1) (η : ℝ) :
    groundFree t η L (some n) k =ᶠ[𝓝 0] fun s => energy t η L ψ + e s := by
  filter_upwards [h.equation,h.minimum] with s hs hmin
  obtain ⟨hb,hn,he⟩ := hs
  have hv : 0 < mass (u s) := by
    refine (mass_nonneg _).lt_of_ne fun h0 => ?_
    simp [wave_null h0.symm] at hb
  obtain ⟨z,hz⟩ := normalize_wave _ hv
  have hf : Fixed n (z • u s) := hn.smul _
  refine phase_value hf hz ?_ ?_
  · have hk : phaseGap t μ (energy t μ L ψ) L k s *ᵥ (z • u s) = (e s:ℂ) • (z • u s) := by
      rw [Matrix.mulVec_smul,he,smul_comm]
    have ha := hp.gap_shift hu t μ η k s hf hz
    rw [← br_ev _ (phaseGap _ _ _ _ _ _),hk,br_smul,br_self,hz,Complex.ofReal_one,mul_one,
      Complex.ofReal_re] at ha
    linarith
  intro v hn hw
  have hv' := hp.gap_shift hu t μ η k s hn hw
  linarith only [hv',hmin v hn hw]

end CubicXY
