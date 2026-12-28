module

public import CubicXY.HeatZ

/-! Uniform majorant at both ends of the affine first moment. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {m : Table (Site L)} {ω : State}

variable {r A x θ : ℝ}

theorem minority_pos (hT : 0 < T) (ht : T ≤ t) (μ : ℝ) :
    0 < minority (hotState t T μ) := by
  have h := interior hT ht μ
  rw [filling_eq hT ht] at h
  exact lt_min h.1 (sub_pos.mpr h.2)

theorem magnitude (h : Equilibrium t T μ ω) (hT : 0 < T) (ht : T ≤ t)
    (hr : 0 < minority ω) :
    |μ/t| ≤ 6 + (T/t) / minority ω := by
  have ht' := hT.trans_le ht
  rw [abs_div,abs_of_pos ht']
  apply le_of_mul_le_mul_right _ hr
  rw [add_mul,div_mul_cancel₀ _ hr.ne']
  apply le_of_mul_le_mul_left _ ht'
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ ht'.ne',mul_div_cancel₀ _ ht'.ne']
  linarith only [thermal_field h hT ht,mul_le_mul_of_nonneg_left (G_le_minority h.1) ht'.le]

theorem strict_absorb (hr : 0 < r) (hr' : r ≤ 1/2) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hA : 1 ≤ A) (ht : θ ≤ r^2/1000) :
    A^2*Test.major r x + θ/r + θ < Test.shape r A x := by
  have h₁ : 6*r ≤ Test.major r x := by
    have h := Test.major_min hr.le hr' hx hx'
    unfold Test.base at h
    nlinarith
  have h₂ := mul_le_mul_of_nonneg_right (show 1 ≤ A^2 by nlinarith)
    (Test.major_pos hr hr' hx hx').le
  have h₃ : θ/r ≤ r/1000 := by rw [div_le_iff₀ hr]; linarith
  unfold Test.shape
  nlinarith

theorem thermal_major (h : Equilibrium t T μ ω) (hT : 0 < T) (ht : T ≤ t)
    (hs : Symmetric ω) (hr : 0 < minority ω) (hw : T/t ≤ minority ω^2/1000)
    (hA : 1 ≤ A) (hg : G ω ≤ A * Test.base (minority ω))
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    bandMoment t μ ω x + T/t < Test.shape (minority ω) A x := by
  have h₁ : (1-2*minority ω)^2-4*G ω^2 ≤ longitudinal ω (step 0) := by
    rw [← minority_abs,sq_abs]
    exact h.longitudinal_bound hT ht hs (step_ne 0)
  have h₂ : 0 ≤ G ω := by
    have hp := trial_kinetic h hT ht
    unfold Test.base at hp
    nlinarith [half ω]
  have h₃ := Test.major_comparison hr (half ω) hx hx' hA h₂ hg
    (div_pos hT (hT.trans_le ht)).le (magnitude h hT ht hr) h₁
  have h₄ := neg_le_abs ((μ/t)*(1-2*rho ω))
  rw [abs_mul,minority_abs] at h₄
  apply lt_of_le_of_lt _ (strict_absorb hr (half ω) hx hx' hA hw)
  unfold bandMoment
  linarith only [h₃,h₄]

theorem band_converges (hT : 0 < T) (ht : T ≤ t) (μ x : ℝ) :
    Tendsto (fun L => bandMoment t μ (gibbs t μ T⁻¹ L) x + T/t) atTop
      (𝓝 (bandMoment t μ (hotState t T μ) x + T/t)) := by
  have h : Continuous (fun η : State => bandMoment t μ η x + T/t) := by
    unfold bandMoment G longitudinal rho corr
    fun_prop
  exact h.continuousAt.tendsto.comp (periodic_limit hT ht μ)

theorem band_line {η : State}
    (h₀ : bandMoment t μ η 0 + θ ≤ Test.shape r A 0)
    (h₁ : bandMoment t μ η 1 + θ ≤ Test.shape r A 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) : bandMoment t μ η x + θ ≤ Test.shape r A x := by
  unfold bandMoment Test.shape Test.major at *
  linear_combination (1-x)*h₀ + x*h₁

end CubicXY.Heat
