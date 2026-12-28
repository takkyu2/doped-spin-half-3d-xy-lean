module

public import CubicXY.Green

/-! A finite binomial upper envelope controlling the square-root singularity. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Grid

open Real Walk Finset
variable {x : ℝ} {L : ℕ}

def truncation (N : ℕ) (x : ℝ) := ∑ j ∈ range N, central j*x^j
def envelope (N : ℕ) (x : ℝ) := (1-x)*truncation N x + central N*x^N

theorem envelope_zero (x : ℝ) : envelope 0 x = 1 := by
  simp [envelope,truncation,central]

theorem envelope_succ (N : ℕ) (x : ℝ) :
    envelope (N+1) x = envelope N x + (central (N+1)-central N)*x^(N+1) := by
  simp only [envelope,truncation,sum_range_succ,pow_succ]
  ring

theorem envelope_at (N : ℕ) : envelope N 0 = 1 := by
  induction N with
  | zero => exact envelope_zero _
  | succ N ih => simp [envelope_succ,ih]

theorem envelope_low (hx : |x| ≤ 1) (N : ℕ) : central N ≤ envelope N x := by
  induction N with
  | zero => simp [envelope_zero,central]
  | succ N ih =>
    rw [envelope_succ]
    have hu : x^(N+1) ≤ 1 :=
      (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx)
    nlinarith [central_le N]

theorem envelope_deriv (N : ℕ) (x : ℝ) :
    ∃ y, HasDerivAt (envelope N) y x ∧
      envelope N x + 2*(1-x)*y = central N*x^N := by
  induction N with
  | zero =>
    rw [show envelope 0 = fun _ => 1 from funext envelope_zero]
    exact ⟨0,hasDerivAt_const _ _, by simp [central]⟩
  | succ N ih =>
    obtain ⟨y,hy,he⟩ := ih
    have hh := hy.add (((hasDerivAt_id' x).fun_pow (N+1)).const_mul
      (central (N+1)-central N))
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one] at hh
    rw [show envelope (N+1) = fun z =>
      envelope N z + (central (N+1)-central N)*z^(N+1) from funext (envelope_succ N)]
    refine ⟨_,hh,?_⟩
    rw [pow_succ]
    linear_combination he + (x^N*(1-x))*central_eq N

def ratioSq (N : ℕ) (x : ℝ) := envelope N x^2/(1-x)
def rate (N : ℕ) (x : ℝ) := envelope N x*central N*x^N/(1-x)^2

theorem ratio_deriv (N : ℕ) (hx : x < 1) : HasDerivAt (ratioSq N) (rate N x) x := by
  obtain ⟨y,hy,he⟩ := envelope_deriv N x
  have h := (hy.fun_pow 2).div ((hasDerivAt_id' x).const_sub 1) (sub_pos.mpr hx).ne'
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at h
  unfold ratioSq rate
  convert h using 1
  congr 1
  linear_combination -envelope N x*he

theorem envelope_sqrt (N : ℕ) (hx : |x| ≤ 1) (hx' : x < 1) :
    √(1-x) ≤ envelope (2*N+1) x := by
  let k := 2*N+1
  have hp (z : ℝ) (hz : |z| ≤ 1) : 0 ≤ envelope k z :=
    (central_nonneg k).trans (envelope_low hz k)
  have he : ratioSq k 0 = 1 := by simp [ratioSq,envelope_at]
  have hh (a b : ℝ) (hab : a < b) (hb : b < 1) :
      ∃ c ∈ Set.Ioo a b, rate k c = (ratioSq k b - ratioSq k a)/(b-a) := by
    apply exists_hasDerivAt_eq_slope _ _ hab
    · exact fun z hz => (ratio_deriv k (hz.2.trans_lt hb)).continuousAt.continuousWithinAt
    exact fun z hz => ratio_deriv k (hz.2.trans hb)
  have hu : 1 ≤ ratioSq k x := by
    rcases lt_trichotomy x 0 with e|e|e
    · obtain ⟨c,hc,h⟩ := hh x 0 e (by norm_num)
      have h₁ := hp c (abs_le.mpr ⟨(abs_le.mp hx).1.trans hc.1.le,by linarith [hc.2]⟩)
      have hn : c^k ≤ 0 := by
        dsimp [k]
        rw [pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos (even_pow_nn _ _) hc.2.le
      have hm : rate k c ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h₁ (central_nonneg k)) hn) (sq_nonneg _)
      rw [h,he,div_le_iff₀ (sub_pos.mpr e)] at hm
      linarith
    · rw [e,he]
    obtain ⟨c,hc,h⟩ := hh 0 x e hx'
    have h₁ := hp c (by rw [abs_of_pos hc.1]; exact (hc.2.trans hx').le)
    have hm : 0 ≤ rate k c := div_nonneg (mul_nonneg
      (mul_nonneg h₁ (central_nonneg k)) (pow_nonneg hc.1.le _)) (sq_nonneg _)
    rw [h,he,le_div_iff₀ (sub_pos.mpr e)] at hm
    linarith
  rw [ratioSq,le_div_iff₀ (sub_pos.mpr hx'),one_mul] at hu
  exact sqrt_le_iff.mpr ⟨hp _ hx,hu⟩

theorem binomial_bound (N : ℕ) (p : Site L) :
    (√(weightP p))⁻¹ ≤ 817/1000*(truncation (2*N+1) (harmonic 2 p) +
      (3/2)*central (2*N+1)*(weightP p)⁻¹) := by
  let x := harmonic 2 p
  let k := 2*N+1
  have hc := central_nonneg k
  have hw : weightP p = 3/2*(1-x) := weight_fold p
  rcases (weightP_nonneg p).eq_or_lt with hz|hw'
  · have he : x = 1 := by linarith
    change (√(weightP p))⁻¹ ≤ 817/1000*(truncation k x + (3/2)*central k*(weightP p)⁻¹)
    rw [← hz,he,sqrt_zero,inv_zero,mul_zero,add_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun i _ =>
      mul_nonneg (central_nonneg i) (by positivity))
  have hx := fold_abs p
  have hx' : x < 1 := by linarith
  have hu : x^k ≤ 1 :=
    (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx)
  have hb := (envelope_sqrt N hx hx').trans (show envelope k x ≤
      (1-x)*truncation k x + central k from
      add_le_add_right (mul_le_of_le_one_right hc hu) _)
  have hr : √(weightP p) ≤ 817/1000*(3/2)*√(1-x) := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (sub_pos.mpr hx').le]
    linarith
  change (√(weightP p))⁻¹ ≤ 817/1000*(truncation k x + (3/2)*central k*(weightP p)⁻¹)
  have ht : (√(weightP p))⁻¹ * weightP p = √(weightP p) := by
    nth_rw 2 [← sq_sqrt hw'.le]
    field_simp
  apply le_of_mul_le_mul_right _ hw'
  rw [ht,mul_assoc _ _ (weightP p),add_mul,mul_assoc _ _ (weightP p),
    inv_mul_cancel₀ hw'.ne',mul_one,hw]
  rw [hw] at hr
  linarith only [hr,hb]

end CubicXY.Grid
