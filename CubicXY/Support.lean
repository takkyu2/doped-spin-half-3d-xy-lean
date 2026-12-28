module

public import CubicXY.Integrals
public import CubicXY.Budget

/-! The high-degree bound on the support of the dilute test. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Grid

open Real Walk Test
variable {L n : ℕ} {r a : ℝ}

def restricted (r : ℝ) (n : ℕ) (p : Site L) :=
  if 0 < test r n (gamma p) then max (gamma p) 0 ^ (2*n) / √(weightP p) else 0

def factor (r : ℝ) (n : ℕ) (p : Site L) :=
  if 0 < test r n (gamma p) then max (gamma p) 0 ^ n / √(weightP p) else 0

def rightGreen (n : ℕ) (p : Site L) :=
  max (gamma p) 0 ^ (2*n) * (if 0 < weightP p then (1-gamma p^2)⁻¹ else 0)

theorem restricted_upper (r : ℝ) (n : ℕ) (p : Site L) :
    restricted r n p ≤ max (gamma p) 0 ^ (2*n) / √(weightP p) := by
  unfold restricted
  split
  · exact le_rfl
  exact div_nonneg (even_pow_nn _ _) (sqrt_nonneg _)

theorem factor_product (r : ℝ) (n : ℕ) (p : Site L) :
    restricted r n p = max (gamma p) 0^n * factor r n p := by
  unfold restricted factor
  split
  · rw [two_mul,pow_add,mul_div_assoc]
  rw [mul_zero]

theorem green_half (he : Even (L+4)) (hn : 0 < n) :
    block L (rightGreen n) = block L (green n)/2 := by
  unfold rightGreen
  rw [half_positive he n hn (fun w y => if 0 < w then (1-y)⁻¹ else 0)]
  congr 1
  apply avg_congr
  intro p
  simp [green,mul_ite,div_eq_mul_inv]

theorem gamma_half (he : Even (L+4)) (hn : 0 < n) (hL : 2*n ≤ L) :
    block L (fun p => (max (gamma p) 0^n)^2) = walkMoment n/2 := by
  have h := half_positive he n hn (fun _ _ => 1)
  simp only [mul_one] at h
  have h' := harmonic_even (L:=L) (n:=n) (by decide : 0 < 1) (by omega)
  simp only [harmonic_one] at h'
  simp_rw [← pow_mul,Nat.mul_comm n 2]
  rw [h,h']

theorem factor_bound (hr : 0 < r) (hr' : r ≤ 1/14) (hn : 7 ≤ n) (p : Site L) :
    factor r n p^2 ≤ 10/21*rightGreen n p := by
  rw [factor,rightGreen]
  have ht := even_pow_nn (max (gamma p) 0) n
  rcases (weightP_nonneg p).eq_or_lt with he|he
  · rw [← he]
    simp
  have hg := weight_high p
  have hd : 0 < 1-gamma p^2 := by linarith
  rw [ite_eq_left he]
  split
  · rename_i hh
    have hw := weight_low p (test_near hr hr' hn hh)
    rw [div_pow,sq_sqrt he.le,← pow_mul,Nat.mul_comm n 2,← mul_assoc,← div_eq_mul_inv,
      div_le_div_iff₀ he hd]
    linarith only [mul_le_mul_of_nonneg_left hw ht]
  rw [zero_pow (by decide : 2 ≠ 0)]
  positivity

theorem dilute_room (hn : 7 ≤ n) :
    walkMoment n/2 * (10/21*(tail n/2)) < smallA n ^ 2 := by
  have h := pow_le_pow_left₀ (mul_nonneg (by positivity) (Walk.nonneg n))
    (dilute_scale n (by omega)) 2
  have hh : (n:ℝ)*((n:ℝ)+1)^2 * walkMoment n ^ 2 < 3/40 := by
    linear_combination
      (n:ℝ)*h + (473/1000)^2/3 * central_square n +
      (473/1000)^2/3 * sq_nonneg (central n) + (by norm_num : 0 < (3:ℝ)/40-(473/1000)^2/3)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [tail,smallA_sq hn]
  field_simp
  linarith

theorem dilute_integral (hr : 0 < r) (hr' : r ≤ 1/14) (hn : 7 ≤ n) :
    ∀ᶠ L : ℕ in atTop, Even (L+4) → block L (restricted r n) ≤ smallA n := by
  have hc : Continuous (fun e : ℝ => walkMoment n/2 * (10/21*((tail n+e)/2))) := by
    fun_prop
  have hv := hc.continuousWithinAt (s:=Set.Ioi 0) (x:=0)
  have ht : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hs : walkMoment n/2 * (10/21*((tail n+0)/2)) < smallA n^2 :=
    by simpa using dilute_room hn
  obtain ⟨e,he,hε⟩ := (ht.and (hv.eventually (gt_mem_nhds hs))).exists
  filter_upwards [green_upper n he,eventually_ge_atTop (2*n)] with L hg hl hL
  have hp := avg_cauchy (fun p : Site L => max (gamma p) 0 ^ n) (factor r n)
  rw [gamma_half hL (by omega) hl] at hp
  have ht := block_le L (factor_bound hr hr' hn)
  rw [avg_mul,green_half hL (by omega)] at ht
  rw [avg_congr (factor_product r n)]
  have hu : block L (fun p => factor r n p ^ 2) ≤ 10/21*((tail n+e)/2) := by linarith
  have hv' := hp.trans_lt ((mul_le_mul_of_nonneg_left hu (div_nonneg (Walk.nonneg n) (by norm_num))).trans_lt hε)
  exact le_of_sq_le_sq hv'.le (sqrt_nonneg _)

theorem selected_integral (hr : 0 < r) (h : regime r n a) :
    ∀ᶠ L : ℕ in atTop, Even (L+4) → block L (restricted r n) ≤ a := by
  rcases h with ⟨_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩|⟨k,hn,_,_,rfl⟩
  · filter_upwards [three_estimates] with L he hL
    exact (block_le L (restricted_upper r 1)).trans (he hL).1.le
  · filter_upwards [three_estimates] with L he hL
    exact (block_le L (restricted_upper r 2)).trans (he hL).2.1.le
  exact dilute_integral hr k hn

end CubicXY.Grid
