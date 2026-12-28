module

public import CubicXY.Grid

/-! Finite geometric expansion with a uniform bound on each folded corner. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Grid

open Finset Real Walk
variable {L n N d : ℕ} {s ε : ℝ}

theorem rem_point (hs : 0 < s) (p : Site L) (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) :
    x^(2*n)/weightP p ≤ singularPart s p + x^(2*n)/s^2 := by
  have h := even_pow_nn x n
  have hw := weightP_nonneg p
  rw [singularPart]
  split
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← one_div]
    exact div_le_div_of_nonneg_right (even_pow_le hx n) hw
  · rename_i he
    rw [zero_add]
    have h₁ := pow_le_pow_left₀ hs.le (lt_of_not_ge he).le 2
    rw [sq_sqrt hw] at h₁
    exact div_le_div_of_nonneg_left h (by positivity) h₁

theorem rem_small (n : ℕ) (hd : d = 1 ∨ d = 2) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ᶠ L : ℕ in atTop,
      block L (fun p => harmonic d p^(2*(n+N))/weightP p) ≤ ε := by
  let s := ε / 3072
  have hs : 0 < s := by unfold s; positivity
  have hn : Tendsto (fun N : ℕ => n+N) atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop b).mono fun _ h => by omega
  have hlim := (moment_summable.tendsto_atTop_zero.comp hn).div_const (s^2)
  rw [zero_div] at hlim
  obtain ⟨N,hN,hN'⟩ := ((eventually_ge_atTop 1).and
    (hlim.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)))).exists
  change walkMoment (n+N)/s^2 < ε/2 at hN'
  refine ⟨N,hN,?_⟩
  filter_upwards [eventually_ge_atTop (2*(n+N)*d)] with L hL
  have ha (p : Site L) : |harmonic d p| ≤ 1 := by
    rcases hd with rfl|rfl
    · rw [harmonic_one]; exact abs_gamma _
    exact fold_abs _
  refine (block_le L fun p => rem_point hs p _ (ha p) (n+N)).trans ?_
  rw [avg_add,avg_div,harmonic_even (by omega : 0 < d) (by omega)]
  have hb := singularPart_bound hs.le L
  unfold s at *
  linarith

def geom (N : ℕ) (x : ℝ) := ∑ i ∈ range N, (x^(2*i)+x^(2*i+1))

theorem geom_mul (x : ℝ) (N : ℕ) : geom N x*(1-x) = 1-x^(2*N) := by
  induction N with
  | zero => simp [geom]
  | succ N ih =>
    rw [geom,sum_range_succ,← geom,Nat.mul_succ,pow_succ _ (2*N),pow_add]
    linear_combination ih

theorem inv_upper (hN : 1 ≤ N) (p : Site L) :
    spread p / weightP p + 1/3 ≤ (2/3)*geom N (harmonic 2 p) +
      harmonic 2 p^(2*N)/weightP p := by
  rcases (weightP_nonneg p).eq_or_lt with he|he
  · have hx : harmonic 2 p = 1 := by linarith [weight_fold p]
    rw [← he,hx]
    simp [geom]
    linarith [show 1 ≤ (N:ℝ) by exact_mod_cast hN]
  apply le_of_eq
  apply (mul_right_cancel₀ he.ne')
  rw [add_mul,add_mul,div_mul_cancel₀ _ he.ne',div_mul_cancel₀ _ he.ne']
  have hh : (2/3)*geom N (harmonic 2 p)*weightP p = 1 - harmonic 2 p^(2*N) := by
    rw [weight_fold]
    linear_combination geom_mul (harmonic 2 p) N
  linarith only [hh,weight_eq p]

theorem geom_avg (hl : 4*N ≤ L) :
    block L (fun p => geom N (harmonic 2 p)) = ∑ i ∈ range N, walkMoment i := by
  unfold geom
  rw [avg_sum]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [avg_add,harmonic_even (by decide : 0 < 2) (by omega),
    harmonic_odd (by decide : 0 < 2) (by omega),add_zero]

theorem inv_estimate : ∀ᶠ L : ℕ in atTop,
    block L (fun p => spread p/weightP p) < 3/4 ∧
    block L (fun p => (weightP p)⁻¹) < 13/12 := by
  obtain ⟨N,hN,hh⟩ := rem_small 0 (Or.inr rfl : 2 = 1 ∨ 2 = 2)
    (by norm_num : (0:ℝ) < 1/1000)
  rw [zero_add] at hh
  filter_upwards [hh,eventually_ge_atTop (4*N)] with L hL hl
  have h := block_le L (inv_upper (L:=L) hN)
  rw [avg_add,block_const,avg_add,avg_mul,geom_avg hl] at h
  have hu := plain_bound N
  have hv : block L (fun p => spread p/weightP p) < 3/4 := by linarith
  refine ⟨hv,?_⟩
  have hz (p : Site L) : (weightP p)⁻¹ ≤ spread p/weightP p+1/3 := by
    rcases (weightP_nonneg p).eq_or_lt with he|he
    · rw [← he]; norm_num
    apply le_of_eq
    rw [← one_div,← sub_eq_zero]
    field_simp
    linarith [weight_eq p]
  have hq := block_le L hz
  rw [avg_add,block_const] at hq
  linarith

theorem finite_tail (n N : ℕ) :
    ∑ i ∈ range N, walkMoment (n+i) ≤ tail n := by
  have h := sum_le_sum (s := range N) fun i _ => telescope_tail (n+i)
  have h' : ∑ i ∈ range N, (tail (n+i) - tail (n+(i+1))) =
      tail n - tail (n+N) := sum_range_sub' (fun i => tail (n+i)) N
  simp only [← Nat.add_assoc] at h'
  rw [h'] at h
  exact h.trans (sub_le_self _ (mul_nonneg (by positivity) (Walk.nonneg _)))

def green (n : ℕ) (p : Site L) := if 0 < weightP p then
  gamma p^(2*n)/(1-gamma p^2) else 0

theorem green_expand (n N : ℕ) (p : Site L) :
    green n p ≤ (∑ i ∈ range N, gamma p^(2*(n+i))) +
      3*(gamma p^(2*(n+N))/weightP p) := by
  rw [green]
  have ht := even_pow_nn (gamma p) (n+N)
  split
  · rename_i hw
    have hb := weight_high p
    have hd : 0 < 1-gamma p^2 := by linarith
    have he : (∑ i ∈ range N, gamma p^(2*(n+i)))*(1-gamma p^2) =
        gamma p^(2*n) - gamma p^(2*(n+N)) := by
      rw [sum_mul]
      have h := sum_range_sub' (fun i => gamma p^(2*(n+i))) N
      refine Eq.trans (sum_congr rfl ?_) h
      intro i _
      rw [← Nat.add_assoc n i 1,Nat.mul_succ,pow_add]
      ring
    rw [div_le_iff₀ hd,add_mul,he]
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    have hh := mul_le_mul_of_nonneg_left hb ht
    apply le_add_of_sub_left_le
    rw [le_div_iff₀ hw]
    linarith
  · exact add_nonneg (sum_nonneg fun _ _ => even_pow_nn _ _)
      (mul_nonneg (by norm_num) (div_nonneg ht (weightP_nonneg p)))

theorem green_upper (n : ℕ) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, block L (green n) ≤ tail n + ε := by
  obtain ⟨N,_,hh⟩ := rem_small n (Or.inl rfl : 1 = 1 ∨ 1 = 2)
    (by positivity : 0 < ε/3)
  simp only [harmonic_one] at hh
  filter_upwards [hh,eventually_ge_atTop (2*(n+N))] with L hL hl
  have h := block_le L (green_expand n N)
  rw [avg_add,avg_mul,avg_sum] at h
  have he : ∑ i ∈ range N, block L (fun p => gamma p^(2*(n+i))) ≤ tail n := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (finite_tail n N)
    intro i hi
    have := mem_range.mp hi
    simpa only [harmonic_one] using harmonic_even (L:=L) (n:=n+i)
      (by decide : 0 < 1) (by omega)
  linarith

end CubicXY.Grid
