module

public import CubicXY.Return

/-! Even coefficients of the two test functions, with certified series remainders. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

/-- Exact values of the first six simple-cubic return fractions. -/
theorem six_returns (n : ℕ) (hn : n ≤ 5) :
    walkMoment n = (if n = 0 then 1 else if n = 1 then 1/6 else if n = 2 then 5/72
      else if n = 3 then 155/3888 else if n = 4 then 2485/93312 else 3619/186624) := by
  have counts : returnCount 0 = 1 ∧ returnCount 1 = 6 ∧ returnCount 2 = 90 ∧
      returnCount 3 = 1860 ∧ returnCount 4 = 44730 ∧ returnCount 5 = 1172556 := by
    decide +kernel
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := counts
  interval_cases n <;> norm_num [walkMoment, h0, h1, h2, h3, h4, h5]

namespace Walk

open Finset

/-- Index zero corresponds to the constant term. -/
def lin : ℕ → ℝ
  | 0 => 1/2
  | n+1 => (central (2*n+2) + central (2*n+1))/2

def quad : ℕ → ℝ
  | 0 => 1/4
  | n+1 => (central (2*n+2) + 2*central (2*n+1) + central (2*n))/4

theorem lin_nonneg (n : ℕ) : 0 ≤ lin n := by
  cases n with
  | zero => norm_num [lin]
  | succ n => exact div_nonneg (add_nonneg (central_nonneg _) (central_nonneg _)) (by norm_num)

theorem quad_nonneg (n : ℕ) : 0 ≤ quad n := by
  cases n with
  | zero => norm_num [quad]
  | succ n =>
    rw [quad]
    linarith [central_nonneg (2*n), central_nonneg (2*n+1), central_nonneg (2*n+2)]

theorem lin_le (n : ℕ) (hn : 2 ≤ n) : lin n ≤ central n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [lin]
    linarith [central_anti (show n+1 ≤ 2*n+1 by omega), central_anti (show n+1 ≤ 2*n+2 by omega)]

theorem quad_le (n : ℕ) (hn : 2 ≤ n) : quad n ≤ central n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [quad]
    linarith [central_anti (show n+1 ≤ 2*n by omega),
      central_anti (show n+1 ≤ 2*n+1 by omega), central_anti (show n+1 ≤ 2*n+2 by omega)]

theorem initial_plain :
    ∑ n ∈ range 6, walkMoment n = 27413/20736 := by
  norm_num [sum_range_succ, six_returns]

private theorem central_list :
    central 0 = 1 ∧ central 1 = 1/2 ∧ central 2 = 3/8 ∧ central 3 = 5/16 ∧
    central 4 = 35/128 ∧ central 5 = 63/256 ∧ central 6 = 231/1024 ∧
    central 7 = 429/2048 ∧ central 8 = 6435/32768 ∧ central 9 = 12155/65536 ∧
    central 10 = 46189/262144 := by
  have h : central 0 = 1 := by simp [central]
  have h1 := central_eq 0
  have h2 := central_eq 1
  have h3 := central_eq 2
  have h4 := central_eq 3
  have h5 := central_eq 4
  have h6 := central_eq 5
  have h7 := central_eq 6
  have h8 := central_eq 7
  have h9 := central_eq 8
  have h10 := central_eq 9
  norm_num at *
  constructor
  · exact h
  repeat' first | constructor | linarith

set_option maxHeartbeats 800000 in
theorem initial :
    (∑ n ∈ range 6, lin n * walkMoment n) = 6648816899/10871635968 ∧
    (∑ n ∈ range 6, quad n * walkMoment n) = 76347994535/195689447424 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := central_list
  norm_num [sum_range_succ, lin, quad, six_returns, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]

theorem plain_bound (m : ℕ) :
    ∑ i ∈ range m, walkMoment i ≤ 27413/20736+3/10 := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (f := walkMoment) (s := range m) (t := range (6+m))
    (range_mono (by omega)) (fun i _ _ => nonneg i))
  rw [sum_range_add, initial_plain]
  exact add_le_add le_rfl (tail_bound m).le

theorem series_bound (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ n, 2 ≤ n → a n ≤ central n) (m : ℕ) :
    ∑ i ∈ range m, a i * walkMoment i ≤ (∑ i ∈ range 6, a i * walkMoment i) + 3/110 := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (f := fun i => a i * walkMoment i) (s := range m) (t := range (6+m))
    (range_mono (by omega)) (fun i _ _ => mul_nonneg (ha i) (nonneg i)))
  rw [sum_range_add]
  exact add_le_add le_rfl ((sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hb (6+i) (by omega)) (nonneg _)).trans (weighted_bound m).le)

theorem lin_sum (m : ℕ) :
    ∑ i ∈ range m, lin i * walkMoment i ≤ 612/1000+3/110 := by
  have h := series_bound lin lin_nonneg lin_le m
  rw [initial.1] at h
  linarith

theorem quad_sum (m : ℕ) :
    ∑ i ∈ range m, quad i * walkMoment i ≤ 391/1000+3/110 := by
  have h := series_bound quad quad_nonneg quad_le m
  rw [initial.2] at h
  linarith

theorem moment_summable : Summable walkMoment :=
  summable_of_sum_range_le nonneg plain_bound

theorem sums :
    (∑' n, walkMoment n) ≤ 27413/20736+3/10 ∧
    (∑' n, lin n * walkMoment n) ≤ 612/1000+3/110 ∧
    (∑' n, quad n * walkMoment n) ≤ 391/1000+3/110 :=
  ⟨Real.tsum_le_of_sum_range_le nonneg plain_bound,
   Real.tsum_le_of_sum_range_le (fun n => mul_nonneg (lin_nonneg n) (nonneg n)) lin_sum,
   Real.tsum_le_of_sum_range_le (fun n => mul_nonneg (quad_nonneg n) (nonneg n)) quad_sum⟩

end Walk
end CubicXY
