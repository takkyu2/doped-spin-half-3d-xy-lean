module

public import CubicXY.Statement

/-! Cubic lattice returns. A telescoping recurrence replaces the Gaussian estimate. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Walk

open Finset

def term (n k : ℕ) : ℝ := (n.choose k : ℝ) ^ 2 * k.centralBinom

def innerSum (n : ℕ) : ℝ := ∑ k ∈ range (n+1), term n k

def central (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4^n

theorem moment (n : ℕ) :
    walkMoment n = central n * innerSum n / 9^n := by
  unfold walkMoment returnCount central innerSum term
  push_cast
  simp only [Nat.centralBinom_eq_two_mul_choose]
  rw [show (36 : ℝ) = 4*9 by norm_num, mul_pow]
  ring

theorem term_nonneg (n k : ℕ) : 0 ≤ term n k := by
  unfold term
  positivity

theorem inner_nonneg (n : ℕ) : 0 ≤ innerSum n := sum_nonneg fun k _ => term_nonneg n k

theorem central_nonneg (n : ℕ) : 0 ≤ central n := by
  unfold central
  positivity

theorem nonneg (n : ℕ) : 0 ≤ walkMoment n := by
  unfold walkMoment
  positivity

private theorem choose_step (n k : ℕ) :
    ((k:ℝ)+1) * n.choose (k+1) = (n - (k:ℝ)) * n.choose k := by
  by_cases h : k ≤ n
  · have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub h] at e
    linear_combination e
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k + 1),
      Nat.choose_eq_zero_of_lt (by omega : n < k)]
    simp

private theorem choose_prev (n k : ℕ) :
    ((n:ℝ)+1) * n.choose k = (n + 1 - (k:ℝ)) * (n+1).choose k := by
  by_cases h : k ≤ n + 1
  · have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h] at e
    push_cast at e
    linear_combination e
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k),
      Nat.choose_eq_zero_of_lt (by omega : n + 1 < k)]
    simp

private theorem central_step (k : ℕ) :
    ((k:ℝ)+1) * (k+1).centralBinom = 2 * (2*k+1:ℝ) * k.centralBinom := by
  have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ k)
  push_cast at e
  linear_combination e

theorem central_eq (k : ℕ) :
    (2*k+2:ℝ) * central (k+1) = (2*k+1:ℝ) * central k := by
  unfold central
  rw [pow_succ]
  field_simp
  linear_combination 2 * central_step k

private theorem across (n k : ℕ) :
    ((k:ℝ)+1)^3 * term n (k+1) = 2 * (2*k+1:ℝ) * (n - (k:ℝ))^2 * term n k := by
  unfold term
  rw [show ((k:ℝ)+1)^3 * ((n.choose (k+1):ℝ)^2 * (k+1).centralBinom) =
       (((k:ℝ)+1) * n.choose (k+1))^2 * (((k:ℝ)+1) * (k+1).centralBinom) by ring,
       choose_step, central_step]
  ring

private theorem down (n k : ℕ) :
    ((n:ℝ)+1)^2 * term n k = (n + 1 - (k:ℝ))^2 * term (n+1) k := by
  unfold term
  rw [← mul_assoc, ← mul_pow, choose_prev]
  ring

def flux (n k : ℕ) : ℝ := (k:ℝ)^3 * (3*(k:ℝ)-4*n) * term n k

set_option maxHeartbeats 1000000 in
theorem telescope (n k : ℕ) :
    ((n:ℝ)+2)^2 * (((n:ℝ)+2)^2 * term (n+2) k -
      (10*((n:ℝ)+1)*((n:ℝ)+2)+3) * term (n+1) k +
      9*((n:ℝ)+1)^2 * term n k) =
    flux (n+2) (k+1) - flux (n+2) k := by
  unfold flux
  have h := across (n+2) k
  have u := down (n+1) k
  have v := down n k
  push_cast at *
  linear_combination
    -(3*((k:ℝ)+1)-4*((n:ℝ)+2))*h +
    (9*((n:ℝ)+1-k)^2 - (10*((n:ℝ)+1)*((n:ℝ)+2)+3))*u +
    (9*((n:ℝ)+2)^2)*v

private theorem trim (n : ℕ) (m : ℕ) (h : n < m) :
    ∑ k ∈ range m, term n k = innerSum n := by
  symm
  apply sum_subset (range_mono h)
  intro k _ hk
  simp only [mem_range, not_lt] at hk
  simp [term, Nat.choose_eq_zero_of_lt (show n < k by omega)]

/-- Three-term recurrence for the squared trinomial multiplicities. -/
theorem recurrence (n : ℕ) :
    ((n:ℝ)+2)^2 * innerSum (n+2) -
      (10*((n:ℝ)+1)*((n:ℝ)+2)+3) * innerSum (n+1) +
      9*((n:ℝ)+1)^2 * innerSum n = 0 := by
  have h := sum_congr (s₁ := range (n+3)) rfl (fun k _ => telescope n k)
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    trim (n+2) (n+3) (by omega), trim (n+1) (n+3) (by omega), trim n (n+3) (by omega),
    sum_range_sub] at h
  have hz : flux (n+2) (n+3) - flux (n+2) 0 = 0 := by
    simp [flux, term]
  exact (mul_eq_zero.mp (h.trans hz)).resolve_left (by positivity)

theorem inner_ratio (n : ℕ) :
    ((n:ℝ)+2) * innerSum (n+1) ≤ 9*((n:ℝ)+1) * innerSum n := by
  induction n with
  | zero => norm_num [innerSum, term, sum_range_succ, Nat.centralBinom_eq_two_mul_choose]
  | succ n ih =>
    push_cast
    apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)+2)^2 by positivity)
    have hn := inner_nonneg (n+1)
    linear_combination
      ((n:ℝ)+3) * recurrence n +
      (((n:ℝ)+3)*((n:ℝ)+1)) * ih +
      (6*(n:ℝ)+9) * hn

/-- The elementary ratio bound is summable without an integral estimate. -/
theorem ratio (n : ℕ) :
    (2*n+4:ℝ) * walkMoment (n+1) ≤ (2*n+1:ℝ) * walkMoment n := by
  rw [moment, moment, pow_succ]
  field_simp
  have h := mul_le_mul_of_nonneg_left (inner_ratio n) (central_nonneg (n+1))
  linear_combination 2*h + (9*innerSum n)*central_eq n


theorem central_le (n : ℕ) : central (n+1) ≤ central n := by
  apply le_of_mul_le_mul_left _ (show 0 < (2*n+2:ℝ) by positivity)
  linear_combination central_eq n + central_nonneg n

theorem central_anti : Antitone central := antitone_nat_of_succ_le central_le

theorem central_square (n : ℕ) : (3*n+1:ℝ) * central n ^ 2 ≤ 1 := by
  induction n with
  | zero => simp [central]
  | succ n ih =>
    push_cast
    apply le_of_mul_le_mul_left _ (show 0 < (2*n+2:ℝ)^2 by positivity)
    have he := congrArg (fun x : ℝ => x ^ 2) (central_eq n)

    linear_combination (3*(n:ℝ)+4)*he + (2*n+2:ℝ)^2*ih + (n:ℝ)*(sq_nonneg (central n))

theorem scale (n : ℕ) (hn : 2 ≤ n) :
    ((n:ℝ)+1) * walkMoment n ≤ (5/9) * central n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : returnCount 2 = 90 ∧ Nat.centralBinom 2 = 6 := by decide +kernel
    norm_num [walkMoment,central,h.1,h.2]
  | succ n _ ih =>
    push_cast
    apply le_of_mul_le_mul_left _ (show 0 < (2*n+2:ℝ) by positivity)
    linear_combination ((n:ℝ)+1) * ratio n + (2*n+1:ℝ)*ih - (5/9)*central_eq n

/-- Polynomial decay of simple-cubic return fractions, valid from the fourth step. -/
theorem decay (n : ℕ) (hn : 2 ≤ n) :
    9 * (n:ℝ)^3 * walkMoment n ^ 2 < 1 := by
  have hc := central_square n
  have h := pow_le_pow_left₀ (mul_nonneg (by positivity) (nonneg n)) (scale n hn) 2
  have hpos : 25*(n:ℝ)^3 < 3*((n:ℝ)+1)^2*(3*(n:ℝ)+1)*3 := by
    ring_nf
    linarith [show 0 ≤ (n:ℝ)^3 by positivity, show 0 ≤ (n:ℝ)^2 by positivity, Nat.cast_nonneg (α := ℝ) n]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 9*((n:ℝ)+1)^2*(3*n+1:ℝ) by positivity)
  linear_combination
    (81 * (n:ℝ)^3 * (3*n+1:ℝ)) * h + (25*(n:ℝ)^3) * hc + hpos

def tail (n : ℕ) := 2*((n:ℝ)+1) * walkMoment n
def weightedTail (n : ℕ) := ((n:ℝ)+4/3) * central n * walkMoment n

theorem telescope_tail (n : ℕ) :
    walkMoment n ≤ tail n - tail (n+1) := by
  unfold tail
  push_cast
  linear_combination ratio n

theorem telescope_weighted (n : ℕ) :
    central n * walkMoment n ≤ weightedTail n - weightedTail (n+1) := by
  unfold weightedTail
  push_cast
  apply le_of_mul_le_mul_left _ (show 0 < (2*n+4:ℝ) * (2*n+2:ℝ) by positivity)
  have h := mul_le_mul_of_nonneg_left (ratio n) (central_nonneg (n+1))
  have hc := congrArg (fun x => x * walkMoment n) (central_eq n)

  have hz := mul_nonneg (central_nonneg n) (nonneg n)
  linear_combination
    ((n:ℝ)+7/3) * (2*n+2:ℝ) * h + ((n:ℝ)+7/3) * (2*n+1:ℝ) * hc +
    (5/3*(n:ℝ) + 1/3) * hz

theorem tail_bound (m : ℕ) :
    ∑ i ∈ range m, walkMoment (6+i) < 3/10 := by
  have h := Finset.sum_le_sum (s := range m) fun i _ => telescope_tail (6+i)
  have h' : ∑ i ∈ range m, (tail (6+i) - tail (6+(i+1))) =
      tail 6 - tail (6+m) := sum_range_sub' (fun i => tail (6+i)) m
  simp only [← Nat.add_assoc] at h'
  rw [h'] at h
  have hn : 0 ≤ tail (6+m) := mul_nonneg (by positivity) (nonneg _)
  have he : returnCount 5 = 1172556 := by decide +kernel
  have h6 : tail 6 < 3/10 := by
    have r := ratio 5
    norm_num [show walkMoment 5 = 3619/186624 by norm_num [walkMoment,he]] at r
    norm_num [tail]
    linarith
  linarith

theorem weighted_bound (m : ℕ) :
    ∑ i ∈ range m, central (6+i) * walkMoment (6+i) < 3/110 := by
  have h := Finset.sum_le_sum (s := range m) fun i _ => telescope_weighted (6+i)
  have h' : ∑ i ∈ range m, (weightedTail (6+i) - weightedTail (6+(i+1))) =
      weightedTail 6 - weightedTail (6+m) := sum_range_sub' (fun i => weightedTail (6+i)) m
  simp only [← Nat.add_assoc] at h h'
  rw [h'] at h
  have hn : 0 ≤ weightedTail (6+m) :=
    mul_nonneg (mul_nonneg (by positivity) (central_nonneg _)) (nonneg _)
  have he : returnCount 5 = 1172556 ∧ Nat.centralBinom 6 = 924 := by decide +kernel
  have h6 : weightedTail 6 < 3/110 := by
    have r := ratio 5
    norm_num [show walkMoment 5 = 3619/186624 by norm_num [walkMoment,he.1]] at r
    norm_num [weightedTail,central,he.2]
    linarith
  linarith

end CubicXY.Walk
