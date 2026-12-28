module

public import CubicXY.CharMoments

/-! Binomial convolution in two and three coordinates. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Grid

open Walk Finset

variable {n k L d : ℕ}

theorem binom (hk : k ≤ n) :
    (n.choose k : ℝ) = n.factorial / ((k.factorial:ℝ)*(n-k).factorial) := by
  have h (m : ℕ) : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [eq_div_iff (mul_pos (h _) (h _)).ne',← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

theorem middle (n : ℕ) :
    central n = ((2*n).factorial:ℝ) / ((n.factorial:ℝ)^2*4^n) := by
  rw [central,Nat.centralBinom_eq_two_mul_choose,binom (by omega),show 2*n-n = n by omega]
  ring

theorem binom_product (hk : k ≤ n) :
    central k * central (n-k) * (2*n).choose (2*k) = central n * (n.choose k:ℝ)^2 := by
  have h (m : ℕ) : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [middle,middle,middle,binom (by omega),binom hk,Nat.mul_sub,
    show (4:ℝ)^n = 4^k*4^(n-k) by rw [← pow_add,Nat.add_sub_of_le hk]]
  field_simp

def convolution (f : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), f i*oneMoment i*oneMoment (n-i)*n.choose i

theorem convolution_odd (f : ℕ → ℝ) (hn : n%2 ≠ 0) :
    convolution f n = 0 := by
  apply sum_eq_zero
  intro i hi
  have hi' := mem_range.mp hi
  by_cases h : i%2=0
  · simp [oneMoment,show (n-i)%2 ≠ 0 by omega]
  simp [oneMoment,h]

theorem reduce_even (m : ℕ) (F : ℕ → ℝ) (h : ∀ i, F (2*i+1) = 0) :
    ∑ i ∈ range (2*m+1), F i = ∑ i ∈ range (m+1), F (2*i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega,sum_range_succ,sum_range_succ,h,
      add_zero,ih,sum_range_succ (fun i => F (2*i)) (m+1)]
    simp [Nat.mul_add]

theorem convolution_even (f : ℕ → ℝ) (n : ℕ) :
    convolution f (2*n) = central n * ∑ i ∈ range (n+1), (n.choose i:ℝ)^2 * f (2*i) := by
  unfold convolution
  rw [reduce_even _ _ (by intro i; simp [odd_moment]),mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simpa using hi
  rw [even_moment,← Nat.mul_sub,even_moment]
  linear_combination (f (2*i)) * binom_product hi'

theorem convolution_two (n : ℕ) :
    convolution (fun _ => 1) n = ((n/2).centralBinom:ℝ)*oneMoment n := by
  by_cases h : n%2=0
  · obtain ⟨m,rfl⟩ : ∃ m, n=2*m := ⟨n/2,by omega⟩
    rw [convolution_even,even_moment,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    simp only [mul_one]
    have e : ∑ i ∈ range (m+1), (m.choose i:ℝ)^2 = (m.centralBinom:ℝ) := by
      exact_mod_cast ((Nat.sum_range_choose_sq m).trans (Nat.centralBinom_eq_two_mul_choose m).symm)
    rw [e,mul_comm]
  rw [convolution_odd _ h,oneMoment,ite_eq_right h,mul_zero]

def multiplicity (n : ℕ) := ((n/2).centralBinom:ℝ)

theorem convolution_three (n : ℕ) :
    convolution multiplicity (2*n) = central n * innerSum n := by
  rw [convolution_even]
  simp [multiplicity,innerSum,Walk.term]

theorem sum_power {X Y : Type} [Fintype X] [Fintype Y] (u : X → ℝ) (v : Y → ℝ)
    (A B : ℝ) (f : ℕ → ℝ)
    (hu : ∀ k ≤ n, ∑ x, u x^k = A*(f k*oneMoment k))
    (hv : ∀ k ≤ n, ∑ y, v y^k = B*oneMoment k) :
    ∑ x, ∑ y, (u x+v y)^n = A*B*convolution f n := by
  simp_rw [add_pow,show ∀ x, (∑ y, ∑ k ∈ range (n+1),
      u x^k * v y^(n-k) * n.choose k) =
      ∑ k ∈ range (n+1), ∑ y, u x^k * v y^(n-k) * n.choose k from fun _ => sum_comm]
  rw [sum_comm,convolution,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp_rw [← sum_mul,← mul_sum,hv _ (Nat.sub_le n i)]
  rw [← sum_mul,hu i (by simpa using hi)]
  ring

theorem two_sum (hd : 0 < d) (hn : n*d < L+4) :
    ∑ x : Coord L, ∑ y : Coord L, (cosine d x + cosine d y)^n =
      ((L+4:ℕ):ℝ)^2*(multiplicity n*oneMoment n) := by
  rw [sq,show multiplicity n*oneMoment n = convolution (fun _ => 1) n from
    (convolution_two n).symm]
  apply sum_power
  · intro k hk
    rw [one_mul]
    exact cosine_sum hd (lt_of_le_of_lt (Nat.mul_le_mul_right d hk) hn)
  intro k hk
  exact cosine_sum hd (lt_of_le_of_lt (Nat.mul_le_mul_right d hk) hn)

def harmonic (d : ℕ) (p : Site L) :=
  (cosine d p.1 + cosine d p.2.1 + cosine d p.2.2)/3

theorem harmonic_one (p : Site L) : harmonic 1 p = gamma p := by
  simp [harmonic,cosine,gamma,cosP,tone_axis,component]

theorem side_volume (L : ℕ) : volume L = ((L+4:ℕ):ℝ)^3 := by
  simp [volume,Site,Coord,ZMod.card]
  ring

theorem three_sum (hd : 0 < d) (hn : n*d < L+4) :
    block L (fun p => harmonic d p ^ n) = convolution multiplicity n / 3^n := by
  let u (z : Coord L × Coord L) := cosine d z.1 + cosine d z.2
  have h := sum_power (n:=n) u (cosine d (L:=L)) (((L+4:ℕ):ℝ)^2)
    ((L+4:ℕ):ℝ) multiplicity
    (fun k hk => by
      rw [Fintype.sum_prod_type]
      exact two_sum hd (lt_of_le_of_lt (Nat.mul_le_mul_right d hk) hn))
    (fun k hk => cosine_sum hd (lt_of_le_of_lt (Nat.mul_le_mul_right d hk) hn))
  rw [Fintype.sum_prod_type] at h
  rw [block_formula,side_volume]
  simp only [harmonic,Fintype.sum_prod_type,div_pow,← sum_div]
  unfold u at h
  rw [h]
  have : 0 < ((L+4:ℕ):ℝ) := by positivity
  field_simp

theorem harmonic_even (hd : 0 < d) (hn : 2*n*d < L+4) :
    block L (fun p => harmonic d p ^ (2*n)) = walkMoment n := by
  rw [three_sum hd hn,convolution_three,Walk.moment,pow_mul]
  norm_num

theorem harmonic_odd (hd : 0 < d) (hn : (2*n+1)*d < L+4) :
    block L (fun p => harmonic d p ^ (2*n+1)) = 0 := by
  rw [three_sum hd hn,convolution_odd _ (by omega),zero_div]

end CubicXY.Grid
