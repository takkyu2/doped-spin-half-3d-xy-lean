module

public import CubicXY.Moments
public import CubicXY.Series

/-! Exact trigonometric moments at every sufficiently large side. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Grid

open Finset Walk

variable {L d i j n : ℕ}

/-- A single coordinate at harmonic d. -/
def cosine (d : ℕ) (z : Coord L) := (ZMod.stdAddChar ((d:Coord L)*z)).re

def oneMoment (n : ℕ) : ℝ := if n % 2 = 0 then central (n/2) else 0

theorem even_moment (n : ℕ) : oneMoment (2*n) = central n := by
  simp [oneMoment]

theorem odd_moment (n : ℕ) : oneMoment (2*n+1) = 0 := by
  rw [oneMoment,ite_eq_right (by omega)]

theorem char_sum (k : Coord L) :
    ∑ z, ZMod.stdAddChar (k*z) = if k = 0 then ((L+4:ℕ):ℂ) else 0 := by
  split
  · rename_i h
    simp [h,Coord,ZMod.card]
  · rename_i h
    by_contra hn
    apply h
    apply ZMod.injective_stdAddChar
    apply mul_right_cancel₀ hn
    rw [AddChar.map_zero_eq_one,one_mul,mul_sum]
    simp only [← AddChar.map_add_eq_mul]
    exact (sum_congr rfl fun z _ => congrArg ZMod.stdAddChar
      (show k+k*z = k*(1+z) by ring)).trans
        (Equiv.sum_comp (Equiv.addLeft 1) (fun z => ZMod.stdAddChar (k*z)))

theorem char_pair (hd : 0 < d) (hi : i*d < L+4) (hj : j*d < L+4) :
    ∑ z : Coord L, ZMod.stdAddChar ((d:Coord L)*z)^i *
          (conj (ZMod.stdAddChar ((d:Coord L)*z)))^j =
        if i = j then ((L+4:ℕ):ℂ) else 0 := by
  have he : ((i*d:ℕ):Coord L) - ((j*d:ℕ):Coord L) = 0 ↔ i = j := by
    rw [sub_eq_zero]
    constructor
    · intro h
      have e := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at e
      exact Nat.eq_of_mul_eq_mul_right hd e
    · rintro rfl; rfl
  have eq := char_sum (((i*d:ℕ):Coord L)-((j*d:ℕ):Coord L))
  simp only [he] at eq
  rw [← eq]
  apply sum_congr rfl
  intro z _
  rw [← AddChar.map_neg_eq_conj,← AddChar.map_nsmul_eq_pow,← AddChar.map_nsmul_eq_pow,
    ← AddChar.map_add_eq_mul,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  congr 1
  ring

theorem char_moment (hd : 0 < d) (hn : n*d < L+4) :
    ∑ z : Coord L, (2*(cosine d z : ℂ))^n =
      if n%2 = 0 then ((L+4:ℕ):ℂ) * (n.choose (n/2) : ℂ) else 0 := by
  have e (z : Coord L) : 2*(cosine d z : ℂ) =
      ZMod.stdAddChar ((d:Coord L)*z) + conj (ZMod.stdAddChar ((d:Coord L)*z)) := by
    rw [Complex.add_conj,cosine]
    push_cast
    rfl
  simp_rw [e,add_pow]
  rw [sum_comm]
  have hc (k : ℕ) (hk : k ∈ range (n+1)) :=
    char_pair (L:=L) hd (lt_of_le_of_lt (Nat.mul_le_mul_right d (show k ≤ n by
      simpa using hk)) hn) (lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.sub_le n k)) hn)
  split
  · rename_i h
    rw [sum_eq_single_of_mem (n/2) (by simp; omega),← sum_mul,hc _ (by simp; omega),
      ite_eq_left (by omega)]
    intro k hk hkn
    rw [← sum_mul,hc k hk,ite_eq_right (by omega),zero_mul]
  · rename_i h
    exact sum_eq_zero fun k hk => by rw [← sum_mul,hc k hk,ite_eq_right (by omega),zero_mul]

theorem cosine_sum (hd : 0 < d) (hn : n*d < L+4) :
    ∑ z : Coord L, cosine d z ^ n = ((L+4:ℕ):ℝ) * oneMoment n := by
  have h := char_moment hd hn
  simp_rw [mul_pow] at h
  rw [← mul_sum] at h
  apply Complex.ofReal_injective
  push_cast
  rw [oneMoment]
  split
  · rename_i he
    rw [ite_eq_left he] at h
    have hh : n = 2*(n/2) := by omega
    have hc : (n/2).centralBinom = n.choose (n/2) := by
      rw [Nat.centralBinom_eq_two_mul_choose,← hh]
    have h4 : (4:ℂ)^(n/2) = 2^n := by rw [show (4:ℂ) = 2^2 by norm_num,← pow_mul,← hh]
    rw [central,hc]
    push_cast
    rw [h4]
    push_cast at h
    field_simp
    linear_combination h
  · rename_i he
    rw [ite_eq_right he] at h
    simp only [Complex.ofReal_zero,mul_zero]
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero n (by norm_num))

end CubicXY.Grid
