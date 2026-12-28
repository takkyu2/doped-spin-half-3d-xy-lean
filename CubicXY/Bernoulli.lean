module

public import CubicXY.HotNeutral

/-! Bernoulli factors from sites untouched by a hopping word. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X E : Type} [Fintype X] {A B : Op X} {x : X} {a b m c d : ℝ}

def siteFree (A : Op X) (x : X) :=
  ∀ σ τ, A (toggle x σ) (toggle x τ) = A σ τ

def nBits (S : Finset X) (σ : Config X) : ℝ := ∑ y ∈ S, if σ y then (1:ℝ) else 0

def weighted (A : Op X) (a : ℝ) (S : Finset X) :=
  ∑ σ, exp (a * nBits S σ) * (A σ σ).re

def tilt (A : Op X) (a : ℝ) := weighted A a univ

def coin (a : ℝ) := log (1 + exp a)

theorem nBits_count (σ : Config X) : nBits univ σ = countBits σ := by
  simp [nBits,countBits,deltaBit]

theorem tilt_sub (A B : Op X) (a : ℝ) : tilt (A-B) a = tilt A a - tilt B a := by
  simp only [tilt,weighted,Matrix.sub_apply,Complex.sub_re,mul_sub,Finset.sum_sub_distrib]

theorem weighted_insert {S : Finset X} (hx : x ∉ S) (hf : siteFree A x) (a : ℝ) :
    2 * weighted A a (insert x S) = (1 + exp a) * weighted A a S := by
  let f (σ : Config X) := exp (a * nBits (insert x S) σ) * (A σ σ).re
  have he : 2 * weighted A a (insert x S) = ∑ σ, (f σ + f (toggle x σ)) := by
    rw [sum_add_distrib,show (∑ σ, f (toggle x σ)) = ∑ σ, f σ from Equiv.sum_comp (flipPerm x) f,
      two_mul]
    rfl
  rw [he,weighted,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  have hn (τ : Config X) :
      nBits (insert x S) τ = (if τ x then (1:ℝ) else 0) + nBits S τ := sum_insert hx
  have ho : nBits S (toggle x σ) = nBits S σ := by
    refine sum_congr rfl fun y hy => ?_
    rw [toggle,Function.update_of_ne (show y ≠ x by rintro rfl; contradiction)]
  simp only [f,hf σ σ,hn,ho,show toggle x σ x = !(σ x) by simp [toggle]]
  cases σ x <;> simp [mul_add,exp_add] <;> ring

def adjustment (a : ℝ) := coin a - log 2

theorem tilt_split (U : Finset X) (hf : ∀ x ∈ U, siteFree A x) (a : ℝ) :
    tilt A a = exp (U.card * adjustment a) * weighted A a (univ \ U) := by
  induction U using Finset.induction_on with
  | empty => simp [tilt]
  | @insert x U hx ih =>
    rw [ih (fun y hy => hf y (mem_insert_of_mem hy)),card_insert_of_notMem hx,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add,mul_assoc]
    congr 1
    have hu : univ \ U = insert x (univ \ insert x U) := by
      ext y
      by_cases hy : y = x <;> simp [hy,hx]
    have he := weighted_insert (S := univ \ insert x U) (x := x) (by simp)
      (hf x (mem_insert_self ..)) a
    rw [hu,adjustment,coin,exp_sub,exp_log (by positivity),exp_log (by norm_num : (0:ℝ)<2)]
    linarith

def gapCoin (a b : ℝ) := adjustment a + adjustment b - 2 * adjustment ((a+b)/2)

theorem gap_pos (h : a ≠ b) : 0 < gapCoin a b := by
  have hn : exp (a/2) ≠ exp (b/2) := fun he => h (by linarith [exp_injective he])
  have he (x : ℝ) : exp x = exp (x/2) ^ 2 := by
    rw [sq,← exp_add,show x/2+x/2=x by ring]
  have hg : (1 + exp ((a+b)/2))^2 < (1 + exp a) * (1 + exp b) := by
    rw [he a,he b,add_div,exp_add]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  have hh := log_lt_log (by positivity) hg
  rw [log_pow,log_mul (by positivity) (by positivity),Nat.cast_ofNat] at hh
  unfold gapCoin adjustment coin
  linarith

def benefit (A : Op X) (a b c d : ℝ) : ℝ :=
  exp c * tilt A a + exp d * tilt A b - (2+c+d) * tilt A ((a+b)/2)

theorem benefit_sub (A B : Op X) (a b c d : ℝ) :
    benefit (A-B) a b c d = benefit A a b c d - benefit B a b c d := by
  simp only [benefit,tilt_sub]
  ring

theorem local_gap (U : Finset X) (hf : ∀ x ∈ U, siteFree A x) (ha : EntryPos A)
    (a b c d : ℝ) :
    gapCoin a b * (U.card * tilt A ((a+b)/2)) ≤ benefit A a b c d := by
  have base (x y z : ℝ) (he : x+y-2*z = c+d+U.card*gapCoin a b) :
      gapCoin a b * (U.card * exp z) ≤ exp x + exp y - (2+c+d) * exp z := by
    have ht (u : ℝ) : (u-z+1) * exp z ≤ exp u := by
      have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (u-z)) (exp_pos z).le
      rwa [← exp_add,sub_add_cancel] at hh
    linarith only [ht x,ht y,congrArg (· * exp z) he]
  simp only [benefit,tilt_split U hf,weighted,Finset.mul_sum,← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_le_sum fun σ _ => ?_
  have hh := base (c+U.card*adjustment a+a*nBits (univ \ U) σ)
    (d+U.card*adjustment b+b*nBits (univ \ U) σ)
    (U.card*adjustment ((a+b)/2)+((a+b)/2)*nBits (univ \ U) σ)
    (by unfold gapCoin; ring)
  have hw := mul_le_mul_of_nonneg_right hh (Complex.nonneg_iff.mp (ha σ σ)).1
  simp only [exp_add] at hw
  linarith only [hw]

end CubicXY.Heat
