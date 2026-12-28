module

public import CubicXY.FactorTrace

/-! Dyadic trace estimates from the Hilbert-Schmidt square. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {X : Type} [Fintype X] {A B C : Op X} {a b c : ℝ} {n : ℕ}

def periods (n : ℕ) := 2^(n+1)

theorem periods_pos (n : ℕ) : 0 < periods n := by unfold periods; positivity

theorem periods_dbl (n : ℕ) : periods (n+1) = periods n * 2 := pow_succ _ _

def gauge (n : ℕ) (A : Op X) : ℝ := ((A * Aᴴ)^(2^n)).trace.re

theorem trace_flip (A B : Op X) (k : ℕ) : ((A*B)^k).trace = ((B*A)^k).trace := by
  cases k with
  | zero => simp
  | succ k =>
    have he : (A*B)^k * A = A * (B*A)^k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ',Matrix.mul_assoc,ih,pow_succ',Matrix.mul_assoc,
          ← Matrix.mul_assoc B A,Matrix.mul_assoc]
    rw [pow_succ,← Matrix.mul_assoc,he,trace_mul_cycle,← pow_succ']

theorem square_nn (A : Op X) : 0 ≤ gauge 0 A := by
  simp only [gauge,pow_zero,pow_one,trace,diag_apply,Matrix.mul_apply,
    conjTranspose_apply,Complex.star_def,Complex.re_sum]
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  rw [Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem gauge_star (A : Op X) (n : ℕ) : gauge n Aᴴ = gauge n A := by
  unfold gauge
  rw [conjTranspose_conjTranspose,trace_flip]

theorem gauge_up (A : Op X) (n : ℕ) : gauge n (A*Aᴴ) = gauge (n+1) A := by
  unfold gauge
  rw [conjTranspose_mul,conjTranspose_conjTranspose,← sq,← pow_mul,pow_succ']

theorem gauge_up' (A : Op X) (n : ℕ) : gauge n (Aᴴ*A) = gauge (n+1) A := by
  simpa only [conjTranspose_conjTranspose,gauge_star] using gauge_up Aᴴ n

theorem gauge_nonneg (A : Op X) (n : ℕ) : 0 ≤ gauge n A := by
  induction n generalizing A with
  | zero => exact square_nn A
  | succ n ih => rw [← gauge_up]; exact ih _

theorem hs (A B : Op X) :
    2*(A * B).trace.re ≤ gauge 0 A + gauge 0 B := by
  have h := square_nn (A-Bᴴ)
  have ht : (Bᴴ * Aᴴ).trace.re = (A*B).trace.re := by
    rw [← conjTranspose_mul,trace_conjTranspose,Complex.star_def,Complex.conj_re]
  simp only [gauge,pow_zero,pow_one,conjTranspose_sub,conjTranspose_conjTranspose,
    Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re,ht] at h ⊢
  rw [trace_mul_comm Bᴴ B] at h
  linarith

theorem gauge_pair (A B : Op X) (n : ℕ) :
    gauge n (A * B) = (((Aᴴ*A)*(B*Bᴴ))^(2^n)).trace.re := by
  unfold gauge
  rw [conjTranspose_mul,← Matrix.mul_assoc,trace_flip,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (Aᴴ*A)]

theorem dyadic (n : ℕ) :
    (∀ A : Op X, (A^periods n).trace.re ≤ gauge n A) ∧
    (∀ A B : Op X, 2 * gauge n (A*B) ≤ gauge (n+1) A + gauge (n+1) B) := by
  induction n with
  | zero =>
    constructor
    · intro A
      rw [show periods 0 = 2 from rfl,sq]
      linarith [hs A A]
    · intro A B
      rw [gauge_pair,pow_zero,pow_one,← gauge_up' A,← gauge_up B]
      exact hs _ _
  | succ n ih =>
    constructor
    · intro A
      have h := ih.1 (A*A)
      rw [← sq,← pow_mul,mul_comm,← periods_dbl] at h
      rw [sq] at h
      linarith [ih.2 A A]
    · intro A B
      rw [gauge_pair,← gauge_up' A,← gauge_up B]
      exact (mul_le_mul_of_nonneg_left (ih.1 ((Aᴴ*A)*(B*Bᴴ))) (by norm_num : (0:ℝ) ≤ 2)).trans
        (ih.2 _ _)

theorem gauge_mix (n : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hu : gauge n A ≤ c) (hv : gauge n B ≤ c) :
    gauge n ((a:ℂ) • A + (b:ℂ) • B) ≤ c := by
  induction n generalizing A B with
  | zero =>
    have h₁ := hs A Bᴴ
    have h₂ := hs B Aᴴ
    rw [gauge_star] at h₁ h₂
    have h₃ := mul_le_mul_of_nonneg_left hu (mul_nonneg ha ha)
    have h₄ := mul_le_mul_of_nonneg_left hv (mul_nonneg hb hb)
    have h₅ := mul_le_mul_of_nonneg_left
      (show (A*Bᴴ).trace.re + (B*Aᴴ).trace.re ≤ 2*c by linarith) (mul_nonneg ha hb)
    simp only [gauge,pow_zero,pow_one,conjTranspose_add,conjTranspose_smul,Complex.star_def,
      Complex.conj_ofReal,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      trace_add,trace_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] at h₃ h₄ ⊢
    have h₆ : (a+b)^2*c = c := by rw [he,one_pow,one_mul]
    linarith
  | succ n ih =>
    have hm : gauge n (A*Bᴴ) ≤ c := by
      have hg := (dyadic n).2 A Bᴴ
      rw [gauge_star] at hg
      linarith
    have hk : gauge n (B*Aᴴ) ≤ c := by
      rw [← gauge_star,conjTranspose_mul,conjTranspose_conjTranspose]
      exact hm
    rw [← gauge_up,conjTranspose_add]
    simp only [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.add_mul,
      Matrix.smul_mul,Matrix.mul_add,Matrix.mul_smul]
    exact ih (ih (by rw [gauge_up]; exact hu) hk) (ih hm (by rw [gauge_up]; exact hv))

theorem gauge_scale (n : ℕ) (A : Op X) (c : ℝ) :
    gauge n ((c:ℂ) • A) = c^periods n * gauge n A := by
  simp only [gauge,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,smul_pow,trace_smul,smul_eq_mul,← sq,← pow_mul,periods,
    pow_succ' 2 n,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

end CubicXY.Heat
