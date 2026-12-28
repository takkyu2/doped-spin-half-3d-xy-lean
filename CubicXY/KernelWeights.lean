module

public import CubicXY.FilterEntries

/-! Thermal transition weights, detailed balance and the diagonal contribution. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

namespace Levels

variable (s : Levels H) {J : Op X}

def coeff (q : Option ℕ) (i j : Config X) :=
  (if accepts q (s.N i) then secant (s.E i) (s.E j) else 0) / Z H q

theorem coeff_nn (hq : admissible X q) (i j : Config X) : 0 ≤ s.coeff q i j := by
  apply div_nonneg _ (s.positive _ hq).le
  split
  · exact (secant_pos _ _).le
  · exact le_rfl

theorem coeff_eq (q : Option ℕ) (i j : Config X) (he : s.E i = s.E j) :
    s.coeff q i j = s.prob q i := by
  unfold coeff prob raw
  rw [← he,secant_same]

theorem tangent_entry (A : Op X) (q : Option ℕ) (i j : Config X) :
    s.mat (mask X q * dexp H A) i j =
      ((if accepts q (s.N i) then secant (s.E i) (s.E j) else 0:ℝ):ℂ) * s.mat A i j := by
  rw [s.mat_mul,s.mat_mask,diagonal_mul,s.mat_dexp]
  split <;> simp

theorem action_eq (A B : Op X) (q : Option ℕ) :
    action H q A B = ∑ i, ∑ j, s.coeff q i j * (s.mat A i j * s.mat B j i).re := by
  rw [action,← s.mat_trace,s.mat_mul]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Complex.re_sum,Finset.sum_div,
    s.tangent_entry,coeff,mul_assoc,real_mul_re,div_mul_eq_mul_div]

theorem action_square (A : Op X) (q : Option ℕ) :
    action H q Aᴴ A = ∑ i, ∑ j, s.coeff q i j * ‖s.mat A j i‖^2 := by
  rw [s.action_eq]
  simp only [s.line_adj,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

include s in
theorem action_nn (hq : admissible X q) (A : Op X) : 0 ≤ action H q Aᴴ A := by
  rw [s.action_square]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (s.coeff_nn hq _ _) (sq_nonneg _)

theorem eq_number (hc : Commute (numOp X) J) (i j : Config X) (he : s.mat J j i ≠ 0) :
    s.N i = s.N j := by
  have h := congrArg (fun A => s.mat A j i) hc.eq
  rw [mat_mul,mat_mul,s.numbers,diagonal_mul,mul_diagonal,mul_comm] at h
  exact_mod_cast (mul_left_cancel₀ he h).symm

theorem balance (hc : Commute (numOp X) J) (q : Option ℕ) (i j : Config X) :
    s.coeff q i j * (s.E i-s.E j) * ‖s.mat J j i‖^2 =
      (s.prob q i-s.prob q j) * ‖s.mat J j i‖^2 := by
  by_cases hz : s.mat J j i = 0
  · simp [hz]
  unfold coeff prob raw
  rw [s.eq_number hc i j hz,div_mul_eq_mul_div,← sub_div]
  split
  · rw [secant_comm,secant_mul]
  · simp

theorem norm_flip (hj : J.IsHermitian) (i j : Config X) :
    ‖s.mat J i j‖ = ‖s.mat J j i‖ := by
  have h := s.line_adj J i j
  rw [hj.eq] at h
  rw [h,Complex.norm_conj]

theorem delta_flip (T : ℝ) (i j : Config X) : s.delta T j i = -s.delta T i j := by
  unfold delta; ring

end Levels

end CubicXY.Heat
