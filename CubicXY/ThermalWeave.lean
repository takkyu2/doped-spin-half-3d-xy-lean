module

public import CubicXY.CentreTest

/-! Two spectral resolutions, with the sign of the dimensionless generator fixed. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

def weave (U A B : Op X) := (U*A*U*B).trace.re

def cost2 (H U A : Op X) := (U*U*adOp (adOp H A) A).trace.re

def spread (H U A B : Op X) (d : ℝ) :=
  weave U (evolve H d A) (evolve H (-d) B) + weave U (evolve H (-d) A) (evolve H d B)

def extra (d x : ℝ) := exp (2*d*x) + exp (-(2*d*x)) - 2

namespace Levels

variable (s : Levels H) {U V : Op X} {u v : Config X → ℝ}

theorem mat_flow (t : ℝ) :
    s.mat (flow H t) = diagonal (fun i => (exp (t*s.E i) : ℂ)) := by
  rw [flow,s.mat_exp,← Complex.coe_smul,s.mat_smul,s.energy,← diagonal_smul,exp_diagonal]
  congr 1
  funext i
  simp [Pi.coe_exp,Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]

theorem mat_evolve (A : Op X) (t : ℝ) (i j : Config X) :
    s.mat (evolve H t A) i j = (exp (t*(s.E i-s.E j)):ℂ) * s.mat A i j := by
  rw [evolve,s.mat_mul,s.mat_mul,s.mat_flow,s.mat_flow,mul_diagonal,diagonal_mul,
    mul_sub,sub_eq_add_neg,exp_add,Complex.ofReal_mul,neg_mul]
  ring

def halfWeight (q : Option ℕ) (c : ℝ) (i : Config X) :=
  if accepts q (s.N i) then c*exp (1/2*s.E i) else 0

theorem mat_half (q : Option ℕ) (c : ℝ) :
    s.mat (halfState H q c) = diagonal (fun i => (s.halfWeight q c i:ℂ)) := by
  rw [halfState,s.mat_smul,s.mat_mul,s.mat_mask,s.mat_flow,diagonal_mul_diagonal,
    ← diagonal_smul]
  congr 1
  funext i
  by_cases he : accepts q (s.N i) <;> simp [halfWeight,he]

theorem four_trace (hu : s.mat U = diagonal fun i => (u i:ℂ))
    (hv : s.mat V = diagonal fun i => (v i:ℂ)) (A B : Op X) :
    (U*A*V*B).trace.re = ∑ i, ∑ j, u i * v j * (s.mat A i j * s.mat B j i).re := by
  rw [← s.mat_trace,s.mat_mul,s.mat_mul,s.mat_mul,hu,hv,Matrix.trace,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_diagonal,diagonal_mul,mul_right_comm _ (v j:ℂ),mul_assoc (u i:ℂ),mul_comm _ (v j:ℂ),
    real_mul_re,real_mul_re]
  ring

theorem woven (hu : s.mat U = diagonal fun i => (u i:ℂ)) (A B : Op X) :
    weave U A B = ∑ i, ∑ j, u i * u j * (s.mat A i j * s.mat B j i).re :=
  s.four_trace hu hu A B

theorem woven_shift (hu : s.mat U = diagonal fun i => (u i:ℂ)) (A B : Op X) (d : ℝ) :
    weave U (evolve H d A) (evolve H (-d) B) = ∑ i, ∑ j,
      u i * u j * exp (2*d*(s.E i-s.E j)) * (s.mat A i j * s.mat B j i).re := by
  rw [s.woven hu]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [s.mat_evolve,s.mat_evolve,show -d*(s.E j-s.E i) = d*(s.E i-s.E j) by ring,
    mul_mul_mul_comm (a:=(exp (d*(s.E i-s.E j)):ℂ)),← Complex.ofReal_mul,← exp_add,
    real_mul_re,show d*(s.E i-s.E j)+d*(s.E i-s.E j) = 2*d*(s.E i-s.E j) by ring]
  ring

theorem spread_diff (hu : s.mat U = diagonal fun i => (u i:ℂ)) (A B : Op X) (d : ℝ) :
    spread H U A B d - 2*weave U A B =
      ∑ i, ∑ j, u i*u j*extra d (s.E i-s.E j) * (s.mat A i j * s.mat B j i).re := by
  unfold spread
  have he := s.woven_shift hu A B (-d)
  rw [neg_neg] at he
  rw [s.woven_shift hu,he,s.woven hu]
  simp only [Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib,mul_neg,neg_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold extra
  ring

theorem line_square (ha : A.IsHermitian) (i j : Config X) :
    (s.mat A i j * s.mat A j i).re = ‖s.mat A i j‖^2 := by
  have he := s.line_adj A j i
  rw [ha.eq] at he
  rw [he,mul_comm,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

theorem unit_diag : s.mat 1 = diagonal (fun _ => ((1:ℝ):ℂ)) := by
  simp [s.mat_one]

theorem cost2_eq (hu : s.mat U = diagonal fun i => (u i:ℂ)) (ha : A.IsHermitian) :
    cost2 H U A = ∑ i, ∑ j, (u i^2-u j^2)*(s.E i-s.E j)*‖s.mat A i j‖^2 := by
  have hv : s.mat (U*U) = diagonal fun i => ((u i^2:ℝ):ℂ) := by
    rw [s.mat_mul,hu,diagonal_mul_diagonal]
    simp [pow_two]
  have he : cost2 H U A =
      (U*U*adOp H A*1*A).trace.re - (1*adOp H A*(U*U)*A).trace.re := by
    rw [cost2,adOp,mul_sub,trace_sub,Complex.sub_re,mul_one,one_mul,
      ← mul_assoc,← mul_assoc,trace_mul_cycle (U*U) A (adOp H A)]
  rw [he,s.four_trace hv s.unit_diag,s.four_trace s.unit_diag hv]
  simp only [← sum_sub_distrib,adOp,s.mat_ad,mul_one,one_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_assoc ((↑(s.E i-s.E j)):ℂ),real_mul_re,s.line_square ha]
  ring

end Levels

end CubicXY.Heat
