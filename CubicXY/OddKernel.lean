module

public import CubicXY.KernelWeights
public import CubicXY.PackLines

/-! Positive transition spectrum and a uniform comparison with static response. -/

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

variable (s : Levels H) {J : Op X} {f : ℝ → ℝ}

def average (q : Option ℕ) (T : ℝ) (J : Op X) (f : ℝ → ℝ) :=
  ∑ i, ∑ j, s.prob q i * ‖s.mat J j i‖^2 * f (s.delta T i j)

theorem avg_odd (hT : 0 < T) (hj : J.IsHermitian) (hc : Commute (numOp X) J)
    (q : Option ℕ) (hf : Function.Odd f) :
    2*s.average q T J f = ∑ i, ∑ j, s.coeff q i j * ‖s.mat J j i‖^2 *
      (s.delta T i j * f (s.delta T i j)) / T := by
  have h : s.average q T J f = ∑ i, ∑ j, -(s.prob q j * ‖s.mat J j i‖^2 * f (s.delta T i j)) := by
    rw [average,sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [s.delta_flip T i j,hf,s.norm_flip hj i j,mul_neg]
  rw [two_mul,show s.average q T J f + s.average q T J f =
      s.average q T J f + _ from congrArg (s.average q T J f + ·) h]
  unfold average
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sub_eq_add_neg,← sub_mul,← sub_mul,← s.balance hc,delta]
  field_simp

theorem limit_kernel {x : ℝ} (hν : 0 < ν) : x * Lines.kernel ν x ≤ 1 := by
  rw [Lines.kernel,← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

theorem odd_kernel (ν : ℝ) : Function.Odd (Lines.kernel ν) := by
  intro x
  rw [Lines.kernel,Lines.kernel,neg_sq,neg_div]

theorem static_le (hT : 0 < T) (hν : 0 < ν) (hq : admissible X q)
    (hj : J.IsHermitian) (hc : Commute (numOp X) J) :
    2*s.average q T J (Lines.kernel ν) ≤ action H q J J / T := by
  have he := s.action_square J q
  rw [hj.eq] at he
  rw [s.avg_odd hT hj hc q (odd_kernel _),he]
  simp only [Finset.sum_div]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ hT.le
  exact mul_le_of_le_one_right (mul_nonneg (s.coeff_nn hq i j) (sq_nonneg _)) (limit_kernel hν)

theorem abs_odd (hf : Function.Odd f) (x : ℝ) : |x| * f |x| = x * f x := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  rw [abs_of_nonpos hx,hf,neg_mul_neg]

theorem spectral (hT : 0 < T) (hq : admissible X q)
    (hj : J.IsHermitian) (hc : Commute (numOp X) J) {V : ℝ} (hV : 0 < V) :
    ∃ l : Lines, ∀ f : ℝ → ℝ, Function.Odd f →
      ∑ i, l.weight i * f (l.gap i) = s.average q T J f / V := by
  let g (p : Config X × Config X) := |s.delta T p.1 p.2|
  let w (p : Config X × Config X) :=
    s.coeff q p.1 p.2 * ‖s.mat J p.2 p.1‖^2 * g p / (2*T*V)
  obtain ⟨l,hl⟩ := pack_lines g w (fun _ => abs_nonneg _)
    (fun i => div_nonneg (mul_nonneg (mul_nonneg (s.coeff_nn hq _ _) (sq_nonneg _))
      (abs_nonneg _)) (by positivity))
  refine ⟨l,fun f hf => ?_⟩
  rw [hl,Fintype.sum_prod_type,show s.average q T J f/V = 2*s.average q T J f/(2*V) by ring,
    s.avg_odd hT hj hc q hf]
  simp only [Finset.sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [g,w,div_mul_eq_mul_div,mul_assoc,abs_odd hf]
  ring

end Levels

end CubicXY.Heat
