module

public import CubicXY.Masks

/-! The single-sector variational lower bound, including the endpoints. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

def state (H : Op X) (q : Option ℕ) : Table X :=
  fun w => (restricted H q * wordOp w).trace / (restricted H q).trace

theorem state_all (H : Op X) : state H none = law H := by
  funext w
  simp [state,restricted,mask,law]

theorem moment_state (H A : Op X) (q : Option ℕ) :
    moment (state H q) A = (restricted H q * A).trace / (restricted H q).trace := by
  conv_rhs => rw [matrix_expansion A]
  simp only [moment,state,Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,
    Finset.sum_div,mul_div_assoc]

namespace Levels

variable (s : Levels H) {q : Option ℕ}

def prob (q : Option ℕ) (i : Config X) : ℝ := s.raw q i / Z H q

theorem mixture (hq : admissible X q) : Mixture (state H q) (s.prob q) s.vec := by
  refine ⟨s.complete,fun i => div_nonneg (s.raw_nonneg q _) (s.positive q hq).le,?_,fun A => ?_⟩
  · simp only [prob,← Finset.sum_div,s.sum_raw,div_self (s.positive q hq).ne']
  rw [moment_state,s.real_trace,s.mat_trace_left (s.mat_restricted q)]
  simp only [prob,Complex.ofReal_div,Finset.sum_div,div_mul_eq_mul_div]

include s in
theorem ensemble (hq : admissible X q) : state H q ∈ ensembles X := by
  have hm := s.mixture hq
  have he : state H q = ∑ i, s.prob q i • pureMoments (s.vec i) := by
    funext w
    rw [state,s.real_trace,s.mat_trace_left (s.mat_restricted q)]
    simp only [prob,Complex.ofReal_div,Finset.sum_div,div_mul_eq_mul_div,Finset.sum_apply,
      Pi.smul_apply,pureMoments,Complex.real_smul]
  rw [he]
  exact convex_closedConvexHull.sum_mem (fun _ _ => hm.2.1 _) hm.2.2.1
    (fun i _ => pure_ensemble (s.unit i))

theorem energy_value (i : Config X) : ev (s.vec i) H = (s.E i:ℂ) := by
  rw [← s.mat_diag,s.energy,diagonal_apply_eq]

theorem prob_log (hq : admissible X q) (i : Config X) :
    negMulLog (s.prob q i) + s.prob q i * s.E i = s.prob q i * log (Z H q) := by
  by_cases h : accepts q (s.N i)
  · have he : log (s.prob q i) = s.E i - log (Z H q) := by
      rw [prob,raw,ite_eq_left h,log_div (exp_pos _).ne' (s.positive q hq).ne',log_exp]
    unfold negMulLog
    rw [he]
    ring
  simp [prob,raw,h]

include s in
theorem trial (hq : admissible X q) :
    log (Z H q) ≤ entropy (state H q) + (moment (state H q) H).re := by
  have hm := s.mixture hq
  have he := congrArg (· * log (Z H q)) hm.2.2.1
  rw [Finset.sum_mul,one_mul] at he
  refine le_trans ?_ (add_le_add_left (hm.le (s.ensemble hq)) _)
  rw [hm.2.2.2,Complex.re_sum,ent,← Finset.sum_add_distrib]
  simpa only [s.energy_value,← Complex.ofReal_mul,Complex.ofReal_re,s.prob_log hq]
    using he.symm.le

include s in
theorem neutral (hq : admissible X q) (w : Word X) (hw : diff w ≠ 0) : state H q w = 0 := by
  have h := (s.mixture hq).2.2.2 (wordOp w)
  rw [(show Rep (state H q) from ensemble_family (s.ensemble hq)).word] at h
  rw [h]
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((s.fixed i).neutral w hw)

end Levels

end CubicXY.Heat
