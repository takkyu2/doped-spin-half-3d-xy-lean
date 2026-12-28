module

public import CubicXY.SpectralTangent
public import CubicXY.OneTransition

/-! First and second derivatives of projected thermal traces. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {f g : ℝ → Op X} {q : Option ℕ}

def trReMap (X : Type) [Fintype X] : Op X →ₗ[ℝ] ℝ where
  toFun A := A.trace.re
  map_add' A B := by rw [trace_add,Complex.add_re]
  map_smul' c A := by rw [trace_smul,Complex.real_smul,real_mul_re,RingHom.id_apply,smul_eq_mul]

theorem deriv_trace (h : HasDerivAt f A a) :
    HasDerivAt (fun x => (f x).trace.re) A.trace.re a :=
  (trReMap X).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt a h

theorem Levels.deriv_Z (s : Levels (f a)) (q : Option ℕ) (h : HasDerivAt f A a) :
    HasDerivAt (fun x => Z (f x) q) (restricted (f a) q * A).trace.re a := by
  have hd := deriv_trace ((deriv_exp h).const_mul (mask X q))
  have he : (mask X q * dexp (f a) A).trace = (restricted (f a) q * A).trace := by
    rw [s.mat_trace_left (s.mat_mask q),s.mat_trace_left (s.mat_restricted q)]
    refine sum_congr rfl fun i _ => ?_
    rw [← s.mat_diag,s.mat_dexp,secant_same,s.mat_diag,raw]
    split <;> simp
  rw [he] at hd
  exact hd

theorem deriv_part (hh : (f a).IsHermitian) (h : HasDerivAt f A a) :
    HasDerivAt (fun x => part (f x)) (NormedSpace.exp (f a) * A).trace.re a := by
  have hd := deriv_trace (deriv_exp h)
  rw [trace_dexp hh] at hd
  exact hd

def action (H : Op X) (q : Option ℕ) (A B : Op X) :=
  (mask X q * dexp H A * B).trace.re / Z H q

theorem Levels.normalized (s : Levels H) (hq : admissible X q) (A : Op X) :
    (restricted H q * A).trace.re = Z H q * (moment (state H q) A).re := by
  rw [s.raw_moment q hq,s.mat_trace_left (s.mat_restricted q),Complex.re_sum]
  simp only [real_mul_re]

theorem Levels.curve (s : Levels (f a)) (hq : admissible X q)
    (h : HasDerivAt f A a) (k : HasDerivAt g B a) :
    HasDerivAt (fun x => (restricted (f x) q * g x).trace.re)
      (Z (f a) q * (action (f a) q A (g a) + (moment (state (f a) q) B).re)) a := by
  have hd := deriv_trace (((deriv_exp h).const_mul (mask X q)).mul k)
  rw [trace_add,Complex.add_re] at hd
  rw [mul_add,← s.normalized hq,action,mul_div_cancel₀ _ (s.positive q hq).ne']
  exact hd

end CubicXY.Heat
