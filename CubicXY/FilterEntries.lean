module

public import CubicXY.ThermalKernel
public import CubicXY.FiniteHeat

/-! The current resolvent has a unique solution at every positive frequency. -/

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

variable (s : Levels H)

theorem mat_onto : Function.Surjective s.mat := by
  intro B
  refine ⟨act s.Uᴴ B,?_⟩
  rw [mat,← act_comp,show s.Uᴴ * s.U = 1 from s.gate]
  simp [act]

def delta (T : ℝ) (i j : Config X) := T * (s.E i-s.E j)

theorem physical (h : A = -((T:ℝ):ℂ) • H) (B : Op X) (i j : Config X) :
    s.mat (adOp A B) j i = (s.delta T i j:ℂ) * s.mat B j i := by
  rw [h,smul_ad,s.mat_smul,Matrix.smul_apply,smul_eq_mul,adOp,s.mat_ad,delta,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_sub]
  ring

theorem repeat_physical (h : A = -(T:ℂ) • H) (B : Op X) (n : ℕ) (i j : Config X) :
    s.mat ((adOp A)^[n] B) j i = (s.delta T i j:ℂ)^n * s.mat B j i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',s.physical h,ih,pow_succ',mul_assoc]

def denominator (A : Op X) (ν : ℝ) (Y : Op X) := adOp A (adOp A Y) + ((ν^2:ℝ):ℂ) • Y

theorem by_entry (h : A = -(T:ℂ) • H) (Y : Op X) (ν : ℝ) (i j : Config X) :
    s.mat (denominator A ν Y) j i =
      ((s.delta T i j ^ 2 + ν^2:ℝ):ℂ) * s.mat Y j i := by
  rw [denominator,s.mat_add,s.mat_smul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    s.physical h,s.physical h,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow]
  ring

include s in
theorem invertible (h : A = -(T:ℂ) • H) (hν : 0 < ν) :
    Function.Bijective (denominator A ν) := by
  have hp (i j) : ((s.delta T i j ^ 2 + ν^2:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < s.delta T i j ^ 2 + ν^2 by positivity).ne'
  constructor
  · intro B C he
    apply s.mat_inj
    ext j i : 1
    apply mul_left_cancel₀ (hp i j)
    rw [← s.by_entry h,he,s.by_entry h]
  intro B
  obtain ⟨C,hC⟩ := s.mat_onto (Matrix.of fun j i => s.mat B j i / ((s.delta T i j ^ 2 + ν^2:ℝ):ℂ))
  refine ⟨C,s.mat_inj ?_⟩
  ext j i : 1
  rw [s.by_entry h,hC,Matrix.of_apply,mul_div_cancel₀ _ (hp i j)]

theorem filtered (h : A = -(T:ℂ) • H) (hν : 0 < ν) (B : Op X) (i j : Config X) :
    s.mat (thermalFilter A B ν) j i = (Lines.kernel ν (s.delta T i j):ℂ) * s.mat B j i := by
  have he : denominator A ν (thermalFilter A B ν) = adOp A B :=
    Function.rightInverse_invFun (s.invertible h hν).2 (adOp A B)
  have hn : ((s.delta T i j ^ 2 + ν^2:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < s.delta T i j ^ 2 + ν^2 by positivity).ne'
  apply mul_left_cancel₀ hn
  rw [← s.by_entry h,he,s.physical h,Lines.kernel,Complex.ofReal_div,← mul_assoc,
    mul_div_cancel₀ _ hn]

end Levels

theorem physical_gen (hT : 0 < T) (t μ : ℝ) (L : ℕ) :
    hamiltonian t μ L = -(T:ℂ) • gen t T μ L := by
  rw [gen,smul_smul,neg_mul_neg,← Complex.ofReal_mul,mul_inv_cancel₀ hT.ne',
    Complex.ofReal_one,one_smul]

end CubicXY.Heat
