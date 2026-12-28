module

public import CubicXY.ExpTangent

/-! Matrix entries of the exponential tangent including coincident eigenvalues. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

def diagR (e : Config X → ℝ) : Op X := diagonal fun i => (e i:ℂ)

theorem exp_diagR (e : Config X → ℝ) :
    NormedSpace.exp (diagR e) = diagR (fun i => exp (e i)) := by
  rw [diagR,diagR,exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp,Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]

theorem diagR_bracket (e : Config X → ℝ) (A : Op X) (i j : Config X) :
    (A * diagR e - diagR e * A) i j = ((e j - e i:ℝ):ℂ) * A i j := by
  rw [diagR,Matrix.sub_apply,mul_diagonal,diagonal_mul,Complex.ofReal_sub]
  ring

theorem dexp_entries (e : Config X → ℝ) (B : Op X) (i j : Config X) :
    dexp (diagR e) B i j = (secant (e i) (e j):ℂ) * B i j := by
  let A : Op X := Matrix.of fun k l => B k l / ((e l-e k:ℝ):ℂ)
  let C := A * diagR e - diagR e * A
  have he (k l) (h : e k ≠ e l) : C k l = B k l := by
    have hf : ((e l-e k:ℝ):ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm h)
    unfold C
    rw [diagR_bracket]
    unfold A
    rw [Matrix.of_apply]
    exact mul_div_cancel₀ _ hf
  have hc : Commute (diagR e) (B-C) := by
    apply Commute.symm
    change _ * diagR e = diagR e * _
    apply sub_eq_zero.mp
    ext k l : 1
    rw [diagR_bracket,Matrix.sub_apply,Matrix.zero_apply]
    by_cases h : e k = e l
    · simp [h]
    simp [he k l h]
  have h := dexp_comm hc
  rw [map_sub,sub_eq_iff_eq_add] at h
  have hd : dexp (diagR e) C =
      A * NormedSpace.exp (diagR e) - NormedSpace.exp (diagR e) * A :=
    dexp_ad _ _
  rw [h,hd,exp_diagR,Matrix.add_apply,diagR_bracket]
  simp only [diagR,diagonal_mul,Matrix.sub_apply]
  by_cases hx : e i = e j
  · have hz : C i j = 0 := by unfold C; rw [diagR_bracket,hx]; simp
    simp [hx,hz]
  rw [he i j hx,sub_self,mul_zero,zero_add,← secant_mul (e i) (e j),Complex.ofReal_mul,
    mul_assoc,← diagR_bracket]
  exact congrArg ((secant (e i) (e j):ℂ) * ·) (he i j hx)

theorem act_dexp {U : Op X} (hu : IsGate U) (H B : Op X) :
    act U (dexp H B) = dexp (act U H) (act U B) := by
  have hh := ((hasDerivAt_id' (0:ℝ)).smul_const B).const_add H
  have hf := ((deriv_exp hh).const_mul Uᴴ).mul_const U
  have hg := deriv_exp ((hh.const_mul Uᴴ).mul_const U)
  simp only [one_smul,zero_smul,add_zero] at hf hg
  have h : (fun x : ℝ => Uᴴ * NormedSpace.exp (H + x • B) * U) =
      fun x => NormedSpace.exp (Uᴴ * (H + x • B) * U) := funext fun x => act_exp hu _
  rw [h] at hf
  exact hf.unique hg

theorem gate_trace {U : Op X} (hu : IsGate U) (B : Op X) : (act U B).trace = B.trace := by
  rw [act,trace_mul_cycle,hu.rev,one_mul]

theorem trace_dexp (hh : H.IsHermitian) (B : Op X) :
    (dexp H B).trace = (NormedSpace.exp H * B).trace := by
  let U : Op X := hh.eigenvectorUnitary
  have hu : IsGate U := hh.eigenvectorUnitary.property.1
  have he : act U H = diagR hh.eigenvalues := by
    have hv : U * diagR hh.eigenvalues * Uᴴ = H := resolve_eq hh
    conv_lhs => rw [act,← hv]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,show Uᴴ*U = 1 from hu,
      one_mul,Matrix.mul_assoc,show Uᴴ*U = 1 from hu,mul_one]
  rw [← gate_trace hu,← gate_trace hu (NormedSpace.exp H * B),act_dexp hu,hu.act_mul,
    act_exp hu,he,exp_diagR]
  simp only [Matrix.trace,Matrix.diag_apply,dexp_entries,secant_same]
  simp only [diagR,diagonal_mul]

namespace Levels

variable (s : Levels H)

theorem mat_dexp (B : Op X) (i j : Config X) :
    s.mat (dexp H B) i j = (secant (s.E i) (s.E j):ℂ) * s.mat B i j := by
  have he : s.mat (dexp H B) = dexp (s.mat H) (s.mat B) := act_dexp s.gate _ _
  rw [he,show s.mat H = diagR s.E from s.energy,dexp_entries]

end Levels

end CubicXY.Heat
