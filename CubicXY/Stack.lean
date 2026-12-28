module

public import CubicXY.HeatSchwarz

/-! Two independent computational layers and trace factorization. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

def stack (A B : Op X) := extendOp (layer X false) A * extendOp (layer X true) B

theorem layers_comm (A B : Op X) :
    Commute (extendOp (layer X false) A) (extendOp (layer X true) B) :=
  disjoint_commute _ _ _ _ (by simp)

theorem stack_one (X : Type) [Fintype X] : stack (1 : Op X) 1 = 1 := by simp [stack]

theorem stack_left (A : Op X) : stack A 1 = extendOp (layer X false) A := by simp [stack]

theorem stack_right (A : Op X) : stack 1 A = extendOp (layer X true) A := by simp [stack]

theorem lift_stack (A : Op X) : lift2 A = stack A 1 + stack 1 A := by
  rw [lift2,Fintype.sum_bool,stack_left,stack_right,add_comm]

theorem stack_adjoint (A B : Op X) : (stack A B)ᴴ = stack Aᴴ Bᴴ := by
  rw [stack,stack,Matrix.conjTranspose_mul,← extend_adj,← extend_adj,← (layers_comm Aᴴ Bᴴ).eq]

theorem stack_mul (A B C D : Op X) :
    stack A B * stack C D = stack (A*C) (B*D) := by
  rw [stack,stack,stack,extend_mul,extend_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (extendOp (layer X true) B),← (layers_comm C B).eq]
  simp only [Matrix.mul_assoc]

theorem stack_action (A B : Op X) (v w : Wave X) :
    stack A B *ᵥ tensorWave v w = tensorWave (A *ᵥ v) (B *ᵥ w) := by
  simp only [stack,← Matrix.mulVec_mulVec,layer_action,ite_true,Bool.false_eq_true,ite_false]

theorem tensor_basis (i : Config (X × Bool)) :
    tensorWave (Pi.single (twins i).1 1) (Pi.single (twins i).2 1) = Pi.single i 1 := by
  funext j
  have h : (twins j).1 = (twins i).1 ∧ (twins j).2 = (twins i).2 ↔ j = i := by
    rw [← Prod.ext_iff,Equiv.apply_eq_iff_eq]
  simp [tensorWave,Pi.single_apply,← ite_and, (and_comm.trans h)]

theorem stack_entry (A B : Op X) (i j : Config (X × Bool)) :
    stack A B i j = A (twins i).1 (twins j).1 * B (twins i).2 (twins j).2 := by
  have h := congrFun (stack_action A B (Pi.single (twins j).1 1) (Pi.single (twins j).2 1)) i
  rw [tensor_basis] at h
  simpa [Matrix.mulVec_single,tensorWave] using h

theorem stack_trace (A B : Op X) : (stack A B).trace = A.trace * B.trace := by
  rw [Matrix.trace,← twins.symm.sum_comp,Fintype.sum_prod_type]
  simp only [Matrix.diag_apply,stack_entry,Equiv.apply_symm_apply,Matrix.trace,Finset.sum_mul,
    Finset.mul_sum]
  rw [sum_comm]

theorem lift_exp (H : Op X) :
    NormedSpace.exp (lift2 H) = stack (NormedSpace.exp H) (NormedSpace.exp H) := by
  rw [lift_stack,stack_left,stack_right,Matrix.exp_add_of_commute _ _ (layers_comm H H),
    ← extend_exp,← extend_exp]
  rfl

theorem lift_herm (h : H.IsHermitian) : (lift2 H).IsHermitian := by
  rw [Matrix.IsHermitian,← lift2_adj,h.eq]

theorem lift_number (X : Type) [Fintype X] :
    numOp (X × Bool) = lift2 (numOp X) := by
  rw [numOp,numOp,Fintype.sum_prod_type,lift2_sum]
  exact sum_congr rfl fun x _ => by rw [lift2_hop]; rfl

end CubicXY.Heat
