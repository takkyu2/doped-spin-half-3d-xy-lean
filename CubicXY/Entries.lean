module

public import CubicXY.Levels

/-! Matrix elements in a joint eigenbasis of the energy and count. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

namespace Levels

variable (s : Levels H)

def U : Op X := s.herm.eigenvectorUnitary
def vec := mode s.herm
def mat (A : Op X) := act s.U A

theorem unit (i : Config X) : mass (s.vec i) = 1 := mode_unit _ _
theorem gate : IsGate s.U := s.herm.eigenvectorUnitary.property.1
theorem complete : Complete s.vec := mode_complete s.herm

theorem U_apply (i j : Config X) : s.U i j = s.vec j i := by
  rw [U,IsHermitian.eigenvectorUnitary_apply]; rfl

theorem mat_entry (A : Op X) (i j : Config X) :
    s.mat A i j = br (s.vec i) (A *ᵥ s.vec j) := by
  rw [mat,act,Matrix.mul_assoc]
  simp only [Matrix.mul_apply,br,Matrix.mulVec,dotProduct,
    Matrix.conjTranspose_apply,Complex.star_def,U_apply]

theorem mat_diag (A : Op X) (i : Config X) : s.mat A i i = ev (s.vec i) A :=
  s.mat_entry A i i

theorem mat_inj : Function.Injective s.mat := by
  have he (B) : act s.Uᴴ (s.mat B) = B := by
    rw [mat,← act_comp,s.gate.rev]
    simp [act]
  intro C D h
  rw [← he C,h,he]

theorem mat_eq (A B : Op X) : s.mat A = s.mat B ↔ A = B := s.mat_inj.eq_iff
theorem mat_add (A B : Op X) : s.mat (A+B) = s.mat A + s.mat B := act_add _ _ _
theorem mat_sub (A B : Op X) : s.mat (A-B) = s.mat A - s.mat B := act_sub _ _ _
theorem mat_mul (A B : Op X) : s.mat (A*B) = s.mat A * s.mat B := s.gate.act_mul _ _
theorem mat_adj (A : Op X) : s.mat Aᴴ = (s.mat A)ᴴ := act_adj _ _
theorem mat_smul (c : ℂ) (A : Op X) : s.mat (c • A) = c • s.mat A := act_smul _ _ _
theorem mat_one : s.mat 1 = 1 := s.gate.one
theorem mat_exp (A : Op X) : s.mat (NormedSpace.exp A) = NormedSpace.exp (s.mat A) :=
  act_exp s.gate A
theorem mat_trace (A : Op X) : (s.mat A).trace = A.trace := by
  rw [mat,act,trace_mul_cycle,s.gate.rev,one_mul]

theorem column (i j : Config X) : br (s.vec i) (s.vec j) = (1 : Op X) i j := by
  rw [← s.mat_one,s.mat_entry,one_mulVec]

theorem diag_of {f : Config X → ℂ} (h : ∀ i, A *ᵥ s.vec i = f i • s.vec i) :
    s.mat A = diagonal f := by
  ext i j : 1
  rw [mat_entry,h,br_smul,s.column,Matrix.one_apply,diagonal_apply]
  split
  · rename_i he; rw [he,mul_one]
  · rw [mul_zero]

theorem energy : s.mat H = diagonal (fun i => (s.E i:ℂ)) := s.diag_of s.eig

theorem numbers : s.mat (numOp X) = diagonal (fun i => (s.N i:ℂ)) := by
  apply s.diag_of
  intro i
  simpa only [vec,Int.cast_natCast] using (s.fixed i).eigen

theorem count_bound (i : Config X) : s.N i ≤ Fintype.card X := by
  exact_mod_cast ((s.fixed i).bounds (s.unit i)).2

theorem line_adj (A : Op X) (i j : Config X) :
    s.mat Aᴴ i j = conj (s.mat A j i) := by
  rw [mat_adj,Matrix.conjTranspose_apply,Complex.star_def]

theorem mat_ad (A : Op X) (i j : Config X) :
    s.mat (H*A-A*H) i j = ((s.E i - s.E j : ℝ):ℂ) * s.mat A i j := by
  rw [mat_sub,mat_mul,mat_mul,s.energy,Matrix.sub_apply,diagonal_mul,mul_diagonal,
    Complex.ofReal_sub]
  ring

theorem mat_norm (A : Op X) (i : Config X) :
    (ev (s.vec i) (Aᴴ*A)).re = ∑ j, ‖s.mat A j i‖^2 := by
  rw [← mat_diag,s.mat_mul,Matrix.mul_apply,Complex.re_sum]
  simp only [s.line_adj,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

theorem mat_trace_left {f : Config X → ℂ} (h : s.mat A = diagonal f) (B : Op X) :
    (A*B).trace = ∑ i, f i * ev (s.vec i) B := by
  rw [← s.mat_trace,s.mat_mul,h]
  simp only [Matrix.trace,diag_apply,diagonal_mul,s.mat_diag]

theorem mat_trace_diag {f : Config X → ℂ} (h : s.mat A = diagonal f) :
    A.trace = ∑ i, f i := by
  rw [← s.mat_trace,h,trace_diagonal]

end Levels

end CubicXY.Heat
