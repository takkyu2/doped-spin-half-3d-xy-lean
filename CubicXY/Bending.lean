module

public import CubicXY.MirrorBoundary

/-! Vectorization, transpose and the projection at both ends of a thermal strip. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

theorem flat_br (v w : Wave (X × Bool)) : br (flatten v) (flatten w) = br v w := by
  rw [flatten,flatten,smul_br,br_smul,starRingEnd_self_apply,← mul_assoc,
    mul_comm _ (conj _),mixer_phase,one_mul,intoRows,intoRows,br_adj,
    conjTranspose_conjTranspose,Matrix.mulVec_mulVec,(mixers_unit X).rev,one_mulVec]

theorem flat_action (A : Op (X × Bool)) (v : Wave (X × Bool)) :
    foldOp A *ᵥ flatten v = flatten (A *ᵥ v) := by
  rw [flatten,Matrix.mulVec_smul,rows_action]
  rfl

theorem flat_ev (A : Op (X × Bool)) (v : Wave (X × Bool)) :
    ev (flatten v) (foldOp A) = ev v A := by
  rw [← br_ev,flat_action,flat_br,br_ev]

theorem asWave_br (A B : Op X) : br (asWave A) (asWave B) = (Aᴴ * B).trace := by
  rw [br,← twins.symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  simp only [asWave,Equiv.apply_symm_apply,Matrix.trace,diag_apply,Matrix.mul_apply,
    conjTranspose_apply,Complex.star_def]

theorem asWave_action (A B U : Op X) :
    stack A B *ᵥ asWave U = asWave (A * U * Bᵀ) := by
  funext i
  rw [Matrix.mulVec,dotProduct,← twins.symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  simp only [stack_entry,asWave,Equiv.apply_symm_apply,Matrix.mul_apply,Finset.sum_mul,
    transpose_apply]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  ring

theorem bend_br (r : Equiv.Perm X) (A B : Op X) :
    br (bend r A) (bend r B) = (Aᴴ * B).trace := by
  rw [bend,bend,asWave_br,conjTranspose_mul,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc,(transfer_gate _).rev,one_mul]

def reverseOp (r : Equiv.Perm X) (A : Op X) := transfer r * Aᵀ * (transfer r)ᴴ

theorem bend_action (r : Equiv.Perm X) (A B U : Op X) :
    stack A B *ᵥ bend r U = bend r (A * U * reverseOp r B) := by
  rw [bend,bend,asWave_action,reverseOp]
  simp only [Matrix.mul_assoc,show (transfer r)ᴴ * transfer r = 1 from transfer_gate r,mul_one]

theorem bend_smul (r : Equiv.Perm X) (z : ℂ) (A : Op X) :
    bend r (z • A) = z • bend r A := by
  funext i
  rw [bend,Matrix.smul_mul,asWave,Matrix.smul_apply]
  rfl

theorem bend_add (r : Equiv.Perm X) (A B : Op X) :
    bend r (A + B) = bend r A + bend r B := by
  funext i
  rw [bend,add_mul,asWave,Matrix.add_apply]
  rfl

theorem mask_self (X : Type) [Fintype X] (q : Option ℕ) :
    mask X q * mask X q = mask X q := by
  cases q with
  | none => simp [mask]
  | some n =>
    rw [mask,diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp

theorem mask_adj (X : Type) [Fintype X] (q : Option ℕ) : (mask X q)ᴴ = mask X q := by
  cases q with
  | none => simp [mask]
  | some n =>
    ext i j : 1
    by_cases h : i = j
    · subst j
      simp [mask,conjTranspose_apply,apply_ite (starRingEnd ℂ)]
    simp [mask,conjTranspose_apply,h,Ne.symm h]

theorem Levels.mask_move (s : Levels H) (q : Option ℕ) : Commute (mask X q) H := by
  apply s.mat_inj
  rw [s.mat_mul,s.mat_mul,s.mat_mask,s.energy,diagonal_mul_diagonal,diagonal_mul_diagonal]
  simp only [mul_comm]

theorem flow_join (A : Op X) (a b : ℝ) : flow A a * flow A b = flow A (a+b) := by
  rw [flow,flow,flow,add_smul,Matrix.exp_add_of_commute]
  exact ((Commute.refl A).smul_left a).smul_right b

theorem reverse_flow (r : Equiv.Perm X) (h : reverseOp r A = A) (b : ℝ) :
    reverseOp r (flow A b) = flow A b := by
  have he : SemiconjBy (transfer r) Aᵀ A := by
    have hh := congrArg (· * transfer r) h
    simpa only [SemiconjBy,reverseOp,Matrix.mul_assoc,show (transfer r)ᴴ * transfer r = 1 from
      transfer_gate r,mul_one] using hh
  have hv : transfer r * NormedSpace.exp (b • Aᵀ) = flow A b * transfer r :=
    (he.smul_right b).exp_right.eq
  rw [reverseOp,flow,← Matrix.exp_transpose,transpose_smul,hv,Matrix.mul_assoc,(transfer_gate r).rev,mul_one]
  rfl

theorem stack_flow (H : Op X) (a : ℝ) :
    flow (lift2 H) a = stack (flow H a) (flow H a) := by
  simp only [flow,← lift_exp,← Complex.coe_smul, lift2_smul]

theorem strip (s : Levels H) (r : Equiv.Perm X) (h : reverseOp r H = H)
    (q : Option ℕ) (a : ℝ) :
    flow (lift2 H) a *ᵥ boundary r q = bend r (mask X q * flow H (a+a)) := by
  have he : Commute (flow H a) (mask X q) := ((s.mask_move q).symm.smul_left a).exp_left
  rw [stack_flow,boundary,bend_action,reverse_flow _ h,he.eq,Matrix.mul_assoc,flow_join]

theorem strip_trace (s : Levels H) (r : Equiv.Perm X) (h : reverseOp r H = H)
    (q : Option ℕ) :
    ev (boundary r q) (flow (lift2 H) (1/2)) = (Z H q : ℂ) := by
  rw [← br_ev,strip s r h,show (1/2:ℝ)+1/2 = 1 by norm_num,boundary,bend_br,mask_adj,
    ← Matrix.mul_assoc,mask_self,flow,one_smul]
  exact s.real_trace q

theorem Levels.selfadjoint (s : Levels H) : H.IsHermitian := by
  apply s.mat_inj
  rw [s.mat_adj,s.energy]
  simp

theorem strip_mass (s : Levels H) (r : Equiv.Perm X) (h : reverseOp r H = H)
    (q : Option ℕ) :
    mass (flow (lift2 H) (1/4) *ᵥ boundary r q) = Z H q := by
  have hh : (flow (lift2 H) (1/4))ᴴ = flow (lift2 H) (1/4) := by
    have he : (lift2 H)ᴴ = lift2 H := lift_herm s.selfadjoint
    rw [flow,← Matrix.exp_conjTranspose,conjTranspose_smul,he,star_trivial]
  apply Complex.ofReal_injective
  rw [← br_self,br_adj,hh,Matrix.mulVec_mulVec,flow_join,
    show (1/4:ℝ)+1/4=1/2 by norm_num,br_ev,strip_trace s r h]

end CubicXY.Heat
