module

public import CubicXY.Golden
public import CubicXY.Variation

/-! Entrywise domination of complex matrices by positive kernels. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {X : Type} [Fintype X] {A B C : Op X} {a b c : ℝ} {n : ℕ}

open scoped ComplexOrder

theorem one_pos (X : Type) [Fintype X] : EntryPos (1 : Op X) := by
  intro i j
  simp [Matrix.one_apply]
  split <;> simp

theorem zero_pos (X : Type) : EntryPos (0 : Op X) := fun _ _ => le_rfl

omit [Fintype X] in
theorem scale_pos (ha : 0 ≤ a) (h : EntryPos A) : EntryPos (a • A) := by
  intro i j
  rw [Matrix.smul_apply,Complex.real_smul]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨ha,rfl⟩) (h _ _)

omit [Fintype X] in
theorem sum_pos_entries {ι : Type} {F : ι → Op X} {u : Finset ι}
    (h : ∀ i ∈ u, EntryPos (F i)) : EntryPos (∑ i ∈ u, F i) := by
  intro i j
  rw [Matrix.sum_apply]
  exact Finset.sum_nonneg (fun k hk => h k hk _ _)

omit [Fintype X] in
theorem closed_pos : IsClosed {A : Op X | EntryPos A} := by
  simp only [EntryPos,Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)

theorem pow_pos_entries (h : EntryPos A) (n : ℕ) : EntryPos (A^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one_pos X
  | succ n ih => rw [pow_succ]; exact ih.mul h

def Under (A B : Op X) : Prop := EntryPos B ∧ ∀ i j, ‖A i j‖ ≤ (B i j).re

section Domination
variable {D : Op X}

omit [Fintype X] in
theorem under_self (h : EntryPos A) : Under A A := by
  refine ⟨h,fun i j => ?_⟩
  rw [Complex.eq_coe_norm_of_nonneg (h i j)]
  simp

omit [Fintype X] in
theorem Under.inc (h : Under A B) (hd : EntryPos (C-B)) : Under A C := by
  refine ⟨by simpa using hd.add h.1,fun i j => (h.2 i j).trans ?_⟩
  exact sub_nonneg.mp (Complex.nonneg_iff.mp (hd i j)).1

omit [Fintype X] in
theorem Under.add (h : Under A B) (k : Under C D) : Under (A+C) (B+D) :=
  ⟨h.1.add k.1,fun i j => (norm_add_le _ _).trans (add_le_add (h.2 i j) (k.2 i j))⟩

omit [Fintype X] in
theorem Under.scale (h : Under A B) (ha : 0 ≤ a) : Under (a • A) (a • B) := by
  refine ⟨scale_pos ha h.1,fun i j => ?_⟩
  simp only [Matrix.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,Complex.smul_re,
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h.2 i j) ha

theorem Under.mul (h : Under A B) (k : Under C D) : Under (A*C) (B*D) := by
  refine ⟨h.1.mul k.1,fun i j => ?_⟩
  rw [Matrix.mul_apply,Matrix.mul_apply,Complex.re_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  rw [norm_mul,Complex.mul_re,← (Complex.nonneg_iff.mp (h.1 i l)).2,zero_mul,sub_zero]
  exact mul_le_mul (h.2 _ _) (k.2 _ _) (norm_nonneg _)
    (Complex.nonneg_iff.mp (h.1 i l)).1

theorem Under.pow (h : Under A B) (n : ℕ) : Under (A^n) (B^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact under_self (one_pos X)
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Under.trace (h : Under A B) : A.trace.re ≤ B.trace.re := by
  simp only [Matrix.trace,diag_apply,Complex.re_sum]
  exact sum_le_sum fun i _ => (Complex.re_le_norm _).trans (h.2 i i)

end Domination

open scoped Matrix.Norms.Operator in
theorem flow_series (A : Op X) (a : ℝ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ((a • A)^n)) (flow A a) := by
  simpa only [NormedSpace.expSeries_apply_eq,flow] using!
    NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (a • A)

theorem flow_pos (h : EntryPos A) (ha : 0 ≤ a) : EntryPos (flow A a) :=
  closed_pos.mem_of_tendsto (flow_series A a)
    (.of_forall fun _ => sum_pos_entries fun _ _ => scale_pos (by positivity)
      (pow_pos_entries (scale_pos ha h) _))

end CubicXY.Heat
