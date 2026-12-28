module

public import CubicXY.LocalAlgebra

/-! Density matrices and complete families of states. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Real Finset
open scoped ComplexOrder

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {m n : Table X} {H A B : Op X}

def data (m : Table X) : Op X := Matrix.of fun i j => m (matrixWord j i)

def diagTable (A : Op X) : Table X := fun w => (A * wordOp w).trace

theorem data_diag (A : Op X) : data (diagTable A) = A := by
  ext i j
  simp [data,diagTable,trace,Matrix.mul_apply,unit_entry,ite_and]

theorem moment_eq (m : Table X) (A : Op X) : moment m A = (data m * A).trace := by
  simp only [moment,trace,diag_apply,Matrix.mul_apply,data,of_apply]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem table_eq (h : Rep m) : diagTable (data m) = m := by
  funext w
  rw [diagTable,← moment_eq,h.word]

theorem data_pos (h : Rep m) : (data m).PosSemidef := by
  obtain ⟨ψ,rfl⟩ := h
  let F : Op X := (Matrix.of ψ)ᵀ
  have he : data (family ψ) = F * Fᴴ := by
    ext i j
    simp [data,family_gram,unit_entry,ite_and,F,Matrix.mul_apply,mul_comm]
  rw [he]
  exact posSemidef_self_mul_conjTranspose F

theorem diag_rep (h : A.PosSemidef) : Rep (diagTable A) := by
  let k := h.isHermitian
  have hx : diagTable A = ∑ i, k.eigenvalues i • pureMoments (mode k i) := by
    funext w
    simp only [diagTable,Finset.sum_apply,Pi.smul_apply,pureMoments,Complex.real_smul]
    conv_lhs => rw [← resolve_eq k, trace_resolve]
  rw [hx]
  exact Rep.sum (fun i => (rep_pure _).scale (h.eigenvalues_nonneg i))

theorem data_tr (h : m ∈ ensembles X) : (data m).trace = 1 := by
  have he := congrFun (table_eq (ensemble_family h)) []
  simpa [diagTable,wordOp,ensemble_empty h] using he

theorem data_split (m n : Table X) (a b : ℝ) :
    data (a • m + b • n) = (a:ℂ) • data m + (b:ℂ) • data n := by
  ext
  simp [data,Complex.real_smul]

def Complete (ψ : ι → Wave X) : Prop :=
  (∀ i, mass (ψ i) = 1) ∧ ∀ A, ∑ i, ev (ψ i) A = A.trace

theorem mode_complete (h : H.IsHermitian) : Complete (mode h) := by
  refine ⟨mode_unit h,fun A => ?_⟩
  simpa [resolve_one] using (trace_resolve h (fun _ => 1) A).symm

def Mixture (m : Table X) (p : ι → ℝ) (ψ : ι → Wave X) : Prop :=
  Complete ψ ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
  ∀ A, moment m A = ∑ i, (p i:ℂ) * ev (ψ i) A

theorem own_mixture (h : m ∈ ensembles X) :
    let k := (data_pos (ensemble_family h)).isHermitian
    Mixture m k.eigenvalues (mode k) := by
  let k := (data_pos (ensemble_family h)).isHermitian
  refine ⟨mode_complete k, (data_pos (ensemble_family h)).eigenvalues_nonneg,?_,fun A => ?_⟩
  · have he := trace_resolve_one k (fun i => (k.eigenvalues i : ℂ))
    rw [resolve_eq,data_tr h] at he
    exact_mod_cast he.symm
  · rw [moment_eq]
    exact (congrArg (fun T : Op X => (T * A).trace) (resolve_eq k).symm).trans
      (trace_resolve k _ A)

def ent (p : ι → ℝ) := ∑ i, Real.negMulLog (p i)

def entropy (m : Table X) : ℝ :=
  if h : (data m).PosSemidef then ent h.isHermitian.eigenvalues else 0

theorem entropy_eq (h : m ∈ ensembles X) :
    entropy m = ent (data_pos (ensemble_family h)).isHermitian.eigenvalues :=
  by rw [entropy,dite_eq_left (data_pos (ensemble_family h))]

theorem entropy_nonneg (h : m ∈ ensembles X) : 0 ≤ entropy m := by
  rw [entropy_eq h]
  obtain ⟨_,hn,he,_⟩ := own_mixture h
  exact sum_nonneg fun i _ => Real.negMulLog_nonneg (hn i)
    ((single_le_sum (fun i _ => hn i) (mem_univ i)).trans_eq he)

end CubicXY.Heat
