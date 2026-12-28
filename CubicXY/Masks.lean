module

public import CubicXY.Entries

/-! Projection onto one particle count and its positive partition function. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

def accepts (q : Option ℕ) (n : ℕ) := q = none ∨ q = some n
def admissible (X : Type) [Fintype X] (q : Option ℕ) := ∀ n, q = some n → n ≤ Fintype.card X

def mask (X : Type) [Fintype X] (q : Option ℕ) : Op X :=
  match q with
  | none => 1
  | some n => Matrix.diagonal fun i => if countBits i = n then 1 else 0

theorem mask_eq (L : ℕ) (q : Option ℕ) : mask (Site L) q = numberMask L q := by
  cases q <;> rfl

theorem admissible_all (X : Type) [Fintype X] : admissible X none := by simp [admissible]

theorem admissible_num {n : ℕ} (h : n ≤ Fintype.card X) : admissible X (some n) := by
  simpa [admissible] using h

theorem mask_vec (n : ℕ) (v : Wave X) : mask X (some n) *ᵥ v = sector n v := by
  funext i
  rw [mask,mulVec_diagonal,sector]
  split <;> simp

theorem mask_count {n : ℕ} (hv : HasCount n v) (q : Option ℕ) :
    mask X q *ᵥ v = (if accepts q n then (1:ℂ) else 0) • v := by
  cases q with
  | none => simp [mask,accepts]
  | some m =>
    rw [mask_vec]
    by_cases hm : m = n
    · subst m; simp [accepts,hv.fixed]
    · have hz : sector m v = 0 := by
        funext i
        by_cases h : v i = 0
        · simp [sector,h]
        simp [sector,hv i h,Ne.symm hm]
      simp [accepts,hm,hz]

theorem mask_ne {q : Option ℕ} (h : admissible X q) : mask X q ≠ 0 := by
  cases q with
  | none => exact one_ne_zero
  | some n =>
    obtain ⟨S,_,_,hS⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset (univ : Finset X))
      (n := n) (by simp) (by rw [card_univ]; exact h n rfl)
    intro he
    have hv := congrArg (fun A : Op X => A (pattern S) (pattern S)) he
    simp [mask,count_card,hS] at hv

def restricted (H : Op X) (q : Option ℕ) := mask X q * NormedSpace.exp H
def Z (H : Op X) (q : Option ℕ) : ℝ := (restricted H q).trace.re

theorem Z_all (H : Op X) : Z H none = part H := by simp [Z,restricted,mask,part]

namespace Levels

variable (s : Levels H) (q : Option ℕ)

theorem mat_mask : s.mat (mask X q) =
    diagonal (fun i => if accepts q (s.N i) then (1:ℂ) else 0) :=
  s.diag_of (fun i => mask_count (s.fixed i) q)

theorem attends (h : admissible X q) : ∃ i, accepts q (s.N i) := by
  by_contra! hn
  apply mask_ne h
  apply s.mat_inj
  rw [s.mat_mask]
  simp [hn,mat,act]

def raw (i : Config X) : ℝ := if accepts q (s.N i) then exp (s.E i) else 0

theorem mat_restricted :
    s.mat (restricted H q) = diagonal (fun i => (s.raw q i:ℂ)) := by
  rw [restricted,mat_mul,s.mat_mask,mat_exp,s.energy,exp_diagonal,diagonal_mul_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp,raw]
  split <;> simp [Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]

theorem sum_raw : ∑ i, s.raw q i = Z H q := by
  rw [Z,s.mat_trace_diag (s.mat_restricted q),Complex.re_sum]
  simp only [Complex.ofReal_re]

theorem raw_nonneg (i : Config X) : 0 ≤ s.raw q i := by
  unfold raw; split <;> positivity

include s in
theorem positive (h : admissible X q) : 0 < Z H q := by
  obtain ⟨i,hi⟩ := s.attends q h
  rw [← s.sum_raw]
  exact Finset.sum_pos' (fun j _ => s.raw_nonneg q j)
    ⟨i,mem_univ _,by rw [raw,ite_eq_left hi]; exact exp_pos _⟩

include s in
theorem real_trace : (restricted H q).trace = (Z H q:ℂ) := by
  rw [s.mat_trace_diag (s.mat_restricted q),← s.sum_raw,Complex.ofReal_sum]

end Levels

end CubicXY.Heat
