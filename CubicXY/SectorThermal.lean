module

public import CubicXY.Restricted

/-! Homogeneity, neutrality and density of a projected Gibbs law. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ : ℝ} {L n : ℕ} {q : Option ℕ}

theorem gen_comm (t T μ : ℝ) (L : ℕ) : Commute (numOp _) (gen t T μ L) :=
  (number_hamiltonian _ _ _).smul_right _

def levels (t T μ : ℝ) (L : ℕ) : Levels (gen t T μ L) :=
  Classical.choice (levels_exist (gen_herm _ _ _ _) (gen_comm _ _ _ _))

theorem comm_mask (e : Equiv.Perm X) (q : Option ℕ) : Commute (transfer e) (mask X q) := by
  cases q with
  | none => exact Commute.one_right _
  | some n =>
    unfold Commute SemiconjBy
    ext σ τ : 1
    rw [mask,mul_diagonal,diagonal_mul]
    simp only [transfer,Matrix.of_apply]
    split
    · rename_i h
      rw [← h,count_perm,one_mul,mul_one]
    · simp

def torusState (t T μ : ℝ) (L : ℕ) (q : Option ℕ) := state (gen t T μ L) q

theorem hom (hq : admissible (Site L) q) (t T μ : ℝ) : Homogeneous (torusState t T μ L q) := by
  refine ⟨(levels _ _ _ _).ensemble hq,fun x w => ?_⟩
  have hc : Commute (transfer (Equiv.addLeft x)) (restricted (gen t T μ L) q) :=
    (comm_mask _ _).mul_right (((comm_translate _ _ _ _).smul_right _).exp_right)
  exact congrArg (· / (restricted (gen t T μ L) q).trace) (trace_transfer hc w)

theorem torus_sym (hq : admissible (Site L) q) (t T μ : ℝ) :
    Symmetric (periodic (torusState t T μ L q)) :=
  fun w hw => (levels t T μ L).neutral hq (relabel _ w) (by rw [diff_relabel]; exact hw)

theorem torus_fixed (t T : ℝ) (L n : ℕ) :
    periodic (torusState t T 0 L (some n)) = fixedHeat t T L n := by
  funext w
  rw [periodic,torusState,state,restricted,mask_eq]
  rfl

theorem torus_full (t T μ : ℝ) (L : ℕ) :
    periodic (torusState t T μ L none) = gibbs t μ T⁻¹ L := by
  rw [torusState,state_all]
  rfl

namespace Levels

variable (s : Levels H)

theorem prob_count (n : ℕ) (i : Config X) (hi : s.prob (some n) i ≠ 0) : s.N i = n := by
  by_contra h
  simp [prob,raw,accepts,Ne.symm h] at hi

include s in
theorem number (hn : n ≤ Fintype.card X) :
    (moment (state H (some n)) (numOp X)).re = n := by
  have hm := s.mixture (admissible_num hn)
  rw [hm.2.2.2,Complex.re_sum,← one_mul (n:ℝ),← hm.2.2.1,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mat_diag,s.numbers,diagonal_apply_eq]
  by_cases hi : s.prob (some n) i = 0
  · simp [hi]
  simp [s.prob_count n i hi]

end Levels

theorem Homogeneous.number {p : Table (Site L)} (h : Homogeneous p) (x : Site L) :
    (moment p (hop x x)).re = rho (periodic p) := by
  rw [← hop_word,(show Rep p from ensemble_family h.1).word]
  simpa [periodic,rho] using congrArg Complex.re (h.2 x [(0,true),(0,false)])

theorem density_fixed (t T μ : ℝ) (hn : n ≤ Fintype.card (Site L)) :
    rho (periodic (torusState t T μ L (some n))) = (n:ℝ)/volume L := by
  have he := (levels t T μ L).number hn
  change (moment (torusState t T μ L (some n)) (numOp _)).re = _ at he
  simp only [numOp,moment_sum,Complex.re_sum,(hom (admissible_num hn) t T μ).number,
    Finset.sum_const,card_univ,nsmul_eq_mul] at he
  rw [eq_div_iff (volume_pos _).ne',mul_comm]
  exact he

end CubicXY.Heat
