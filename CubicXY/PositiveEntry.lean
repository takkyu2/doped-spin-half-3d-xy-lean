module

public import CubicXY.Placement

/-! A connected matrix element has nonnegative real expectation. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {X : Type} [Fintype X] {A B C : Op X} {a b c : ℝ} {n : ℕ}

open scoped ComplexOrder

variable {q : Table X} {i j : Config X}

theorem single_word (i j : Config X) (z : ℂ) :
    Matrix.single i j z = z • wordOp (matrixWord i j) := by
  ext x y
  simp [single_apply,unit_entry,eq_comm]

theorem Repeat.test (hr : Repeat q A) (hq : Rep q) (ha : EntryPos A) (hi : i ≠ j)
    (hf : Reach A i j) (hg : Reach A j i) {z : ℂ} (hz : z.re ≤ 0) (hn : ‖z‖ ≤ 1) :
    (z * q (matrixWord i j)).re ≤ 0 := by
  have ht := hr.le (pulse_turn ha hi hf hg hz hn)
  have he : Matrix.single j i (conj z) = (Matrix.single i j z)ᴴ := by
    rw [conjTranspose_single,Complex.star_def]
  rw [turn,moment_add,he,hq.adj,Complex.add_re,Complex.conj_re,single_word,
    moment_smul,hq.word] at ht
  linarith

theorem Repeat.sign (hr : Repeat q A) (hq : Rep q) (ha : EntryPos A)
    (hf : Reach A i j) (hg : Reach A j i) : 0 ≤ q (matrixWord i j) := by
  by_cases hi : i = j
  · subst j
    obtain ⟨ψ,rfl⟩ := hq
    rw [family_apply]
    refine sum_nonneg fun k _ => ?_
    simp [ev,unit_action,mul_ite,Complex.conj_mul']
  have hu := hr.test hq ha hi hf hg (z := -1) (by simp) (by simp)
  have hv := hr.test hq ha hi hf hg (z := Complex.I) (by simp) (by simp)
  have hw := hr.test hq ha hi hf hg (z := -Complex.I) (by simp) (by simp)
  simp [Complex.mul_re] at hu hv hw
  exact Complex.nonneg_iff.mpr ⟨by linarith, by linarith⟩

end CubicXY.Heat
