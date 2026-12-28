module

public import CubicXY.DoubleArc

/-! The mixed Hessian of an auxiliary phase and the physical phase. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {U : Op X}

def plusDrive (A B : Op X) := (1/2:ℝ) • (A+B)
def minusDrive (A B : Op X) := (1/2:ℝ) • (A-B)

omit [Fintype X] in
theorem parts_split (A B : Op X) :
    evenPart (plusDrive A B) = (1/2:ℝ) • (evenPart A + evenPart B) ∧
    evenPart (minusDrive A B) = (1/2:ℝ) • (evenPart A - evenPart B) ∧
    oddPart (plusDrive A B) = (1/2:ℝ) • (oddPart A + oddPart B) ∧
    oddPart (minusDrive A B) = (1/2:ℝ) • (oddPart A - oddPart B) := by
  simp only [evenPart,oddPart,plusDrive,minusDrive,Matrix.conjTranspose_add,
    Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,star_trivial,smul_sub,smul_add,
    smul_comm Complex.I (1/2:ℝ)]
  exact ⟨by abel,by abel,by abel,by abel⟩

theorem split_arc (s : Levels H) (hh : H.IsHermitian) (hu : IsGate U)
    (ha : EntryPos (act U (A+B))) (hb : EntryPos (act U (A-B)))
    (hr : EntryPos (act U (H-evenPart A) + (c:ℂ) • (1 : Op X)))
    (a b : ℝ) :
    action H none (a • oddPart A + b • oddPart B) (a • oddPart A + b • oddPart B) ≤
      (moment (law H) ((a^2+b^2) • evenPart A + (2*a*b) • evenPart B)).re := by
  have hu₁ : EntryPos (act U (plusDrive A B)) := by
    rw [plusDrive,act_smulR]
    exact scale_pos (by norm_num) ha
  have hu₂ : EntryPos (act U (minusDrive A B)) := by
    rw [minusDrive,act_smulR]
    exact scale_pos (by norm_num) hb
  obtain ⟨p,q,r,w⟩ := parts_split A B
  have he : evenPart (plusDrive A B) + evenPart (minusDrive A B) = evenPart A := by
    rw [p,q]; module
  have h := two_arc (c:=c) s hh hu hu₁ hu₂ (by rw [he]; exact hr) (a+b) (a-b)
  rw [p,q,r,w] at h
  have hx (C D : Op X) : (a+b) • (1/2:ℝ) • (C+D) + (a-b) • (1/2:ℝ) • (C-D) =
      a • C + b • D := by module
  have hy (C D : Op X) : (a+b)^2 • (1/2:ℝ) • (C+D) + (a-b)^2 • (1/2:ℝ) • (C-D) =
      (a^2+b^2) • C + (2*a*b) • D := by module
  rwa [hx,hy] at h

end CubicXY.Heat
