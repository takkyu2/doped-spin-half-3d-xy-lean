module

public import CubicXY.WindowMode

/-! Translations through even separations, followed by a dilation of a fixed finite sample. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

def place (j : ℕ) : Cell := (2*(j:ℤ),0,0)

theorem place_succ (j : ℕ) : place (j+1) = place j + step 0 + step 0 := by
  simp [place,step]
  ring

theorem project_sub (L : ℕ) (x y : Cell) :
    project L (x-y) = project L x - project L y := by ext <;> simp [project]

theorem place_separate {j k : ℕ} (h : j ≠ k) :
    Tendsto (fun r : ℕ => place (r*j) - place (r*k)) atTop cofinite := by
  have hi : Function.Injective (fun r : ℕ => place (r*j) - place (r*k)) := by
    intro a b he
    have hm := congrArg Prod.fst he
    simp only [place,Prod.fst_sub,Nat.cast_mul,← mul_sub] at hm
    have hn : (j:ℤ) - (k:ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    exact Int.ofNat_inj.mp (mul_right_cancel₀ hn (mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0) hm))
  exact hi.tendsto_cofinite.mono_left atTop_le_cofinite

variable {l : ℕ → ℕ} {m : ∀ i, Table (Site (l i))} {z : ∀ i, Site (l i)}
  {ω : State} {w : ℂ}

theorem OptimalBoxes.slide (h : OptimalBoxes l m ω) (hz : Escapes l z) (j : ℕ) :
    Tendsto (fun i => boxPair (m i) (z i + project (l i) (place j)) -
      boxPair (m i) (z i)) atTop (𝓝 0) := by
  induction j with
  | zero => simp [place,show ((0:ℤ),0,0) = (0:Cell) from rfl]
  | succ j ih =>
    have hh := (h.two_step (hz.add (place j + step 0)) 0).add ih
    simp only [project_add,← add_assoc,add_sub_cancel_right,sub_add_sub_cancel,zero_add] at hh
    simpa only [place_succ,project_add,← add_assoc] using hh

theorem OptimalBoxes.spread (h : OptimalBoxes l m ω) (hz : Escapes l z)
    (hw : Tendsto (fun i => boxPair (m i) (z i)) atTop (𝓝 w)) (j k : ℕ) :
    Tendsto (fun i => boxPair (m i)
      (z i + (project (l i) (place j) - project (l i) (place k)))) atTop (𝓝 w) := by
  have he : Escapes l (fun i => z i - project (l i) (place k)) := by
    have hz' := hz.add (0-place k)
    simp only [project_sub,project_zero] at hz'
    simp only [zero_sub] at hz'
    simpa only [sub_eq_add_neg] using hz'
  have hh := ((h.slide he j).sub (h.slide he k)).add hw
  simp only [sub_add_cancel,sub_sub_sub_cancel_right,sub_self,zero_add] at hh
  exact hh.congr (fun i => congrArg (boxPair (m i)) (by abel))

theorem sample_separation (h : Tendsto (corr ω 0) cofinite (𝓝 w)) (j k : Fin n) :
    Tendsto (fun r => corr ω 0 (place (r*j.val) - place (r*k.val)) - w) atTop
      (𝓝 (if j=k then corr ω 0 0 - w else 0)) := by
  by_cases he : j = k
  · simp [he]
  have ht := (h.comp (place_separate (Fin.val_injective.ne he))).sub_const w
  simpa only [ite_eq_right he,Function.comp_def,sub_self] using ht

end CubicXY.Heat
