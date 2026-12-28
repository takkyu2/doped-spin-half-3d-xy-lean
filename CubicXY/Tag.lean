module

public import CubicXY.StaticProbe

/-! An anchor transfer in the folded hopping comparison. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

open Tile
open scoped ComplexOrder

variable {X : Type} [Fintype X] {A B : Op X}

def tag (x y z : X) := crossover x y * crossover z z

theorem diagonal_transfer (z : X) :
    foldOp (crossover z z) = rowDiag (fun σ => if σ z = c then 1 else if σ z = s then -1 else 0) := by
  let f (i : Tile) : ℂ := if i = c then 1 else if i = s then -1 else 0
  have he : (pipe c)ᴴ * pipe c - (pipe s)ᴴ * pipe s = tileValue f := by
    simp [pipe,Matrix.conjTranspose_add,ket_adj,add_mul,mul_add,ket_mul,tileValue,tile_sum,f]
    abel
  rw [fold_cross,← show onSite z (tileValue f) = _ from site_value z f,← he]
  simp only [pipeAt,onSite,extend_sub,extend_adj,extend_mul]

theorem sign_entry {a b : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i : Tile) :
    let d : ℂ := if i = c then 1 else if i = s then -1 else 0
    0 ≤ a+b+(a-b)*d ∧ 0 ≤ a+b-(a-b)*d := by
  have he : a+b+(a-b) = a+a := by ring
  have hf : a+b-(a-b) = b+b := by ring
  cases i <;> simp [he,hf,add_nonneg ha ha,add_nonneg hb hb,add_nonneg ha hb]
  rw [show a+b+(b-a) = b+b by ring,show a+b+a=b+(a+a) by ring]
  exact ⟨add_nonneg hb hb,le_add_of_nonneg_right (add_nonneg ha ha)⟩

theorem tag_positive (x y z : X) :
    EntryPos (conduct x y + foldOp (tag x y z)) ∧ EntryPos (conduct x y - foldOp (tag x y z)) := by
  let P := (pipeAt x c)ᴴ * pipeAt y c
  let Q := (pipeAt x s)ᴴ * pipeAt y s
  have hp : EntryPos P := (entry_pipe x c).adj.mul (entry_pipe y c)
  have hq : EntryPos Q := (entry_pipe x s).adj.mul (entry_pipe y s)
  have ht (i j : Config (X × Bool)) : 0 ≤ (conduct x y + foldOp (tag x y z)) i j ∧
      0 ≤ (conduct x y - foldOp (tag x y z)) i j := by
    obtain ⟨σ,rfl⟩ := (bits X).surjective j
    rw [tag,fold_mul,diagonal_transfer,fold_cross,conduct,Matrix.add_apply,Matrix.sub_apply]
    simp only [rowDiag,Matrix.mul_diagonal,Function.comp_apply,Equiv.symm_apply_apply,
      Matrix.add_apply,Matrix.sub_apply]
    have ha := hp i (bits X σ)
    have hb := hq i (bits X σ)
    exact sign_entry ha hb (σ z)
  exact ⟨fun i j => (ht i j).1,fun i j => (ht i j).2⟩

theorem signed_deform (hp : EntryPos (A+B)) (hn : EntryPos (A-B)) (d : ℝ) :
    Deforms (-A) (Complex.I • (A + (d:ℂ) • B))
      (((1+d^2:ℝ):ℂ) • A + ((2*d:ℝ):ℂ) • B) := by
  have h := ((hp.deform (1+d)).add (hn.deform (1-d))).scale (show (0:ℝ) ≤ 1/2 by norm_num)
  convert h using 1
  all_goals
    ext i j
    simp only [Matrix.neg_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring

def oddPart (A : Op X) := Complex.I • (A-Aᴴ)
def evenPart (A : Op X) := A+Aᴴ

omit [Fintype X] in
theorem oddPart_hermitian (A : Op X) : (oddPart A).IsHermitian := by
  rw [Matrix.IsHermitian,oddPart,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_I,
    Matrix.conjTranspose_sub,Matrix.conjTranspose_conjTranspose,neg_smul,← smul_neg,neg_sub]

theorem tag_pair (x y z : X) (d : ℝ) :
    Deforms (-(foldOp (lift2 (evenPart (hop x y)))))
      (foldOp (lift2 (oddPart (hop x y)) + (d:ℂ) • oddPart (tag x y z)))
      (foldOp (((1+d^2:ℝ):ℂ) • lift2 (evenPart (hop x y)) +
        ((2*d:ℝ):ℂ) • evenPart (tag x y z))) := by
  have hd := signed_deform (tag_positive x y z).1 (tag_positive x y z).2 d
  have he := hd.add hd.adj
  simp only [oddPart,evenPart,lift2_add,lift2_sub,lift2_smul,lift2_adj,lift2_hop,fold_add,
    fold_sub,fold_smul,fold_adj,fold_duplex,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,
    Matrix.conjTranspose_neg,Complex.star_def,Complex.conj_I,Complex.conj_ofReal] at he ⊢
  convert he using 1
  all_goals
    ext i j
    simp only [Matrix.neg_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring

end CubicXY
