module

public import CubicXY.Divide
public import CubicXY.PairFace
public import CubicXY.ThermalBlank

/-! Fitting fixed finite supports strictly inside translated tiles. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset
open scoped ComplexOrder

variable {X Y : Type} [Fintype X] [Fintype Y] {L k : ℕ}
  {f : X ↪ Cell} {j : X ↪ Site k} {z : Cell} {t T μ : ℝ} {r : Table Layers}

structure Buffer (f : X ↪ Cell) (j : X ↪ Site k) (z : Cell) : Prop where
  image : ∀ x, liftSite k (j x) = z + f x
  gap : ∀ x a, ¬ seam k (j x) a

theorem fit (f : X ↪ Cell) : ∃ (k : ℕ) (j : X ↪ Site k) (z : Cell), Buffer f j z := by
  let w (x : X) := (f x).1.natAbs + (f x).2.1.natAbs + (f x).2.2.natAbs
  let n := ∑ i, w i
  let z : Cell := (n,n,n)
  let k := 2*n
  let g (x : X) := project k (z + f x)
  have bound (x : X) : (f x).1.natAbs + (f x).2.1.natAbs + (f x).2.2.natAbs ≤ n :=
    single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ x)
  have aux (u : ℤ) (hu : u.natAbs ≤ n) :
      ((↑((n:ℤ)+u) : Coord k).val : ℤ) = (n:ℤ)+u := by
    have he : ((n:ℤ)+u).toNat < k+4 := by unfold k; omega
    have hz : (((n:ℤ)+u).toNat : ℤ) = (n:ℤ)+u := by omega
    rw [← hz,Int.cast_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt he]
  have him (x : X) : liftSite k (g x) = z + f x := by
    have hb := bound x
    exact Prod.ext (aux _ (by omega)) (Prod.ext (aux _ (by omega)) (aux _ (by omega)))
  let j : X ↪ Site k := ⟨g,by
    intro x y h
    have he := congrArg (liftSite k) h
    rw [him,him] at he
    exact f.injective (add_left_cancel he)⟩
  refine ⟨k,j,z,him,?_⟩
  intro x a ha
  have hlast : (last k).val = k+3 := by
    rw [last,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have hx : liftSite k (j x) = z + f x := him x
  have h₁ : ((j x).1.val : ℤ) = n + (f x).1 := congrArg Prod.fst hx
  have h₂ : ((j x).2.1.val : ℤ) = n + (f x).2.1 := congrArg (fun a => a.2.1) hx
  have h₃ : ((j x).2.2.val : ℤ) = n + (f x).2.2 := congrArg (fun a => a.2.2) hx
  have hb := bound x
  have he := (congrArg ZMod.val ha).trans hlast
  fin_cases a <;> simp [component] at he <;> unfold k at he <;> omega

omit [Fintype X] in
theorem Buffer.frame (h : Buffer f j z) (i : Tiles L k) (x : X) :
    liftSite L ((j.trans (tile i)) x) = (offset i + z) + f x := by
  rw [Function.Embedding.trans_apply,tile_lift,h.image,add_assoc]

omit [Fintype X] in
theorem Buffer.next (h : Buffer f j z) (i : Tiles L k) (x : X) (a : Axis) :
    (j.trans (tile i)) x + project L (step a) = tile i (j x + project k (step a)) := by
  rw [Function.Embedding.trans_apply,tile_project,tile_project,off_seam _ _ (h.gap x a),
    project_add,add_assoc]

omit [Fintype X] in
theorem Buffer.line (h : Buffer f j z) (i : Tiles L k) {x y : X} {a : Axis}
    (he : f y = f x + step a) :
    (j.trans (tile i)) y = (j.trans (tile i)) x + project L (step a) := by
  have hi := congrArg (project L) (h.frame i y)
  have hj := congrArg (project L) (h.frame i x)
  rw [lift_project,he,← add_assoc,project_add,← hj,lift_project] at hi
  exact hi

theorem Buffer.local_state (h : Buffer f j z) (i : Tiles L k)
    (hr : Stationary layers r) :
    pull (both (j.trans (tile i))) (folded (pairBox L r)) = face r f := by
  rw [folded_pull (ensemble_family (pair_mem hr.1 L)),face,pairBox,pull_comp,both_trans]
  congr 1
  funext w
  rw [pull_apply,pull_apply,← hr.2 (offset i+z) (relabel (both f) w),
    Shifts.word,relabel_comp]
  congr 2
  funext x
  exact Prod.ext (h.frame i x.1) rfl

end CubicXY.Heat
