module

public import CubicXY.PackingBound

/-! Cubic tilings with leftover strips for arbitrary torus sizes. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Real Finset
open scoped ComplexOrder

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {m n : Table X} {H A B : Op X}

abbrev Slot (L k : ℕ) := Fin ((L+4)/(k+4))
abbrev Tiles (L k : ℕ) := Slot L k × Slot L k × Slot L k

variable {L k : ℕ}

def loc (i : Slot L k) (x : Coord k) : Coord L := ((i.val * (k+4) + x.val : ℕ) : Coord L)

theorem loc_val (i : Slot L k) (x : Coord k) :
    (loc i x).val = i.val * (k+4) + x.val := by
  have h : (i.val+1) * (k+4) ≤ L+4 := (Nat.le_div_iff_mul_le (by omega)).mp i.isLt
  rw [add_mul,one_mul] at h
  have hx := x.val_lt
  rw [loc,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]

theorem loc_inj {i j : Slot L k} {x y : Coord k} (h : loc i x = loc j y) :
    i = j ∧ x = y := by
  have he := congrArg ZMod.val h
  rw [loc_val,loc_val] at he
  have hx := x.val_lt
  have hy := y.val_lt
  have hi : i.val = j.val := by
    rcases lt_trichotomy i.val j.val with h'|h'|h'
    · have hg := Nat.mul_le_mul_right (k+4) (Nat.succ_le_of_lt h')
      rw [Nat.succ_mul] at hg
      omega
    · exact h'
    · have hg := Nat.mul_le_mul_right (k+4) (Nat.succ_le_of_lt h')
      rw [Nat.succ_mul] at hg
      omega
  rw [hi] at he
  exact ⟨Fin.ext hi,ZMod.val_injective _ (Nat.add_left_cancel he)⟩

def tile (i : Tiles L k) : Site k ↪ Site L where
  toFun x := (loc i.1 x.1,loc i.2.1 x.2.1,loc i.2.2 x.2.2)
  inj' := by
    intro x y h
    exact Prod.ext (loc_inj (congrArg Prod.fst h)).2 (Prod.ext
      (loc_inj (congrArg Prod.fst (congrArg Prod.snd h))).2
      (loc_inj (congrArg Prod.snd (congrArg Prod.snd h))).2)

theorem apart_tiles (L k : ℕ) : ApartBlocks (tile (L := L) (k := k)) := by
  intro i j hij a b h
  exact hij (Prod.ext (loc_inj (congrArg Prod.fst h)).1 (Prod.ext
      (loc_inj (congrArg Prod.fst (congrArg Prod.snd h))).1
      (loc_inj (congrArg Prod.snd (congrArg Prod.snd h))).1))

def offset (i : Tiles L k) : Cell :=
  (↑(i.1.val*(k+4)),↑(i.2.1.val*(k+4)),↑(i.2.2.val*(k+4)))

theorem tile_lift (i : Tiles L k) (x : Site k) :
    liftSite L (tile i x) = offset i + liftSite k x := by
  simp only [liftSite,tile,Function.Embedding.coeFn_mk,loc_val,offset,Prod.mk_add_mk,Nat.cast_add]

theorem lift_project (L : ℕ) (x : Site L) : project L (liftSite L x) = x := by
  simp [liftSite,project]

theorem tile_project (i : Tiles L k) (x : Site k) :
    tile i x = project L (offset i) + project L (liftSite k x) := by
  rw [← project_add,← tile_lift,lift_project]

theorem div_limit (k : ℕ) :
    Tendsto (fun L : ℕ => ((L+4 : ℕ) / (k+4) : ℕ) / (L+4 : ℝ))
      atTop (𝓝 (1/(k+4:ℝ))) := by
  have hr : Tendsto (fun L : ℕ => ((L+4) % (k+4) : ℕ) / (L+4 : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity)
      (fun L => div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mod_lt (L+4) (show 0 < k+4 by omega)).le)
        (by positivity : (0:ℝ) ≤ L+4)) ?_
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hs := (tendsto_const_nhds (x := (1:ℝ))).sub hr
  simp only [sub_zero] at hs
  refine (hs.div_const (k+4:ℝ )).congr' (Eventually.of_forall fun L => ?_)
  have hm := congrArg (Nat.cast (R:=ℝ)) (Nat.mod_add_div (L+4) (k+4))
  push_cast at hm
  dsimp
  field_simp
  linarith

theorem tiles_limit (k : ℕ) :
    Tendsto (fun L => (Fintype.card (Tiles L k):ℝ)/volume L) atTop (𝓝 (1 / volume k)) := by
  have h := (div_limit k).pow 3
  simpa only [Tiles,Slot,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,volume_eq,
    div_pow,one_pow,show ∀ x : ℝ, x * (x*x) = x^3 from fun _ => by ring] using h

end CubicXY.Heat
