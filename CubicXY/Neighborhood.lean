module

public import CubicXY.Buffer
public import CubicXY.FoldKernel

/-! Edge neighborhoods of sparse repeated supports. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset
open scoped ComplexOrder

variable {X Y : Type} [Fintype X] [Fintype Y] {L k : ℕ}
  {f : X ↪ Cell} {j : X ↪ Site k} {z : Cell} {t T μ : ℝ} {r : Table Layers}

abbrev Event (L : ℕ) := Site L × Option Axis

def shift (L : ℕ) : Option Axis → Site L
  | none => 0
  | some a => project L (step a)

def hits (g : X ↪ Site L) : Finset (Event L) :=
  univ.filter fun e => e.1 ∈ Set.range g ∨ e.1 + shift L e.2 ∈ Set.range g

theorem hits_iff (g : X ↪ Site L) (e : Event L) :
    e ∈ hits g ↔ e.1 ∈ Set.range g ∨ e.1 + shift L e.2 ∈ Set.range g := by
  simp [hits]

theorem hits_card (g : X ↪ Site L) : ((hits g).card:ℝ) ≤ 8 * Fintype.card X := by
  let S := (univ : Finset (X × Option Axis))
  let a (x : X × Option Axis) : Event L := (g x.1,x.2)
  let b (x : X × Option Axis) : Event L := (g x.1 - shift L x.2,x.2)
  have h : hits g ⊆ S.image a ∪ S.image b := by
    rintro ⟨y,d⟩ he
    rcases (hits_iff ..).mp he with ⟨x,hx⟩|⟨x,hx⟩
    · exact mem_union_left _ (mem_image.mpr ⟨(x,d),mem_univ _,Prod.ext hx rfl⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨(x,d),mem_univ _,Prod.ext (sub_eq_iff_eq_add.mpr hx) rfl⟩)
  have hc : (hits g).card ≤ S.card + S.card :=
    (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
  have hb : S.card = Fintype.card X * 4 := by simp [S,Axis]
  rw [hb] at hc
  exact_mod_cast (show (hits g).card ≤ 8 * Fintype.card X by omega)

theorem Buffer.end_in (h : Buffer f j z) (i : Tiles L k) (e : Event L)
    (he : e ∈ hits (j.trans (tile i))) : e.1 + shift L e.2 ∈ Set.range (tile i) := by
  rcases (hits_iff ..).mp he with ⟨x,hx⟩|⟨x,hx⟩
  · rw [← hx]
    cases e.2 with
    | none => exact ⟨j x,(add_zero _).symm⟩
    | some a => exact ⟨_,(h.next i x a).symm⟩
  · exact ⟨_,hx⟩

theorem Buffer.disjoint (h : Buffer f j z) (i l : Tiles L k) (hil : i ≠ l) :
    Disjoint (hits (j.trans (tile i))) (hits (j.trans (tile l))) := by
  apply Finset.disjoint_left.mpr
  intro e hi hl
  obtain ⟨x,hx⟩ := h.end_in i e hi
  obtain ⟨y,hy⟩ := h.end_in l e hl
  exact apart_tiles L k i l hil x y (hx.trans hy.symm)

omit [Fintype X] in
theorem apart_frames (j : X ↪ Site k) :
    ApartBlocks (fun i : Tiles L k => both (j.trans (tile i))) := by
  intro i l hil x y h
  exact apart_tiles L k i l hil (j x.1) (j y.1) (congrArg Prod.fst h)

abbrev Internal (f : X ↪ Cell) := {e : X × Axis // ∃ y, f y = f e.1 + step e.2}

def dest (a : Internal f) : X := a.property.choose

def wire (f : X ↪ Cell) (g : X ↪ Site L) : Internal f ↪ Event L where
  toFun e := (g e.val.1,some e.val.2)
  inj' := by
    intro a b he
    exact Subtype.ext (Prod.ext (g.injective (congrArg Prod.fst he))
      (Option.some.inj (congrArg Prod.snd he)))

theorem wire_hits (f : X ↪ Cell) (g : X ↪ Site L) :
    univ.map (wire f g) ⊆ hits g := by
  intro e he
  obtain ⟨a,_,rfl⟩ := mem_map.mp he
  exact (hits_iff ..).mpr (.inl ⟨a.val.1,rfl⟩)

end CubicXY.Heat
