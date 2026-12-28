module

public import CubicXY.PositiveEntry

/-! Cutting a positive generator into block terms, rims and a remainder. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {X : Type} [Fintype X] {A B C : Op X} {a b c : ℝ} {n : ℕ}

open scoped ComplexOrder

variable {Y ι : Type} [Fintype Y] [Fintype ι] {p : Table Y} {q : Table X}
  {K H : Op Y} {R : ι → Op Y} {f : ι → (X ↪ Y)} {δ v : ℝ}

variable {E : Type} [Fintype E]

omit [Fintype Y] [Fintype E] in
theorem herm_sum (g : E → Op Y) (S : Finset E) (h : ∀ e, (g e).IsHermitian) :
    (∑ e ∈ S, g e).IsHermitian := by
  rw [IsHermitian,conjTranspose_sum]
  exact sum_congr rfl fun e _ => (h e).eq

theorem divide {F : E → Op Y} {W D : ι → Finset E} {b : ℝ}
    (hp : p ∈ ensembles Y)
    (hh : H = ∑ e, F e) (hpos : ∀ e, EntryPos (F e))
    (hherm : ∀ e, (F e).IsHermitian)
    (hb : 0 ≤ b) (hu : ∀ e ψ, mass ψ = 1 → (ev ψ (F e)).re ≤ b)
    (hw : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hd : ∀ i, D i ⊆ W i)
    (hf : ApartBlocks f) (hq : ∀ i, pull (f i) p = q)
    (hi : ∀ i, extendOp (f i) A = ∑ e ∈ D i, F e)
    (hx : ∀ i e, e ∉ W i → ∀ M, Commute (extendOp (f i) M) (F e))
    (hs : ∀ i, ((W i).card:ℝ) ≤ c) :
    ∃ K R, Placement q p A H (c*b) f K R := by
  let S := univ.biUnion W
  let K := ∑ e ∈ Sᶜ, F e
  let R (i) := ∑ e ∈ W i \ D i, F e
  refine ⟨K,R,hp,hh.symm ▸ herm_sum F univ hherm,?_,hf,
    sum_pos_entries (fun _ _ => hpos _),fun i => sum_pos_entries (fun _ _ => hpos _),
    fun _ => herm_sum _ _ hherm,?_,?_,?_,hq⟩
  · have he (i) : extendOp (f i) A + R i = ∑ e ∈ W i, F e := by
      rw [hi,add_comm]
      exact Finset.sum_sdiff (hd i)
    simp only [he]
    rw [hh,← Finset.sum_biUnion (s := univ) (t := W) (fun i _ j _ hij => hw i j hij)]
    exact (Finset.sum_compl_add_sum S F).symm
  · intro i ψ hψ
    unfold R
    rw [ev_sum,Complex.re_sum]
    refine (sum_le_sum (fun e _ => hu e ψ hψ)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card (sdiff_subset : W i \ D i ⊆ W i))).trans (hs i)) hb
  · intro i M
    refine Commute.sum_right _ _ _ fun e he => hx i e ?_ _
    intro h
    exact (mem_compl.mp he) (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  · intro i j hij M
    refine Commute.sum_right _ _ _ fun e he => hx i e ?_ _
    exact fun h => Finset.disjoint_left.mp (hw i j hij) h (mem_sdiff.mp he).1

end CubicXY.Heat
