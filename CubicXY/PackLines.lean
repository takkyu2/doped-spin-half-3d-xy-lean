module

public import CubicXY.FilterEntries

/-! Zero extension of any finite transition table into the spectral comparison lemma. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

theorem pack_lines {ι : Type} [Fintype ι] (g w : ι → ℝ)
    (h : ∀ i, 0 ≤ g i) (k : ∀ i, 0 ≤ w i) :
    ∃ s : Lines, ∀ f : ℝ → ℝ, ∑ i, s.weight i * f (s.gap i) = ∑ i, w i * f (g i) := by
  let L := Fintype.card ι
  have hl : L ≤ Fintype.card (Site L) := by
    simp [Site,Coord,ZMod.card]
    nlinarith [show 0 ≤ L^3 by positivity]
  have hcard (Y : Type) [Fintype Y] : Fintype.card (Config Y) = 2^Fintype.card Y := by
    change Fintype.card (Y → Bool) = _
    rw [Fintype.card_fun,Fintype.card_bool]
  have he : Fintype.card ι ≤ Fintype.card (Config (Site L)) := by
    rw [hcard]
    exact hl.trans Nat.lt_two_pow_self.le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  let extend (u : ι → ℝ) (j : Config (Site L)) := ∑ i, if e i = j then u i else 0
  have hp (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (j : Config (Site L)) : 0 ≤ extend u j := by
    refine sum_nonneg fun i _ => ?_
    split <;> [exact hu _; exact le_rfl]
  refine ⟨⟨L,extend g,extend w,hp g h,hp w k⟩,fun f => ?_⟩
  change ∑ j, extend w j * f (extend g j) = _
  have hg (i : ι) : extend g (e i) = g i := by simp [extend]
  simp only [extend,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  change (∑ j, (if e i = j then w i else 0) * f (extend g j)) = _
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,hg]

end CubicXY.Heat
