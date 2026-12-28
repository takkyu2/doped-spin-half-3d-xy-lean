module

public import CubicXY.AnchorSums

/-! A line avoiding a uniformly bounded collection of displacements. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

open Finset

variable {L : ℕ} {k : Axis} {t μ : ℝ} {ψ v : Wave (Site L)} {F : ℝ → ℝ}

def along (k : Axis) (i : Coord L) : Site L :=
  if k = 0 then (i,0,0) else if k = 1 then (0,i,0) else (0,0,i)

theorem along_add (k : Axis) (i : Coord L) :
    along k (i+1) = along k i + project L (step k) := by
  fin_cases k <;> simp [along,step,project,Axis]

def Clear (ψ : Wave (Site L)) (k : Axis) (b : ℝ) :=
  ∃ y : Site L, ∀ i : Coord L, y + along k i ≠ 0 ∧ b ≤ point ψ (y + along k i)

theorem StaticProbe.clear (h : StaticProbe t μ L k F ψ v) (ht : 0 < t)
    {b : ℝ} (hb : 0 < b) (hc : Clear ψ k b) : 2*t*b^4 ≤ helicity L F := by
  obtain ⟨y,hy⟩ := hc
  obtain ⟨i,_,hi⟩ := exists_max_image univ
    (fun i : Coord L => phaseQuotient v ψ (y+along k i)) univ_nonempty
  have hs : y + along k i + project L (step k) = y + along k (i+1) := by
    rw [along_add,add_assoc]
  refine h.edge_bound ht hb (y + along k i) (hy i).1 ?_ (hy i).2 ?_ ?_
  · rw [hs]; exact (hy _).1
  · rw [hs]; exact (hy _).2
  · rw [hs]; exact hi (i+1) (mem_univ _)

theorem line_avoid (k : Axis) (S : Finset (Site L)) (hs : S.card < (L+4)^2) :
    ∃ y : Site L, ∀ i : Coord L, y + along k i ∉ S := by
  by_contra! hn
  let f (p : S × Coord L) := p.1.val - along k p.2
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨i,hi⟩ := hn y
    exact ⟨(⟨_,hi⟩,i),add_sub_cancel_right y (along k i)⟩
  have hc := Fintype.card_le_of_surjective f hf
  simp only [Site,Coord,Fintype.card_prod,ZMod.card,Fintype.card_coe] at hc
  exact (not_lt.mpr hc) (by
    have he := Nat.mul_lt_mul_of_pos_right hs (by omega : 0 < L+4)
    convert he using 1
    ring)

theorem clear_of_background {b C : ℝ} (hb : 0 < b) (hc : C^2/b^2 + 1 < (L+4:ℝ)^2)
    (f : Site L → ℂ) (hf : ∑ x, ‖f x‖^2 ≤ C^2)
    (hg : ∀ x : Site L, x ≠ 0 → point ψ x < b → b ≤ ‖f x‖) (k : Axis) : Clear ψ k b := by
  let S := univ.filter fun x : Site L => b ≤ ‖f x‖
  have ha : (S.card : ℝ) * b^2 ≤ C^2 := by
    calc
      _ = ∑ _x ∈ S, b^2 := by simp
      _ ≤ ∑ x ∈ S, ‖f x‖^2 := sum_le_sum fun i hi =>
        pow_le_pow_left₀ hb.le (mem_filter.mp hi).2 _
      _ ≤ ∑ x, ‖f x‖^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
      _ ≤ _ := hf
  have hs : S.card+1 < (L+4)^2 := by
    exact_mod_cast (show (S.card:ℝ) + 1 < (L+4:ℝ)^2 from
      (add_le_add_left ((le_div_iff₀ (sq_pos_of_pos hb)).mpr ha) _).trans_lt hc)
  obtain ⟨y,hy⟩ := line_avoid k (insert 0 S) ((card_insert_le _ _).trans_lt hs)
  refine ⟨y,fun i => ?_⟩
  have hn : y + along k i ≠ 0 := fun he => hy i (by simp [he])
  refine ⟨hn,le_of_not_gt fun hl => hy i ?_⟩
  exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hg _ hn hl⟩)

theorem clear_holes (hu : mass ψ = 1) {b : ℝ} (h : Clear (holeWave ψ) k b) :
    Clear ψ k b := by
  obtain ⟨y,hy⟩ := h
  refine ⟨y,fun i => ⟨(hy i).1,?_⟩⟩
  have he := (hy i).2
  change b ≤ (ev (holeWave ψ) (hop 0 (y+along k i))).re at he
  rw [← pair_pure,← hole_moments,holes_pair (pure_ensemble hu) (Ne.symm (hy i).1),pair_pure] at he
  exact he

end CubicXY
