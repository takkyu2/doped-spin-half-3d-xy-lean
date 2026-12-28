module

public import CubicXY.DistanceModel
public import CubicXY.UniformFar

/-! A finite set of exceptional displacements does not affect the macroscopic spectrum. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {M ε : ℝ} {F : Finset Cell} {g : Site L → Site L → ℂ}

theorem room (F : Finset Cell) (M : ℝ) (hε : 0 < ε) : ∀ᶠ L : ℕ in atTop,
    F.card + 1 < Fintype.card (Site L) ∧ (F.card : ℝ)*(1+|M|) < ε/2 * volume L := by
  filter_upwards [volume_atTop.eventually (eventually_gt_atTop ((F.card:ℝ)+1)),
    volume_atTop.eventually (eventually_gt_atTop ((F.card:ℝ)*(1+|M|)/(ε/2)))] with L ha hb
  refine ⟨?_,?_⟩
  · rw [volume] at ha
    exact_mod_cast ha
  rwa [div_lt_iff₀' (half_pos hε)] at hb

theorem sample_outside (h : F.card + 1 < Fintype.card (Site L)) :
    ∃ x : Site L, 0 ≠ x ∧ x ∉ F.image (project L) := by
  have he : (insert 0 (F.image (project L))).card < (univ : Finset (Site L)).card := by
    rw [card_univ]
    exact (card_insert_le _ _).trans_lt ((Nat.add_le_add_right card_image_le 1).trans_lt h)
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card he
  exact ⟨x,fun h => hx (h ▸ mem_insert_self _ _),fun h => hx (mem_insert_of_mem h)⟩

theorem small_row {v : Site L → ℂ} (hε : 0 < ε) (hb : ∀ y, ‖v y‖ ≤ 1)
    (hl : (F.card:ℝ)*(1+|M|) < ε/2 * volume L)
    (ho : ∀ y, y ∉ F.image (project L) → dist (v y) (M:ℂ) < ε/2) :
    ∑ y, ‖v y - (M:ℂ)‖ < ε * volume L := by
  let A := F.image (project L)
  have he (x : Site L) : ‖v x - (M:ℂ)‖ ≤ ε/2 + if x ∈ A then 1+|M| else 0 := by
    split
    · have hi := norm_sub_le (v x) (M:ℂ)
      rw [Complex.norm_real,Real.norm_eq_abs] at hi
      linarith [hb x]
    rename_i hx
    rw [add_zero,← dist_eq_norm]
    exact (ho _ hx).le
  refine (sum_le_sum (s:=univ) fun x _ => he x).trans_lt ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter]
  have hs : univ.filter (fun x => x ∈ A) = A := by ext; simp
  rw [hs,sum_const,nsmul_eq_mul]
  have hk : (A.card:ℝ) ≤ (F.card:ℝ) := by exact_mod_cast (card_image_le (s:=F) (f:=project L))
  change volume L * _ + _ < _
  linarith [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 1+|M|)]

theorem orthogonal_control (hh : ∀ x y, g x y = g 0 (y-x))
    (ht : ∑ y, ‖g 0 y - (M:ℂ)‖ < ε * volume L)
    (f : Site L → ℂ) (hf : ∑ y, f y = 0) (hv : ∀ y, ‖f y‖ ≤ 1) (x : Site L) :
    ‖∑ y, g x y * f y‖ < ε * volume L := by
  have he : ∑ y, g x y * f y = ∑ y, (g x y - (M:ℂ)) * f y := by
    simp only [sub_mul,sum_sub_distrib,← Finset.mul_sum,hf,mul_zero,sub_zero]
  rw [he]
  refine (norm_sum_le _ _).trans_lt ((sum_le_sum fun y _ => ?_).trans_lt
    ((Equiv.sum_comp (Equiv.subRight x) (fun y => ‖g 0 y - (M:ℂ)‖)).trans_lt ht))
  rw [norm_mul,hh x y]
  exact mul_le_of_le_one_right (norm_nonneg _) (hv y)

end CubicXY.Heat
