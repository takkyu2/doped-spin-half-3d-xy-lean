module

public import CubicXY.Support

/-! Corner terms in the affine inequality on even tori. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Grid

open Test
variable {L n : ℕ} {r a : ℝ}

theorem index_corner {x : Coord L} (h : indexDist x = 0) : x = 0 ∨ x = half L := by
  have hh := x.val_lt
  rw [← ZMod.val_eq_zero]
  have he : (half L).val = (L+4)/2 := ZMod.val_natCast_of_lt (by omega)
  apply or_iff_not_imp_left.mpr
  intro hn
  apply ZMod.val_injective
  unfold indexDist at h
  split_ifs at h <;> omega

theorem cos_corner (he : Even (L+4)) (x y z : Bool) :
    gamma (offset (L:=L) x y z) =
      (changeSign x 1 + changeSign y 1 + changeSign z 1)/3 := by
  simpa only [add_zero,cosP,zero_tone,Complex.one_re] using
    gamma_shift he (0 : Site L) x y z

theorem corners (he : Even (L+4)) {p : Site L} (hw : weightP p = 0) :
    (p = 0 ∧ gamma p = 1) ∨
    ((p = offset true false false ∨ p = offset false true false ∨ p = offset false false true) ∧
      gamma p = 1/3) ∨ gamma p ≤ 0 := by
  obtain ⟨ha,hb,hc⟩ := (weightP_zero p).mp hw
  have hh (v : Coord L) (hv : indexDist v = 0) :
      ∃ x : Bool, v = if x then half L else 0 := by
    rcases index_corner hv with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  obtain ⟨x,hx⟩ := hh _ ha
  obtain ⟨y,hy⟩ := hh _ hb
  obtain ⟨z,hz⟩ := hh _ hc
  rw [show p = offset x y z from Prod.ext hx (Prod.ext hy hz),cos_corner he]
  cases x <;> cases y <;> cases z <;> norm_num [changeSign]
  rfl

def cornersPay (r : ℝ) (n : ℕ) (p : Site L) :=
  (if p=0 then test r n 1 else 0) +
  (if p=offset true false false then test r n (1/3) else 0) +
  (if p=offset false true false then test r n (1/3) else 0) +
  (if p=offset false false true then test r n (1/3) else 0)

theorem test_nn (r : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ test r n x := le_max_right _ _

theorem cornersPay_nn (r : ℝ) (n : ℕ) (p : Site L) : 0 ≤ cornersPay r n p := by
  unfold cornersPay
  have h₁ := test_nn r n 1
  have h₂ := test_nn r n (1/3)
  split_ifs <;> linarith

theorem cornersPay_sum (r : ℝ) (n L : ℕ) :
    ∑ p : Site L, cornersPay r n p = test r n 1 + 3*test r n (1/3) := by
  simp only [cornersPay,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  ring

theorem cornersPay_le (hr : 0 < r) (hr' : r ≤ 1/2) (hn : 1 ≤ n)
    (he : Even (L+4)) {p : Site L} (hw : weightP p = 0) :
    test r n (gamma p) ≤ cornersPay r n p := by
  rcases corners he hw with ⟨hp,hg⟩|⟨hp,hg⟩|hg
  · rw [hg,cornersPay,ite_eq_left hp]
    have ht := test_nn r n (1/3)
    split_ifs <;> linarith
  · rw [hg,cornersPay]
    have h₁ := test_nn r n 1
    have h₂ := test_nn r n (1/3)
    rcases hp with hp|hp|hp <;> rw [ite_eq_left hp] <;> split_ifs <;> linarith
  rw [test_cut hr hr' hn hg]
  exact cornersPay_nn _ _ _

theorem restricted_nn (r : ℝ) (n : ℕ) (p : Site L) : 0 ≤ restricted r n p := by
  unfold restricted; split
  · exact div_nonneg (even_pow_nn _ _) (Real.sqrt_nonneg _)
  exact le_rfl

end CubicXY.Grid
