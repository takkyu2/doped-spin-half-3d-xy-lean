module

public import CubicXY.ThermalTorus
public import CubicXY.Characters

/-! Alternating strips on a cyclic coordinate, with arbitrary period and no divisibility condition. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {d : ℕ}

def spanCoord (z : Coord L) : ℕ := min z.val (-z).val

def stripe (d : ℕ) (z : Coord L) := decide ((z.val/d)%2=0)

def cut (d : ℕ) (u v : Coord L) : ℝ := if stripe d u = stripe d v then 0 else 1

def cutRate (d : ℕ) (u : Coord L) :=
  (L+4:ℝ)⁻¹ * ∑ y, cut d y (y+u)

theorem cut_nn (d : ℕ) (u v : Coord L) : 0 ≤ cut d u v := by unfold cut; split <;> norm_num

theorem cut_sym (d : ℕ) (u v : Coord L) : cut d u v = cut d v u := by
  simp only [cut,eq_comm]

theorem cut_tri (d : ℕ) (u v w : Coord L) : cut d u w ≤ cut d u v + cut d v w := by
  unfold cut
  split_ifs <;> first | norm_num; done | grind

theorem cutRate_nn (d : ℕ) (u : Coord L) : 0 ≤ cutRate d u :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => cut_nn _ _ _)

@[simp] theorem cutRate_zero (d : ℕ) : cutRate d (0 : Coord L) = 0 := by simp [cutRate,cut]

theorem cutRate_neg (d : ℕ) (u : Coord L) : cutRate d (-u) = cutRate d u := by
  unfold cutRate
  rw [← Equiv.sum_comp (Equiv.addRight u) (fun y => cut d y (y + -u))]
  simp only [Equiv.coe_addRight,add_neg_cancel_right]
  exact congrArg _ (sum_congr rfl fun y _ => cut_sym d _ _)

theorem cutRate_tri (d : ℕ) (u v : Coord L) :
    cutRate d (u+v) ≤ cutRate d u + cutRate d v := by
  rw [cutRate,cutRate,cutRate,← mul_add,← Equiv.sum_comp (Equiv.addRight u)
    (fun y => cut d y (y + v)),← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by positivity)
  rw [← add_assoc]
  exact cut_tri d _ _ _

theorem cutRate_diff (d : ℕ) (u v : Coord L) :
    |cutRate d (u+v) - cutRate d u| ≤ cutRate d v := by
  have h := cutRate_tri d (u+v) (-v)
  rw [add_neg_cancel_right,cutRate_neg] at h
  rw [abs_le]
  constructor <;> linarith [cutRate_tri d u v]

theorem crosses (u y : Coord L) (hd : 0 < u.val) (hy : y.val + u.val < L+4) :
    cut u.val y (y+u) = 1 := by
  rw [cut,ite_eq_right]
  simp only [stripe,ZMod.val_add_of_lt hy,Nat.add_div_right _ hd]
  simp only [decide_eq_decide]
  omega

theorem cutRate_short (u : Coord L) (hd : 0 < u.val) (hs : 2*u.val ≤ L+4) :
    1/2 ≤ cutRate u.val u := by
  have hh (y : Coord L) : 1 ≤ cut u.val y (y+u) + cut u.val y (y+ -u) := by
    by_cases hy : y.val + u.val < L+4
    · rw [crosses u y hd hy]; exact le_add_of_nonneg_right (cut_nn _ _ _)
    have ha := y.val_lt
    let z : Coord L := ↑(y.val - u.val)
    have hz : z.val = y.val - u.val := ZMod.val_natCast_of_lt (by omega)
    have hi : z.val + u.val < L+4 := by omega
    have he : z + u = y := ZMod.val_injective _ (by rw [ZMod.val_add_of_lt hi]; omega)
    have he' : y + -u = z := by rw [← he,add_neg_cancel_right]
    rw [he',cut_sym _ y z]
    have hx := crosses u z hd hi
    rw [he] at hx
    rw [hx]
    exact le_add_of_nonneg_left (cut_nn _ _ _)
  have hi := sum_le_sum (s:=univ) fun y _ => hh y
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,sum_add_distrib] at hi
  have hz := cutRate_neg u.val u
  unfold cutRate at hz ⊢
  have hl : (0:ℝ) < L+4 := by positivity
  push_cast at hi
  have hv := mul_le_mul_of_nonneg_left hi (inv_pos.mpr hl).le
  rw [inv_mul_cancel₀ hl.ne',mul_add] at hv
  linarith

theorem cutRate_span (u : Coord L) (hd : 0 < spanCoord u) : 1/2 ≤ cutRate (spanCoord u) u := by
  have hu : u ≠ 0 := by intro he; simp [he,spanCoord] at hd
  let _ : NeZero u := ⟨hu⟩
  have hv := ZMod.val_neg_of_ne_zero u
  unfold spanCoord at *
  rcases le_total u.val (-u).val with he|he
  · rw [min_eq_left he]
    exact cutRate_short u (by omega) (by omega)
  rw [min_eq_right he,← cutRate_neg]
  exact cutRate_short (-u) (by omega) (by omega)


theorem cut_step (d : ℕ) (y : Coord L) :
    cut d y (y+1) ≤ (↑((y+1).val / d) : ℝ) - ↑(y.val / d) +
      if y = last L then (↑((L+4)/d : ℕ):ℝ)+1 else 0 := by
  by_cases he : y = last L
  · rw [ite_eq_left he]
    have h : (↑(y.val / d) : ℝ) ≤ ↑((L+4)/d : ℕ) := by
      exact_mod_cast Nat.div_le_div_right y.val_lt.le
    have hv : cut d y (y+1) ≤ 1 := by unfold cut; split <;> norm_num
    linarith [Nat.cast_nonneg (α:=ℝ) ((y+1).val/d)]
  rw [ite_eq_right he,add_zero]
  have hm : y.val / d ≤ (y+1).val / d := Nat.div_le_div_right (by rw [next_val y he]; omega)
  rcases hm.eq_or_lt with hh|hh
  · simp [cut,stripe,hh]
  have hv : (↑(y.val / d) : ℝ)+1 ≤ ↑((y+1).val / d) := by exact_mod_cast hh
  unfold cut
  split <;> linarith

theorem cutRate_one (hd : 0 < d) (he : d ≤ L+4) : cutRate d (1 : Coord L) ≤ 2/(d:ℝ) := by
  have hc := Equiv.sum_comp (Equiv.addRight 1) (fun y : Coord L => (↑(y.val/d):ℝ))
  simp only [Equiv.coe_addRight] at hc
  have h := sum_le_sum (s:=univ) fun (y : Coord L) _ => cut_step d y
  rw [sum_add_distrib,sum_sub_distrib,Finset.sum_ite_eq',ite_eq_left (mem_univ _),
    hc,sub_self,zero_add] at h
  have hm : (↑((L+4)/d : ℕ) : ℝ) * d ≤ L+4 := by exact_mod_cast Nat.div_mul_le_self (L+4) d
  have hv : (d:ℝ) ≤ L+4 := by exact_mod_cast he
  rw [cutRate,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hm,hv,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) d)]

theorem axis_add (x y : Site L) (k : Axis) :
    component (x+y) k = component x k + component y k := by
  fin_cases k <;> rfl

theorem axis_neg (x : Site L) (k : Axis) : component (-x) k = -component x k := by
  fin_cases k <;> rfl

theorem cutRate_step (hd : 0 < d) (he : d ≤ L+4) (k j : Axis) :
    cutRate d (component (project L (step j)) k) ≤ 2/(d:ℝ) := by
  have hi : component (project L (step j)) k = if k=j then 1 else 0 := by
    fin_cases k <;> fin_cases j <;> simp [component,step,project]
  rw [hi]
  split
  · exact cutRate_one hd he
  rw [cutRate_zero]; positivity

end CubicXY.Heat
