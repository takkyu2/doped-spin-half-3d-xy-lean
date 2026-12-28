module

public import CubicXY.ThermalSquare

/-! One static test of the symmetric imaginary-time overlap. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {U : Op X}

theorem time_neutral {H : Op (Site L)} (hh : H.IsHermitian) (hc : Commute (numOp _) H)
    (p : Site L) (d : ℝ) : Commute (numOp _) (atTime H (bMode p) d) := by
  have hm (s : ℝ) : adOp (numOp _) (flow H s) = 0 :=
    sub_eq_zero.mpr ((hc.smul_right s).exp_right.eq)
  have hp : adOp (numOp _) (evolve H d (bMode p)ᴴ) = evolve H d (bMode p)ᴴ := by
    rw [evolve,ad_product,ad_product,hm,hm,ad_raise,zero_mul,mul_zero,zero_add,add_zero]
  have hn : adOp (numOp _) (evolve H (-d) (bMode p)) = -evolve H (-d) (bMode p) := by
    rw [evolve,ad_product,ad_product,hm,hm,ad_lower,zero_mul,mul_zero,zero_add,add_zero,
      mul_neg,neg_mul]
  apply sub_eq_zero.mp
  change adOp _ _ = _
  rw [atTime,evolve_adj hh,neg_neg,ad_product,hp,hn,mul_neg,add_neg_cancel]

theorem weave_adj (hu : U.IsHermitian) (A B : Op X) : weave U Aᴴ Bᴴ = weave U A B := by
  rw [weave_cycle,weave,weave,← Complex.conj_re (U*A*U*B).trace,starRingEnd_apply,
    ← trace_conjTranspose,conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,hu.eq]
  simp only [← mul_assoc]
  rw [trace_mul_cycle (Bᴴ*U) Aᴴ U]
  simp only [mul_assoc]

theorem spread_double (hh : H.IsHermitian) (hu : U.IsHermitian)
    (ha : A.IsHermitian) (hb : B.IsHermitian) (d : ℝ) :
    spread H U A B d = 2*weave U (evolve H d A) (evolve H (-d) B) := by
  have he := weave_adj hu (evolve H d A) (evolve H (-d) B)
  rw [evolve_adj hh,evolve_adj hh,neg_neg,ha.eq,hb.eq] at he
  rw [spread,he,two_mul]

def swapped (H U B : Op X) (s : ℝ) :=
  weave U (evolve H s Bᴴ * B) (evolve H (-s) Bᴴ * B)

theorem spread_swapped (hh : H.IsHermitian) (hu : U.IsHermitian) (B : Op X) (d : ℝ) :
    spread H U (atTime H B d) (atTime H B (-d)) d = 2*swapped H U B (2*d) := by
  rw [spread_double hh hu (time_herm _ _ _) (time_herm _ _ _)]
  simp only [atTime,evolve_mul,evolve_adj hh,evolve_twice,neg_neg,add_neg_cancel,
    neg_add_cancel,evolve_zero,mul_neg,← two_mul,swapped]

theorem swapped_flip (H U B : Op X) (s : ℝ) :
    swapped H U B (-s) = swapped H U B s := by rw [swapped,neg_neg,weave_cycle]; rfl

theorem weave_error (hu : U.IsHermitian) (B C F : Op X) :
    weave U C (Fᴴ*B) = hsPair (F*U) (B*U*C) := by
  rw [weave,hsPair,conjTranspose_mul,hu.eq,← mul_assoc,← mul_assoc]
  simp only [mul_assoc]
  rw [trace_mul_comm U (C * (U * (Fᴴ * B)))]
  simp only [mul_assoc]
  rw [trace_mul_comm C]
  simp only [mul_assoc]

def trade (H U B : Op X) (s : ℝ) :=
  hsSq (evolve H s B * U) + ‖adOp B (evolve H s Bᴴ)‖^2 * hsSq (B*U)

theorem trade_nn (H U B : Op X) (s : ℝ) : 0 ≤ trade H U B s :=
  add_nonneg (hs_nn _) (mul_nonneg (sq_nonneg _) (hs_nn _))

section
variable {H U : Op (Site L)}

theorem overlap_trade (hh : H.IsHermitian) (hu : U.IsHermitian) (p : Site L) (s : ℝ) :
    |overlapAt H U p s - swapped H U (bMode p) s| ≤ trade H U (bMode p) s := by
  let B := bMode p
  let C := adOp B (evolve H s Bᴴ)
  let F := evolve H s B
  have he : overlapAt H U p s = weave U (B*evolve H s Bᴴ) (evolve H (-s) Bᴴ*B) := by
    simp only [overlapAt,hsPair,rising,evolve_zero,neg_zero,conjTranspose_mul,
      conjTranspose_conjTranspose,hu.eq,weave,mul_assoc,B]
    rw [trace_mul_comm (bMode p)]
    simp only [mul_assoc]
  have hd : overlapAt H U p s - swapped H U B s = weave U C (Fᴴ*B) := by
    rw [he,swapped]
    simp only [weave,C,F,evolve_adj hh,adOp,mul_sub,sub_mul,trace_sub,Complex.sub_re]
  rw [hd,weave_error hu]
  exact (hs_young _ _).trans (add_le_add le_rfl (hs_right _ _))

theorem overlap_same (hh : H.IsHermitian) (hu : U.IsHermitian) (p : Site L) :
    hsSq (rising H U p 0) ≤ weave U ((bMode p)ᴴ*bMode p) ((bMode p)ᴴ*bMode p) +
      trade H U (bMode p) 0 := by
  have h := (abs_le.mp (overlap_trade hh hu p 0)).2
  simp only [overlapAt,swapped,neg_zero,evolve_zero] at h
  rw [hsSq]
  linarith

theorem overlap_bottom (S : Levels H) (q : Option ℕ) (c : ℝ) (p : Site L) (hs : |a| ≤ 1/4) :
    let U := halfState H q c
    let B := bMode p
    2*weave U (Bᴴ*B) (Bᴴ*B) ≤ overlapEven H U p a + (trade H U B a + trade H U B (-a) +
      cost2 H U (atTime H B (a/2)) + cost2 H U (atTime H B (-(a/2)))) := by
  let V := halfState H q c
  have hh := S.selfadjoint
  have hu := S.half_herm q c
  have hn (d) := time_neutral hh S.num_move p d
  have hf := S.spread_cost (time_herm _ _ _) (time_herm _ _ _) (hn (a/2)) (hn (-(a/2)))
    q c (d:=a/2) (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  dsimp only at hf ⊢
  rw [spread_swapped hh hu,show 2*(a/2)=a by ring] at hf
  have he := (abs_le.mp (overlap_trade hh hu p a)).1
  have hg := (abs_le.mp (overlap_trade hh hu p (-a))).1
  rw [swapped_flip] at hg
  rw [overlapEven]
  linarith only [hf,he,hg,S.neighbour q c (bMode p) (a/2)]

end

end CubicXY.Heat
