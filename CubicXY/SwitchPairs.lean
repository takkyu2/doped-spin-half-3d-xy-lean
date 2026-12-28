module

public import CubicXY.SwitchEntropy
public import CubicXY.HotPairs

/-! Exact local and cross-layer correlations under the strip exchange. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {m : Table (Site L)} {d : ℕ}

/-- Vanishing one-point functions before the site permutation. -/
def NoSingle (m : Table X) : Prop := ∀ (x : X) (b : Bool), m [(x,b)] = 0

def mixedHop (p : Table Layers) (b c : Bool) (v : Cell) :=
  p [((0,b),true),((v,c),false)]

theorem product_two (h : Homogeneous m) (h₀ : NoSingle m) (x y : Site L) (b c : Bool) :
    productState m m [((x,b),true),((y,c),false)] =
      (if b=c then (1:ℂ) else 0) * boxPair m (y-x) := by
  have he : boxPair m (y-x) = m [(x,true),(y,false)] := by
    rw [← h.pair x,add_sub_cancel,← hop_word,h.rep.word]
  cases b <;> cases c <;> simp [productState,selectW,he,ensemble_empty h.1,h₀ _ _]

def agreeBit (b c : Bool) (d : ℕ) (a v : Coord L) : ℝ :=
  if (b ^^ stripe d a) = (c ^^ stripe d (a+v)) then 1 else 0

theorem agreeBit_eq (b c : Bool) (d : ℕ) (a v : Coord L) :
    agreeBit b c d a v = if b=c then 1-cut d a (a+v) else cut d a (a+v) := by
  unfold agreeBit cut
  cases b <;> cases c <;> cases stripe d a <;> cases stripe d (a+v) <;> norm_num

theorem agreeBit_sum (b c : Bool) (d : ℕ) (a v : Coord L) (z : ℂ) :
    (∑ r, (L+4:ℝ)⁻¹ • ((agreeBit b c d (r+a) v:ℂ) * z)) =
      ((if b=c then 1-cutRate d v else cutRate d v:ℝ):ℂ) * z := by
  have he : (L+4:ℝ)⁻¹ * ∑ r, agreeBit b c d (r+a) v =
      if b=c then 1-cutRate d v else cutRate d v := by
    have he := Equiv.sum_comp (Equiv.addRight a) (fun r => agreeBit b c d r v)
    simp only [Equiv.coe_addRight] at he
    rw [he]
    simp only [agreeBit_eq]
    by_cases hb : b = c
    · rw [ite_eq_left hb,cutRate]
      simp only [ite_eq_left hb,sum_sub_distrib,mul_sub,Finset.mul_sum,mul_one,stripe_weights]
    simp only [ite_eq_right hb,cutRate]
  rw [← he,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
  simp only [← Complex.coe_smul,smul_eq_mul,mul_assoc]

theorem switched_pair (h : Homogeneous m) (h₀ : NoSingle m) (z : Site L) (k : Axis) (d : ℕ)
    (b c : Bool) (v : Cell) :
    let u := project L v + carry z c - carry z b
    mixedHop (periodicPair (switched m z k d)) b c v =
      ((if b=c then 1-cutRate d (component u k) else cutRate d (component u k):ℝ):ℂ) *
        boxPair m u := by
  intro u
  rw [← agreeBit_sum b c d (component (carry z b) k)]
  simp only [mixedHop,periodicPair,pairProject,relabel_cons,relabel_nil,project_zero,switched,
    Finset.sum_apply,Pi.smul_apply,pull_apply,switchSites,Function.Embedding.coeFn_mk,zero_add,
    product_two h h₀]
  refine sum_congr rfl fun y _ => ?_
  have he : y + component (carry z b) k + component u k = y + component (project L v + carry z c) k := by
    rw [add_assoc,← axis_add,show carry z b + u = project L v + carry z c by
      unfold u; abel]
  simp only [agreeBit,he,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
  rfl

theorem switched_same (h : Homogeneous m) (h₀ : NoSingle m) (z : Site L) (k : Axis) (d : ℕ)
    (b : Bool) (v : Cell) :
    corr (marginal (periodicPair (switched m z k d)) b) 0 v =
      ((1-cutRate d (component (project L v) k):ℝ):ℂ) * corr (periodic m) 0 v := by
  simpa only [add_sub_cancel_right,ite_true,h.project] using!
    switched_pair h h₀ z k d b b v

theorem boxPair_neg (h : Homogeneous m) (x : Site L) :
    boxPair m (-x) = conj (boxPair m x) := by
  simpa [boxPair] using h.back 0 x


theorem switched_forward (h : Homogeneous m) (h₀ : NoSingle m) (z : Site L) (k : Axis) (d : ℕ)
    (v : Cell) :
    mixedHop (periodicPair (switched m z k d)) false true v =
      (cutRate d (component (z+project L v) k):ℂ) * boxPair m (z+project L v) := by
  simpa [carry,add_comm] using switched_pair h h₀ z k d false true v

theorem switched_backward (h : Homogeneous m) (h₀ : NoSingle m) (z : Site L) (k : Axis) (d : ℕ)
    (v : Cell) :
    conj (mixedHop (periodicPair (switched m z k d)) true false v) =
      (cutRate d (component (z-project L v) k):ℂ) * boxPair m (z-project L v) := by
  have he := switched_pair h h₀ z k d true false v
  simp only [carry,ite_true,Bool.false_eq_true,ite_false,add_zero] at he
  rw [he,ite_eq_right (by decide : true ≠ false),show project L v - z = -(z - project L v) by abel,axis_neg,cutRate_neg,
    boxPair_neg h,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]

theorem boxPair_bound (h : Homogeneous m) (x : Site L) : ‖boxPair m x‖ ≤ 1 := by
  rw [boxPair,← hop_word,h.rep.word]
  exact ensemble_bound h.1 _

end CubicXY.Heat
