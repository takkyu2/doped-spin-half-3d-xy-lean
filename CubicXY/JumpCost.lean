module

public import CubicXY.OneTransition

/-! A uniform bound on the energy cost of insertion and removal. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {L : ℕ} {m : Table X} {t T : ℝ}

theorem ad_word (hm : m ∈ ensembles X) (x y z : X) (k : Bool) :
    -2 ≤ (moment m ((ladder x k)ᴴ * adOp (hop y z) (ladder x k))).re := by
  have hr : Rep m := ensemble_family hm
  have he : (ladder x k)ᴴ * adOp (hop y z) (ladder x k) =
      wordOp [(x,!k),(y,true),(z,false),(x,k)] -
      wordOp [(x,!k),(x,k),(y,true),(z,false)] := by
    simp only [ladder_adj,adOp,hop,Matrix.mul_sub,Matrix.mul_assoc,wordOp_cons,
      wordOp_nil,Matrix.mul_one]
  rw [he,moment_sub,hr.word,hr.word,Complex.sub_re]
  have hb (w) := abs_le.mp ((Complex.abs_re_le_norm _).trans (ensemble_bound hm w))
  linarith [(hb [(x,!k),(y,true),(z,false),(x,k)]).1,(hb [(x,!k),(x,k),(y,true),(z,false)]).2]

theorem term_cost (ha : 0 ≤ a) {p : Table (Site L)} (hp : p ∈ ensembles (Site L))
    (x : Site L) (k : Bool) (e : Event L) :
    -(4*a) ≤ (moment p ((ladder x k)ᴴ * adOp (term a e) (ladder x k))).re := by
  rcases e with ⟨y,_|d⟩
  · change _ ≤ (moment p ((ladder x k)ᴴ * adOp 0 _)).re
    simp [adOp,moment]; positivity
  simp only [term,bond,hop_adj,smul_ad,linear_ad,Matrix.mul_smul,Matrix.mul_add,
    moment_smul,moment_add,real_mul_re,Complex.add_re]
  linarith [mul_le_mul_of_nonneg_left (ad_word hp x y (y + project L (step d)) k) ha,
    mul_le_mul_of_nonneg_left (ad_word hp x (y + project L (step d)) y k) ha]

theorem spared_zero (a : ℝ) (x : Site L) (k : Bool) : adOp (spared a x) (ladder x k) = 0 := by
  rw [spared_eq,sum_ad]
  refine sum_eq_zero fun e he => ?_
  have h := not_or.mp (mt (hits_iff _ _).mpr (mem_compl.mp he))
  rcases e with ⟨y,_|d⟩
  · simp [adOp,term]
  have h₁ : x ≠ y := fun hx => h.1 ⟨(),hx⟩
  have h₂ : x ≠ y + project L (step d) := fun hx => h.2 ⟨(),hx⟩
  have hh (z : Site L) (hz : x ≠ z) (b) : Commute (ladder x k) (ladder z b) :=
    ladder_commute hz k b
  rw [adOp,sub_eq_zero]
  simp only [term,bond,hop_adj]
  unfold hop
  exact ((((hh y h₁ true).mul_right (hh _ h₂ false)).add_right
    ((hh _ h₂ true).mul_right (hh _ h₁ false))).smul_right _).symm.eq

theorem jump_cost (ha : 0 ≤ t/T) {p : Table (Site L)} (hp : p ∈ ensembles (Site L))
    (x : Site L) (k : Bool) :
    -(32*(t/T)) ≤ (moment p ((ladder x k)ᴴ *
      (gen t T 0 L * ladder x k - ladder x k * gen t T 0 L))).re := by
  let S := hits (CubicXY.single x)
  have he : gen t T 0 L = (∑ e ∈ S, term (t/T) e) + spared (t/T) x := by
    rw [← term_total,spared_eq]
    exact (Finset.sum_add_sum_compl S _).symm
  change _ ≤ (moment p (_ * adOp (gen t T 0 L) (ladder x k))).re
  rw [he,linear_ad,spared_zero,add_zero,sum_ad,Finset.mul_sum,moment_sum,Complex.re_sum]
  refine le_trans ?_ (sum_le_sum fun e _ => term_cost ha hp x k e)
  rw [Finset.sum_const,nsmul_eq_mul]
  have hs : (S.card : ℝ) ≤ 8 := by simpa using hits_card (CubicXY.single x)
  nlinarith

theorem Levels.entry_charge (s : Levels H) (x : X) (k : Bool) (j i : Config X)
    (h : s.mat (ladder x k) j i ≠ 0) :
    (s.N j:ℤ) - s.N i = if k then 1 else -1 := by
  have he := congrArg (fun A => s.mat A j i) (comm_num_ladder x k)
  simp only [mat_sub,mat_mul,s.numbers,Matrix.sub_apply,diagonal_mul,mul_diagonal,
    mat_smul,Matrix.smul_apply,smul_eq_mul] at he
  rw [mul_comm _ (s.N i:ℂ),← sub_mul] at he
  have hn := mul_right_cancel₀ h he
  cases k <;> simp at hn ⊢ <;> exact_mod_cast hn

end CubicXY.Heat
