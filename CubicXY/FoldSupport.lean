module

public import CubicXY.Occupied
public import CubicXY.Agreement

/-! Number constraints in the two-copy basis. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

open Tile

variable {X : Type} [Fintype X]

def intoRows (v : Wave (X × Bool)) := (mixers X)ᴴ *ᵥ v

theorem out_rows (v : Wave (X × Bool)) : mixers X *ᵥ intoRows v = v := by
  rw [intoRows,Matrix.mulVec_mulVec,(mixers_unit X).rev,Matrix.one_mulVec]

theorem rows_action (A : Op (X × Bool)) (v : Wave (X × Bool)) :
    foldOp A *ᵥ intoRows v = intoRows (A *ᵥ v) := by
  rw [foldOp,act,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,out_rows]
  rfl

theorem duplex_number (x : X) : duplex x x = conduct x x := by
  rw [conduct_diag,duplex,Fintype.sum_bool]
  have eq (a : Bool) : hop (x,a) (x,a) = onSite x (hop a a) := by
    rw [hop,hop,onSite,extend_mul]
    exact (congrArg₂ (· * ·) (onSite_ladder x a true) (onSite_ladder x a false)).symm
  have e : hop true true + hop false false = tileNum := by
    rw [hop,hop,← show (ladder false false)ᴴ = ladder false true from ladder_adj _ _,
      ← show (ladder true false)ᴴ = ladder true true from ladder_adj _ _]
    simp [ladder_rung,Matrix.conjTranspose_add,ket_adj,add_mul,mul_add,ket_mul,tileNum]
    abel
  rw [eq,eq,← e,onSite,onSite,onSite,extend_add]

theorem entry_number {σ τ : Row X} (h : mixers X (bits X τ) (bits X σ) ≠ 0) (x : X) :
    tileN (τ x) = tileN (σ x) := by
  have hh := fold_duplex x x
  rw [duplex_number,number_diagonal,foldOp,act] at hh
  have hc := congrArg (fun A => mixers X * A) hh
  rw [← mul_assoc,← mul_assoc,(mixers_unit X).rev,one_mul] at hc
  have he := congrFun (congrFun hc (bits X τ)) (bits X σ)
  simp only [rowDiag, Matrix.diagonal_mul,Matrix.mul_diagonal,Function.comp_apply,
    Equiv.symm_apply_apply] at he
  rw [mul_comm _ (mixers X _ _)] at he
  exact_mod_cast mul_left_cancel₀ h he

def packRow (ψ φ : Wave X) := intoRows (tensorWave ψ φ)

theorem rows_lift {ψ φ : Wave X} {τ : Row X}
    (h : tensorWave ψ φ (bits X τ) ≠ 0) :
    ∃ σ : Row X, packRow ψ φ (bits X σ) ≠ 0 ∧ ∀ x, tileN (τ x) = tileN (σ x) := by
  by_contra! hn
  apply h
  rw [← out_rows (tensorWave ψ φ),Matrix.mulVec,dotProduct,← (bits X).sum_comp]
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_cases he : mixers X (bits X τ) (bits X σ) = 0
  · rw [he,zero_mul]
  refine mul_eq_zero.mpr (.inr ?_)
  by_contra hq
  obtain ⟨x,hx⟩ := hn σ hq
  exact hx (entry_number he x)

def leftBits (τ : Row X) : Config X := (twins (bits X τ)).1

theorem row_count {ψ φ : Wave X} {m : ℤ} (hp : HasCount m ψ)
    {σ τ : Row X} (he : ∀ x, tileN (τ x) = tileN (σ x))
    (hv : tensorWave ψ φ (bits X τ) ≠ 0) {S : Finset X}
    (hc : (S.card : ℤ) = m) (hd : ∀ x ∈ S, σ x = d) : occupied (leftBits τ) = S := by
  have hk := hp (leftBits τ) (left_ne_zero_of_mul hv)
  rw [count_card] at hk
  symm
  apply Finset.eq_of_subset_of_card_le _ (by omega)
  intro x hx
  rw [mem_occupied]
  change base (τ x) false = true
  specialize he x
  rw [hd x hx] at he
  cases ht : τ x <;> rw [ht] at he <;> first | rfl | contradiction

theorem forbids_double {ψ φ : Wave X} {m : ℤ} (hp : HasCount m ψ)
    {σ : Row X} {S : Finset X} (hc : (S.card : ℤ) = m) (hd : ∀ x ∈ S, σ x = d)
    {x : X} (hx : x ∉ S) (hx' : σ x = d) : packRow ψ φ (bits X σ) = 0 := by
  rw [packRow,intoRows,Matrix.mulVec,dotProduct,← (bits X).sum_comp]
  refine Finset.sum_eq_zero fun τ _ => ?_
  by_cases ht : mixers X (bits X τ) (bits X σ) = 0
  · simp [ht]
  refine mul_eq_zero.mpr (.inr ?_)
  by_contra hv
  have he := entry_number ht
  apply hx
  rw [← row_count hp he hv hc hd,mem_occupied]
  change base (τ x) false = true
  specialize he x
  rw [hx'] at he
  cases hk : τ x <;> rw [hk] at he <;> first | rfl | contradiction

theorem imbalance_at [DecidableEq X] (v : Wave (X × Bool)) (τ : Row X) (x : X) :
    (onSite x deltaN *ᵥ v) (bits X τ) =
    ((if τ x = c then v (bits X τ) else 0) - (if τ x = s then v (bits X τ) else 0)) := by
  have hh : deltaN = ket c c - ket s s := by
    rw [deltaN,hop,hop,← show (ladder false false)ᴴ = ladder false true from ladder_adj _ _,
      ← show (ladder true false)ᴴ = ladder true true from ladder_adj _ _]
    simp [ladder_rung, Matrix.conjTranspose_add, ket_adj,add_mul,mul_add,ket_mul]
  have ha (i) : (onSite x (ket i i) *ᵥ v) (bits X τ) =
      if τ x = i then v (bits X τ) else 0 := by
    rw [site_action]
    split
    · rename_i h
      subst i
      rw [Function.update_eq_self]
    · rfl
  rw [hh,show onSite x (ket c c - ket s s) = _ - _ from extend_sub _ _ _,
    Matrix.sub_mulVec,Pi.sub_apply]
  exact congrArg₂ (· - ·) (ha _) (ha _)

theorem one_tile {i : Tile} (h : tileN i = 1) : i = c ∨ i = s := by
  cases i <;> simp_all [tileN]

theorem force_c [DecidableEq X] {ψ φ : Wave X} {m : ℤ} (hp : HasCount m ψ)
    {σ : Row X} {S : Finset X} (hc : (S.card : ℤ) = m) (hd : ∀ x ∈ S, σ x = d)
    {x : X} (hx : x ∉ S) (hx' : tileN (σ x) = 1)
    (hv : packRow ψ φ (bits X σ) ≠ 0) :
    packRow ψ φ (bits X (Function.update σ x c)) ≠ 0 := by
  have eh : (onSite x crossed *ᵥ packRow ψ φ) (bits X σ) = -packRow ψ φ (bits X σ) := by
    rw [← mixer_delta,← fold_site,packRow,rows_action,intoRows,intoRows,
      Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct,← (bits X).sum_comp,
      ← (bits X).sum_comp (fun j => (mixers X)ᴴ (bits X σ) j * tensorWave ψ φ j),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [imbalance_at]
    by_cases ht : mixers X (bits X τ) (bits X σ) = 0
    · simp [ht]
    by_cases hv' : tensorWave ψ φ (bits X τ) = 0
    · simp [hv']
    have he := entry_number ht
    have hn : x ∉ occupied (leftBits τ) := by rw [row_count hp he hv' hc hd]; exact hx
    rw [mem_occupied] at hn
    change ¬base (τ x) false = true at hn
    have hu := (he x).trans hx'
    have hs : τ x = s := (one_tile hu).resolve_left fun h => hn (by rw [h]; rfl)
    simp [hs]
  have he := one_tile hx'
  rcases he with he | he
  · rw [← he,Function.update_eq_self]
    exact hv
  by_contra hz
  rw [crossed,onSite,extend_smul,extend_sub,Matrix.smul_mulVec,Matrix.sub_mulVec,
    Pi.smul_apply,Pi.sub_apply] at eh
  change Complex.I • ((onSite x (ket c s) *ᵥ packRow ψ φ) (bits X σ) -
    (onSite x (ket s c) *ᵥ packRow ψ φ) (bits X σ)) = _ at eh
  simp [site_action,he,hz] at eh
  exact hv eh

end CubicXY
