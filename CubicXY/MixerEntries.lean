module

public import CubicXY.GrandWidth
public import CubicXY.FoldSupport

/-! The chosen product mixer has explicit entries up to a common phase. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

open Tile

def impulse (σ : Row X) : Wave (X × Bool) := Pi.single (bits X σ) 1

@[simp] theorem impulse_row (σ τ : Row X) :
    impulse σ (bits X τ) = if τ = σ then 1 else 0 := by
  simp [impulse,Pi.single_apply]

theorem revive (τ : Row X) (x : X) :
    onSite x (ket (τ x) e) *ᵥ impulse (Function.update τ x e) = impulse τ := by
  funext i
  obtain ⟨σ,rfl⟩ := (bits X).surjective i
  rw [site_action,impulse_row,impulse_row]
  by_cases h : σ = τ
  · subst τ; simp
  rw [ite_eq_right h]
  split
  · rename_i he
    rw [ite_eq_right]
    intro hh
    apply h
    funext y
    by_cases hy : y = x
    · exact hy.symm ▸ he
    simpa only [Function.update_of_ne hy] using congrFun hh y
  rfl

theorem act_vacuum (a : Tile) :
    act mixer (ket a e) = ∑ i, conj (uEntry a i) • ket i e := by
  refine tile_ext fun i j => ?_
  simp only [act,Matrix.mul_apply]
  simp_rw [← base.sum_comp]
  simp only [conjTranspose_apply,mixer_entry,
    ket_entry,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  cases j <;> cases a <;> simp [tile_sum,uEntry]

theorem mix_impulse (τ σ : Row X) (x : X) :
    intoRows (impulse τ) (bits X σ) =
      conj (uEntry (τ x) (σ x)) *
        intoRows (impulse (Function.update τ x e)) (bits X (Function.update σ x e)) := by
  have he := rows_action (onSite x (ket (τ x) e)) (impulse (Function.update τ x e))
  rw [revive,fold_site,act_vacuum,onSite,extend_sum] at he
  rw [← he,Matrix.sum_mulVec,Finset.sum_apply]
  simp only [extend_smul,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,
    ← show ∀ a, onSite x (ket a e) = extendOp (rung x) (ket a e) from fun _ => rfl,
    site_action,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

def mixerScalar (X : Type) [Fintype X] :=
  intoRows (impulse (fun _ : X => e)) (bits X (fun _ => e))

theorem mix_product (S : Finset X) (τ σ : Row X)
    (hh : ∀ i ∉ S, τ i = e ∧ σ i = e) :
    intoRows (impulse τ) (bits X σ) =
      (∏ i ∈ S, conj (uEntry (τ i) (σ i))) * mixerScalar X := by
  induction S using Finset.induction_on generalizing τ σ with
  | empty =>
    have ht : τ = fun _ => e := funext fun i => (hh i (by simp)).1
    have hs : σ = fun _ => e := funext fun i => (hh i (by simp)).2
    rw [ht,hs,prod_empty,one_mul]
    rfl
  | @insert x S hx ih =>
    rw [mix_impulse τ σ x,ih,prod_insert hx,mul_assoc]
    · congr 2
      exact prod_congr rfl fun i hi => by
        have hm : i ≠ x := ne_of_mem_of_not_mem hi hx
        rw [Function.update_of_ne hm,Function.update_of_ne hm]
    intro i hi
    by_cases he : i = x
    · subst i; simp
    rw [Function.update_of_ne he,Function.update_of_ne he]
    exact hh i (by simp [he,hi])

theorem mix_entry (τ σ : Row X) :
    (mixers X)ᴴ (bits X σ) (bits X τ) =
      (∏ i, conj (uEntry (τ i) (σ i))) * mixerScalar X := by
  have he := mix_product univ τ σ (by simp)
  simpa [intoRows,impulse,Matrix.mulVec_single] using he

end CubicXY.Heat
