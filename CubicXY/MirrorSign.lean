module

public import CubicXY.MixerEntries

/-! Cancellation within each number sector for an arbitrary spatial involution. -/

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

theorem mixer_vacuum (σ : Row X) :
    (mixers X)ᴴ (bits X σ) (bits X (fun _ => e)) =
      if σ = fun _ => e then mixerScalar X else 0 := by
  rw [mix_entry]
  split
  · rename_i h
    subst σ
    simp [uEntry]
  rename_i h
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  rw [Finset.prod_eq_zero (mem_univ x),zero_mul]
  cases he : σ x <;> simp_all [uEntry]

theorem mixer_phase (X : Type) [Fintype X] :
    conj (mixerScalar X) * mixerScalar X = 1 := by
  let i := bits X (fun _ => e)
  have h := congrFun (congrFun (mixers_unit X).rev i) i
  rw [Matrix.mul_apply,Matrix.one_apply_eq,← (bits X).sum_comp] at h
  have he (σ : Row X) : mixers X i (bits X σ) = conj ((mixers X)ᴴ (bits X σ) i) := by
    simp [conjTranspose_apply]
  simp only [he,i,mixer_vacuum] at h
  simpa [apply_ite (starRingEnd ℂ),ite_mul,mul_ite] using h

def letter (i j : Bool) (a : Tile) : ℂ :=
  conj (uEntry (base.symm (fun b => if b then j else i)) a)

theorem letter_fixed (i : Bool) (a : Tile) : 0 ≤ letter i i a := by
  cases i <;> cases a <;> simp [letter,base,uEntry]

theorem letter_pair (i j : Bool) (a : Tile) : 0 ≤ letter i j a * letter j i a := by
  cases i <;> cases j <;> cases a <;>
    simp [letter,base,uEntry] <;> ring_nf <;> simp [Complex.I_sq,rt_sq]

theorem letter_cancel (i j : Bool) {a b : Tile} (h : a ≠ b) :
    letter j i a * letter i j b = -(letter i j a * letter j i b) := by
  cases i <;> cases j <;> cases a <;> cases b <;>
    simp_all [letter,base,uEntry]

def jointCoeff (r : Equiv.Perm X) (σ : Row X) (i : Config X) :=
  ∏ x, letter (i x) (i (r x)) (σ x)

theorem joint_good (r : Equiv.Perm X) (hr : Function.Involutive r) (σ : Row X)
    (hs : ∀ x, σ (r x) = σ x) (i : Config X) : 0 ≤ jointCoeff r σ i := by
  suffices ∀ S : Finset X, (∀ x ∈ S, r x ∈ S) →
      0 ≤ ∏ x ∈ S, letter (i x) (i (r x)) (σ x) from this univ (by simp)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · simp [he]
    rw [← Finset.mul_prod_erase _ _ hx]
    by_cases he : r x = x
    · rw [he]
      refine mul_nonneg (letter_fixed _ _) (ih _ (erase_ssubset hx) ?_)
      intro y hy
      rw [mem_erase] at hy ⊢
      exact ⟨fun h => hy.1 (r.injective (h.trans he.symm)),hS y hy.2⟩
    have hm : r x ∈ S.erase x := mem_erase.mpr ⟨he,hS x hx⟩
    rw [← Finset.mul_prod_erase _ _ hm,hr,hs,← mul_assoc]
    refine mul_nonneg (letter_pair _ _ _) (ih _ ((erase_ssubset hm).trans (erase_ssubset hx)) ?_)
    intro y hy
    simp only [mem_erase] at hy ⊢
    exact ⟨fun h => hy.2.1 (r.injective h),fun h => hy.1 ((hr y).symm.trans (congrArg r h)),
      hS y hy.2.2⟩

theorem joint_bad (r : Equiv.Perm X) (hr : Function.Involutive r) (σ : Row X)
    (x : X) (h : σ (r x) ≠ σ x) (i : Config X) :
    jointCoeff r σ (i ∘ Equiv.swap x (r x)) = -(jointCoeff r σ i) := by
  have hn : r x ≠ x := fun he => h (congrArg σ he)
  have hx : x ∈ (univ : Finset X) := mem_univ _
  have hm : r x ∈ univ.erase x := mem_erase.mpr ⟨hn, mem_univ _⟩
  let j := i ∘ Equiv.swap x (r x)
  have he : (∏ y ∈ (univ.erase x).erase (r x), letter (j y) (j (r y)) (σ y)) =
      ∏ y ∈ (univ.erase x).erase (r x), letter (i y) (i (r y)) (σ y) := by
    refine prod_congr rfl fun y hy => ?_
    simp only [mem_erase] at hy
    have h₁ : r y ≠ x := fun e => hy.1 ((hr y).symm.trans (congrArg r e))
    have h₂ : r y ≠ r x := fun e => hy.2.1 (r.injective e)
    simp only [j,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hy.2.1 hy.1,
      Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  unfold jointCoeff
  rw [← Finset.mul_prod_erase _ _ hx,← Finset.mul_prod_erase _ _ hm,he,
    ← Finset.mul_prod_erase _ (fun y => letter (i y) (i (r y)) (σ y)) hx,
    ← Finset.mul_prod_erase _ _ hm]
  simp only [Function.comp_apply,hr x,Equiv.swap_apply_left,Equiv.swap_apply_right,
    ← mul_assoc]
  rw [letter_cancel (i x) (i (r x)) (Ne.symm h),neg_mul]

end CubicXY.Heat
