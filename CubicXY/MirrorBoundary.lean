module

public import CubicXY.MirrorSign

/-! A single projected thermal trace has a nonnegative boundary in the folded basis. -/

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

def asWave (A : Op X) : Wave (X × Bool) :=
  fun i => A (twins i).1 (twins i).2

def bend (r : Equiv.Perm X) (A : Op X) := asWave (A * transfer r)

def boundary (r : Equiv.Perm X) (q : Option ℕ) := bend r (mask X q)

def flatten (v : Wave (X × Bool)) := conj (mixerScalar X) • intoRows v

def sectorWeight (q : Option ℕ) (i : Config X) := mask X q i i

theorem mask_diag (q : Option ℕ) :
    mask X q = diagonal (sectorWeight q) := by
  cases q <;> ext i j : 1 <;> simp [sectorWeight,mask,diagonal_apply,Matrix.one_apply]

theorem sectorWeight_perm (q : Option ℕ) (i : Config X) (r : Equiv.Perm X) :
    sectorWeight q (i ∘ r) = sectorWeight q i := by
  cases q <;> simp [sectorWeight,mask,count_perm]

theorem boundary_apply (r : Equiv.Perm X) (q : Option ℕ) (i j : Config X) :
    boundary r q (twins.symm (i,j)) =
      if i ∘ r = j then sectorWeight q i else 0 := by
  rw [boundary,bend,asWave,mask_diag,diagonal_mul]
  simp [transfer]

theorem pair_coeff (r : Equiv.Perm X) (σ : Row X) (i : Config X) :
    (mixers X)ᴴ (bits X σ) (twins.symm (i,i ∘ r)) =
      jointCoeff r σ i * mixerScalar X := by
  rw [← (bits X).apply_symm_apply (twins.symm (i,i ∘ r)),mix_entry]
  rfl

theorem flat_boundary (r : Equiv.Perm X) (q : Option ℕ) (σ : Row X) :
    flatten (boundary r q) (bits X σ) = ∑ i, jointCoeff r σ i * sectorWeight q i := by
  rw [flatten,Pi.smul_apply,smul_eq_mul,intoRows,Matrix.mulVec,dotProduct,
    ← twins.symm.sum_comp,Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [boundary_apply,mul_ite,mul_zero,Finset.sum_ite_eq,mem_univ,ite_true,pair_coeff]
  rw [← mul_assoc,← mul_assoc,mul_comm (conj _),mul_assoc _ (conj _),mixer_phase,mul_one]

theorem boundary_nonneg (r : Equiv.Perm X) (hr : Function.Involutive r)
    (q : Option ℕ) (j : Config (X × Bool)) : 0 ≤ flatten (boundary r q) j := by
  obtain ⟨σ,rfl⟩ := (bits X).surjective j
  rw [flat_boundary]
  by_cases hs : ∀ x, σ (r x) = σ x
  · exact sum_nonneg fun i _ => mul_nonneg (joint_good r hr σ hs i) (mask_pos X q i i)
  obtain ⟨x,hx⟩ := not_forall.mp hs
  have he := Equiv.sum_comp (actConfig (Equiv.swap x (r x)))
    (fun i => jointCoeff r σ i * sectorWeight q i)
  change (∑ i : Config X, jointCoeff r σ (i ∘ Equiv.swap x (r x)) *
    sectorWeight q (i ∘ Equiv.swap x (r x))) = _ at he
  simp only [joint_bad r hr σ x hx,sectorWeight_perm,neg_mul,sum_neg_distrib] at he
  apply le_of_eq
  linear_combination he / 2

end CubicXY.Heat
