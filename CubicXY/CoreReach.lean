module

public import CubicXY.Events

/-! Folded connectivity by matrix elements of the internal generator. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset
open scoped ComplexOrder

variable {X Y : Type} [Fintype X] [Fintype Y] {L k : ℕ}
  {f : X ↪ Cell} {j : X ↪ Site k} {z : Cell} {t T μ : ℝ} {r : Table Layers}

variable {a : ℝ} {σ τ : Row X}

theorem pass_entry (e : Bool ↪ X) (v : Move) (σ : Row X) (h : σ ∘ e = headPair v) :
    conduct (e false) (e true) (bits X σ) (bits X (exchange e v σ)) ≠ 0 := by
  rw [conduct_moves,Matrix.sum_apply]
  let Q (w : Move) := embeddedUnit e (headPair w) (tailPair w)
      (bits X σ) (bits X (exchange e v σ))
  have hp (w) (_ : w ∈ univ) : 0 ≤ Q w := by
    simp only [Q,embedded_commutes]
    split <;> simp
  intro hz
  have he := (sum_eq_zero_iff_of_nonneg hp).mp hz v (mem_univ _)
  simp [Q,embedded_commutes,h,exchange] at he

theorem link_entry (ha : 0 < a) (e : Bool ↪ X) (v : Move) (σ : Row X)
    (h : exchange e v σ ≠ σ) :
    link a (e false) (e true) (bits X σ) (bits X (exchange e v σ)) ≠ 0 := by
  rw [link,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply]
  apply mul_ne_zero (by exact_mod_cast ha.ne')
  intro hz
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (conducts _ _ _ _)
    ((conducts _ _).adj _ _)).mp hz
  by_cases he : σ ∘ e = headPair v
  · exact pass_entry e v σ he h₁
  have ht : σ ∘ e = tailPair v := by
    by_contra hn
    exact h (interchange_fixed _ _ _ he hn)
  have hh : exchange e v σ ∘ e = headPair v := by
    rw [exchange,interchange_symm,interchange_of_eq _ _ _ ht,patch_comp]
  have hp := pass_entry e v _ hh
  rw [exchange_twice] at hp
  simp [Matrix.conjTranspose_apply,hp] at h₂

theorem core_step (ha : 0 < a) (e : Bool ↪ X) (d : Axis)
    (he : f (e true) = f (e false) + step d) (v : Move) (σ : Row X) :
    Reach (core f a) (bits X σ) (bits X (exchange e v σ)) := by
  by_cases h : exchange e v σ = σ
  · rw [h]; exact .refl _ _
  apply Reach.step
  let w : Internal f := ⟨(e false,d),e true,he⟩
  have hd : dest w = e true := f.injective (w.property.choose_spec.trans he.symm)
  rw [core,Matrix.sum_apply]
  intro hz
  have hu := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun i : Internal f => link a i.val.1 (dest i) (bits X σ) (bits X (exchange e v σ)))
    (fun _ _ => link_pos ha.le _ _ _ _)).mp hz w (mem_univ _)
  rw [hd] at hu
  exact link_entry ha e v σ h hu

theorem core_reach (ha : 0 < a) (hl : Linked f σ τ) :
    Reach (core f a) (bits X σ) (bits X τ) := by
  induction hl with
  | refl => exact .refl _ _
  | trans _ _ h k => exact Reach.trans (core_pos f ha.le) h k
  | step e d h v b => exact core_step ha e d h v b

end CubicXY.Heat
