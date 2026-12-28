module

public import CubicXY.PackingBound
public import CubicXY.Variation

/-! Product states attain the entropy bound for two disjoint copies. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Real Finset
open scoped ComplexOrder

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {m n : Table X} {H A B : Op X}

theorem Complete.entries {ψ : ι → Wave X} (h : Complete ψ) (a b : Config X) :
    (∑ i, conj (ψ i a) * ψ i b) = if a = b then 1 else 0 := by
  have ht := h.2 (wordOp (matrixWord a b))
  simpa [ev,unit_action,Matrix.trace,unit_entry,ite_and] using ht

theorem Complete.tensor {κ : Type} [Fintype κ] {ψ : ι → Wave X} {φ : κ → Wave X}
    (h : Complete ψ) (k : Complete φ) :
    Complete (fun i : ι × κ => tensorWave (ψ i.1) (φ i.2)) := by
  refine ⟨fun i => by rw [mass_tensor,h.1,k.1,one_mul],fun A => ?_⟩
  let F (p : ι × κ) := tensorWave (ψ p.1) (φ p.2)
  have he (a b : Config (X × Bool)) :
      (∑ i, conj (F i a) * F i b) = if a = b then 1 else 0 := by
    have hm : a = b ↔ (twins a).1 = (twins b).1 ∧ (twins a).2 = (twins b).2 :=
      twins.injective.eq_iff.symm.trans Prod.ext_iff
    rw [Fintype.sum_prod_type]
    simp only [F,tensorWave,map_mul,hm,ite_and]
    have hd (x y : Prop) [Decidable x] [Decidable y] :
        (if x then if y then (1:ℂ) else 0 else 0) =
        (if x then 1 else 0)*(if y then 1 else 0) := by split_ifs <;> simp
    rw [hd,← h.entries,← k.entries,Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hi : data (family F) = 1 := by
    ext a b
    change family F (matrixWord b a) = _
    simp [family_apply,ev,unit_action,he,Matrix.one_apply,eq_comm]
  change ∑ i, ev (F i) A = A.trace
  rw [← moment_family,moment_eq,hi,Matrix.one_mul]

theorem product_lower (hm : m ∈ ensembles X) (hn : n ∈ ensembles X) :
    entropy m + entropy n ≤ entropy (productState m n) := by
  let k := (data_pos (ensemble_family hm)).isHermitian
  let l := (data_pos (ensemble_family hn)).isHermitian
  let p := k.eigenvalues
  let q := l.eigenvalues
  let r (i : Config X × Config X) := p i.1 * q i.2
  let F (i : Config X × Config X) := tensorWave (mode k i.1) (mode l i.2)
  have ha : Mixture m p (mode k) := own_mixture hm
  have hb : Mixture n q (mode l) := own_mixture hn
  have ht := product_ensemble hm hn
  have he : productState m n = ∑ i, r i • pureMoments (F i) := by
    funext w
    rw [productState,← (show Rep m from ensemble_family hm).word,
      ← (show Rep n from ensemble_family hn).word,ha.2.2.2,hb.2.2.2]
    simp only [Finset.sum_apply,Fintype.sum_prod_type,Pi.smul_apply,F,tensor_moments,
      productState,pureMoments,r,Complex.real_smul,Complex.ofReal_mul]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hw : Mixture (productState m n) r F := by
    refine ⟨ha.1.tensor hb.1,fun i => mul_nonneg (ha.2.1 _) (hb.2.1 _),?_,fun A => ?_⟩
    · simp [r,Fintype.sum_prod_type,← Finset.mul_sum,ha.2.2.1,hb.2.2.1]
    · rw [he]
      conv_rhs => enter [2,i,2]; rw [← moment_pure]
      simp only [moment,Finset.sum_apply,Pi.smul_apply,Complex.real_smul,Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hs : ent r = ent p + ent q := by
    simp only [ent,r,Fintype.sum_prod_type,negMulLog_mul,Finset.sum_add_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,hb.2.2.1,ha.2.2.1,one_mul]
  rw [entropy_eq hm,entropy_eq hn,← hs]
  exact hw.le ht

end CubicXY.Heat
