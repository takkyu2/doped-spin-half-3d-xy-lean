module

public import CubicXY.FactorTrace
public import CubicXY.MixCost

/-! An entropy test for disjoint translated blocks. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Real Finset
open scoped ComplexOrder

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {m n : Table X} {H A B : Op X}

variable {f : ι → (X ↪ Y)} {r : Table Y}

def ApartBlocks (f : ι → (X ↪ Y)) : Prop :=
  ∀ i j, i ≠ j → ∀ a b, f i a ≠ f j b

omit [Fintype ι] in
theorem gain_many (hf : ApartBlocks f) (A : ι → Op X) (ha : ∀ i, (A i).IsHermitian)
    (s : Finset ι) :
    (∑ i ∈ s, extendOp (f i) (A i)).IsHermitian ∧
    gain (∑ i ∈ s, extendOp (f i) (A i)) = ∑ i ∈ s, gain (A i) := by
  induction s using Finset.induction_on with
  | empty => simp [gain_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    refine ⟨(extend_herm _ (ha i)).add ih.1,?_⟩
    rw [gain_split _ (ha i) ih.1,ih.2]
    intro D
    exact Commute.sum_right _ _ _ fun j hj =>
      disjoint_commute _ _ _ _ (hf i j (by rintro rfl; contradiction))

def test (A : Op X) (m : Table X) := (moment m A).re - gain A

theorem testing (hm : m ∈ ensembles X) (ha : A.IsHermitian) :
    entropy m + test A m ≤ (Fintype.card X : ℝ)*Real.log 2 := by
  unfold test gain
  linarith [upper hm ha]

theorem testing_many (hf : ApartBlocks f) (hr : r ∈ ensembles Y)
    (A : ι → Op X) (ha : ∀ i, (A i).IsHermitian) :
    entropy r + (∑ i, test (A i) (pull (f i) r)) ≤ (Fintype.card Y : ℝ)*Real.log 2 := by
  obtain ⟨hk,he⟩ := gain_many hf A ha univ
  have ht := testing hr hk
  simp only [test,moment_sum,Complex.re_sum,he,(show Rep r from ensemble_family hr).embedded,
    ← Finset.sum_sub_distrib] at ht
  exact ht

theorem pack (hf : ApartBlocks f) (hr : r ∈ ensembles Y)
    (hm : ∀ i, pull (f i) r = m) (ha : A.IsHermitian) :
    entropy r + (Fintype.card ι : ℝ) * test A m ≤ (Fintype.card Y : ℝ)*Real.log 2 := by
  have h := testing_many hf hr (fun _ => A) (fun _ => ha)
  simpa only [hm,Finset.sum_const,card_univ,nsmul_eq_mul] using h

theorem add_bound (f g : X ↪ Y) (hs : ∀ i j, f i ≠ g j) (hr : r ∈ ensembles Y)
    (he : Fintype.card Y = 2 * Fintype.card X) (hm : pull f r ∈ ensembles X)
    (hn : pull g r ∈ ensembles X) :
    entropy r ≤ entropy (pull f r) + entropy (pull g r) := by
  have hl (A B : Op X) (ha : A.IsHermitian) (hb : B.IsHermitian) :
      entropy r + (moment (pull f r) A).re + (moment (pull g r) B).re ≤
      Real.log (part A) + Real.log (part B) := by
    have hh := upper hr ((extend_herm f ha).add (extend_herm g hb))
    have hq := gain_split f ha (extend_herm g hb)
      (fun D => disjoint_commute _ _ D B hs)
    have hg := gain_split g hb (isHermitian_zero (n := Config Y) (α := ℂ))
      (fun D => Commute.zero_right _)
    rw [add_zero,gain_zero,add_zero] at hg
    rw [hg] at hq
    unfold gain at hq
    rw [he,Nat.cast_mul,Nat.cast_ofNat] at hq
    have hp : Rep r := ensemble_family hr
    rw [moment_add,hp.embedded,hp.embedded,Complex.add_re] at hh
    unfold pull
    linarith
  by_contra! h
  let ε := (entropy r - (entropy (pull f r) + entropy (pull g r))) / 3
  have he' : 0 < ε := by unfold ε; linarith
  obtain ⟨A,ha,hu⟩ := near hm he'
  obtain ⟨B,hb,hv⟩ := near hn he'
  unfold ε at hu hv
  linarith [hl A B ha hb]

end CubicXY.Heat
