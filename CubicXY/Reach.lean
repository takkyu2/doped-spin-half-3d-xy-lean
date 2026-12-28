module

public import CubicXY.Majorant

/-! The support of a positive-time kernel is the reachability relation. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {X : Type} [Fintype X] {A B C : Op X} {a b c : ℝ} {n : ℕ}

open scoped ComplexOrder

variable {i j k : Config X}

def Reach (A : Op X) (i j : Config X) := ∃ n : ℕ, (A^n) i j ≠ 0

theorem Reach.refl (A : Op X) (i) : Reach A i i := ⟨0,by simp⟩

theorem Reach.step (h : A i j ≠ 0) : Reach A i j := ⟨1,by rwa [pow_one]⟩

theorem product_ne (ha : EntryPos A) (hb : EntryPos B)
    (hi : A i j ≠ 0) (hj : B j k ≠ 0) : (A*B) i k ≠ 0 := by
  rw [Matrix.mul_apply]
  exact fun he => mul_ne_zero hi hj ((sum_eq_zero_iff_of_nonneg
    (fun l _ => mul_nonneg (ha i l) (hb l k))).mp he j (mem_univ _))

theorem Reach.trans (ha : EntryPos A) (hi : Reach A i j) (hj : Reach A j k) :
    Reach A i k := by
  obtain ⟨n,hn⟩ := hi
  obtain ⟨m,hm⟩ := hj
  exact ⟨n+m,by rw [pow_add]; exact product_ne (pow_pos_entries ha _) (pow_pos_entries ha _) hn hm⟩

theorem term_le (ha : EntryPos A) (ht : 0 ≤ a) (n : ℕ) (i j : Config X) :
    ((((n.factorial:ℝ)⁻¹) • (a • A)^n) : Op X) i j ≤ flow A a i j := by
  let P (u : Finset ℕ) := ∑ l ∈ u, ((l.factorial:ℝ)⁻¹) • (a • A)^l
  have h : Tendsto P atTop (𝓝 (flow A a)) := flow_series _ _
  have hc : Continuous (fun B : Op X => B i j) := by fun_prop
  refine ge_of_tendsto (hc.continuousAt.tendsto.comp h) ?_
  filter_upwards [eventually_ge_atTop ({n} : Finset ℕ)] with u hu
  change _ ≤ P u i j
  unfold P
  rw [Matrix.sum_apply]
  exact single_le_sum (f := fun l => (((l.factorial:ℝ)⁻¹) • (a • A)^l : Op X) i j)
    (fun l _ => scale_pos (by positivity : 0 ≤ (l.factorial:ℝ)⁻¹)
      (pow_pos_entries (scale_pos ht ha) l) i j) (singleton_subset_iff.mp hu)

theorem Reach.flow_ne (hi : Reach A i j) (ha : EntryPos A) (ht : 0 < a) :
    flow A a i j ≠ 0 := by
  obtain ⟨n,hn⟩ := hi
  intro hz
  have h := term_le ha ht.le n i j
  rw [hz] at h
  have he := le_antisymm h (scale_pos (by positivity)
    (pow_pos_entries (scale_pos ht.le ha) n) i j)
  rw [smul_pow,Matrix.smul_apply,Matrix.smul_apply] at he
  exact smul_ne_zero (by positivity) (smul_ne_zero (by positivity) hn) he

theorem held_zero (R : Config X → Prop)
    (ha : ∀ k, ¬ R k → A i k = 0)
    (hb : ∀ j k, R j → B j k ≠ 0 → R k)
    (hk : ¬ R k) (a : ℝ) : (A * flow B a) i k = 0 := by
  have hpow (n : ℕ) (y : Config X) (hy : ¬ R y) : (A * B^n) i y = 0 := by
    induction n generalizing y with
    | zero => rw [pow_zero,Matrix.mul_one]; exact ha _ hy
    | succ n ih =>
      rw [pow_succ,← Matrix.mul_assoc,Matrix.mul_apply]
      refine sum_eq_zero fun j _ => ?_
      by_cases h : R j
      · rw [show B j y = 0 from by_contra fun he => hy (hb _ _ h he),mul_zero]
      · rw [ih j h,zero_mul]
  have hc : Continuous (fun C : Op X => (A*C) i k) := by fun_prop
  refine tendsto_nhds_unique (hc.continuousAt.tendsto.comp (flow_series B a)) ?_
  refine tendsto_const_nhds.congr' (.of_forall fun u => ?_)
  simp only [Function.comp_apply,Finset.mul_sum,Matrix.sum_apply,Matrix.mul_smul,
    smul_pow,Matrix.smul_apply,hpow _ k hk,smul_zero,sum_const_zero]

theorem flow_reach (ha : EntryPos A) (h : flow A a i j ≠ 0) : Reach A i j := by
  by_contra hh
  have he := held_zero (i := i) (A := 1) (B := A) (Reach A i)
    (fun k hk => by
      rw [Matrix.one_apply,ite_eq_right_iff]
      rintro rfl
      exact (hk (.refl _ _)).elim)
    (fun _ _ hv hw => Reach.trans ha hv (.step hw)) hh a
  exact h (by simpa using he)

end CubicXY.Heat
