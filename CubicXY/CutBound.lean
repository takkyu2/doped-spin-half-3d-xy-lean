module

public import CubicXY.Cuts

/-! The local comparison, by induction over nonadjacent blocks. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {X : Type} [Fintype X] {A B C : Op X} {a b c : ℝ} {n : ℕ}

open scoped ComplexOrder

variable {K : Op X} {D : Inc X} {L : List (Cut X)} {i : Cut X}
  {u v : ℝ} {m : ℕ}

def Distinct (i j : Cut X) := Separate i j ∧ Commute i.turn j.turn

theorem turns_commute (h : ∀ j ∈ L, Distinct i j) :
    Commute i.turn (pulses L) := by
  induction L with
  | nil => exact Commute.one_right _
  | cons j L ih =>
    exact (h j List.mem_cons_self).2.mul_right (ih fun _ hg => h _ (List.mem_cons_of_mem _ hg))

theorem cut_sum (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hl : ∀ j ∈ L, Good a u v j) (hi : Good a u v i)
    (hd : Positive D) (hk : EntryPos K) (hm : 0 < m) :
    EntryPos (plan a u v m D (i::L) (K+i.rim) -
      (u • plan a u v m D L K + plan a u v m (i.rim::D) L K * u • (1 + v • i.swap))) := by
  have hb := scale_pos hu (scale_pos hv
    ((plan_boost ha hu hv hl hd hk hi.edge hm).mul hi.perm))
  simp only [plan,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,smul_add,
    Matrix.sub_mul,Matrix.smul_mul,smul_sub,mul_smul] at hb ⊢
  rw [plan_cons] at hb ⊢
  simp only [smul_sub,Matrix.sub_mul] at hb ⊢
  convert hb using 1
  abel

theorem cut_bound (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : 0 < m)
    (hl : ∀ i ∈ L, Good a u v i) (hx : L.Pairwise Distinct)
    (hk : EntryPos K) (hd : Positive D)
    (hc : ∀ i ∈ L, Idle i K) (ht : ∀ i ∈ L, ∀ B ∈ D, Idle i B) :
    Under (marked a D (deck L K) * pulses L) (plan a u v m D L (deck L K)) := by
  induction L generalizing K D with
  | nil =>
    change Under (_ * 1) _
    rw [Matrix.mul_one]
    exact under_self (marked_pos ha hd (deck_pos hk hl))
  | cons i L ih =>
    obtain ⟨hi,hx⟩ := List.pairwise_cons.mp hx
    have hp := hl i List.mem_cons_self
    have hg (j) (h : j ∈ L) := hl j (List.mem_cons_of_mem _ h)
    have hq (j) (h : j ∈ L) := hc j (List.mem_cons_of_mem _ h)
    have hr (j) (h : j ∈ L) := ht j (List.mem_cons_of_mem _ h)
    have ho := (hc i List.mem_cons_self).deck (fun j hj => (hi j hj).1)
    have hf := ht i List.mem_cons_self
    have h₁ : Under (marked a D (deck L K + i.core) * i.turn * pulses L)
        (u • plan a u v m D L (deck L K + i.core)) := by
      rw [marked_factor ho.1 (fun B hB => (hf B hB).1),
        plan_factor ho.1 (fun B hB => (hf B hB).1) (fun j hj => (hi j hj).1.2.1.1),
        Matrix.mul_assoc _ (marked _ _ _),
        ← (marked_free ho.2 (fun B hB => (hf B hB).2) a).eq,← Matrix.mul_assoc,
        Matrix.mul_assoc,← Matrix.smul_mul]
      exact hp.stable.mul (ih hg hx hk hd hq hr)
    have h₂ := ih hg hx (hk.add hp.inner) (hd.cons hp.edge)
      (fun j hj => (hq _ hj).add (hi _ hj).1.2.2.1) (by
        intro j hj B hB
        rcases List.mem_cons.mp hB with rfl|hB
        · exact (hi _ hj).1.2.2.2
        · exact hr j hj B hB)
    rw [deck_add] at h₂
    have hf' := (h₁.add (h₂.mul hp.crude)).inc
      (cut_sum ha hu hv hg hp hd ((deck_pos hk hg).add hp.inner) hm)
    rw [deck_cons]
    change Under (marked _ _ _ * (i.turn * pulses L)) _
    rw [marked_cons,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc,
      Matrix.mul_assoc,Matrix.mul_assoc,← (turns_commute hi).eq] at hf'
    convert hf' using 1
    abel

end CubicXY.Heat
