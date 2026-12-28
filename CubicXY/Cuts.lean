module

public import CubicXY.Marked

/-! Separating blocks and propagating boundary costs. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {X : Type} [Fintype X] {A B C : Op X} {a b c : ℝ} {n : ℕ}

open scoped ComplexOrder

structure Cut (X : Type) where
  core : Op X
  rim : Op X
  turn : Op X
  swap : Op X

def Idle (i : Cut X) (A : Op X) : Prop := Commute i.core A ∧ Commute i.turn A

def Separate (i j : Cut X) : Prop :=
  Idle i j.core ∧ Idle i j.rim ∧ Idle j i.core ∧ Idle j i.rim

structure Good (a u v : ℝ) (i : Cut X) : Prop where
  inner : EntryPos i.core
  edge : EntryPos i.rim
  stable : Under (flow i.core a * i.turn) (u • flow i.core a)
  crude : Under i.turn (u • (1 + v • i.swap))
  perm : EntryPos i.swap

def deck (L : List (Cut X)) (K : Op X) :=
  K + (L.map fun i => i.core + i.rim).sum

def pulses (L : List (Cut X)) : Op X := (L.map Cut.turn).prod

def plan (a u v : ℝ) (m : ℕ) (D : Inc X) : List (Cut X) → Kernel X
  | [] => marked a D
  | i::L => fun K =>
    u • (plan a u v m D L K +
      (v * (m:ℝ)⁻¹) • (plan a u v m D L (K + m • i.rim) * i.swap))

variable {K : Op X} {D : Inc X} {L : List (Cut X)} {i : Cut X}
  {u v : ℝ} {m : ℕ}

omit [Fintype X] in
theorem deck_cons (i : Cut X) (L : List (Cut X)) (K : Op X) :
    deck (i::L) K = deck L K + i.core + i.rim := by
  simp only [deck,List.map_cons,List.sum_cons]
  abel

omit [Fintype X] in
theorem deck_add (L : List (Cut X)) (K A : Op X) : deck L (K+A) = deck L K + A := by
  unfold deck
  abel

theorem Idle.add (h : Idle i A) (k : Idle i B) : Idle i (A+B) :=
  ⟨h.1.add_right k.1,h.2.add_right k.2⟩

theorem Idle.deck (h : Idle i A) (hp : ∀ j ∈ L, Separate i j) :
    Idle i (Heat.deck L A) := by
  induction L with
  | nil => simpa [Heat.deck] using h
  | cons j L ih =>
    rw [deck_cons]
    have ht := hp j List.mem_cons_self
    exact ((ih fun _ hg => hp _ (List.mem_cons_of_mem _ hg)).add ht.1).add ht.2.1

theorem deck_pos (hk : EntryPos K) (hp : ∀ j ∈ L, Good a u v j) :
    EntryPos (deck L K) := by
  induction L with
  | nil => simpa [deck] using hk
  | cons j L ih =>
    rw [deck_cons]
    have ht := hp j List.mem_cons_self
    exact ((ih fun _ hg => hp _ (List.mem_cons_of_mem _ hg)).add ht.inner).add ht.edge

theorem marked_free (hc : Commute C K) (hd : ∀ B ∈ D, Commute C B) (a : ℝ) :
    Commute C (marked a D K) := by
  induction D generalizing K with
  | nil => exact (hc.smul_right _).exp_right
  | cons B D ih =>
    rw [marked_cons]
    have ht (Y) (hy : Y ∈ D) := hd Y (List.mem_cons_of_mem _ hy)
    exact (ih (hc.add_right (hd B List.mem_cons_self)) ht).sub_right (ih hc ht)

theorem marked_factor (hc : Commute C K) (hd : ∀ B ∈ D, Commute C B) (a : ℝ) :
    marked a D (K+C) = flow C a * marked a D K := by
  induction D generalizing K with
  | nil =>
    change flow (K+C) a = flow C a * flow K a
    rw [add_comm,flow,smul_add,Matrix.exp_add_of_commute _ _
      ((hc.smul_left _).smul_right _)]
    rfl
  | cons B D ih =>
    have ht (Y) (hy : Y ∈ D) := hd Y (List.mem_cons_of_mem _ hy)
    rw [marked_cons,marked_cons,add_right_comm K C B,ih (hc.add_right (hd B List.mem_cons_self)) ht,
      ih hc ht,Matrix.mul_sub]

theorem plan_factor (hc : Commute C K) (hd : ∀ B ∈ D, Commute C B)
    (hl : ∀ i ∈ L, Commute C i.rim) (a u v : ℝ) (m : ℕ) :
    plan a u v m D L (K+C) = flow C a * plan a u v m D L K := by
  induction L generalizing K with
  | nil => exact marked_factor hc hd a
  | cons i L ih =>
    have ht (j) (hj : j ∈ L) := hl j (List.mem_cons_of_mem _ hj)
    simp only [plan]
    rw [add_right_comm K C,ih hc ht,
      ih (hc.add_right ((hl i List.mem_cons_self).smul_right m)) ht,
      Matrix.mul_smul,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_assoc]

theorem plan_cons (D : Inc X) (B K : Op X) (L : List (Cut X)) :
    plan a u v m (B::D) L K = plan a u v m D L (K+B) - plan a u v m D L K := by
  induction L generalizing K with
  | nil => rfl
  | cons i L ih =>
    simp only [plan]
    rw [ih,ih,add_right_comm K B,Matrix.sub_mul]
    simp only [smul_sub,smul_add]
    abel

theorem plan_pos (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hl : ∀ i ∈ L, Good a u v i) (hd : Positive D) (hk : EntryPos K) (m : ℕ) :
    EntryPos (plan a u v m D L K) := by
  induction L generalizing K with
  | nil => exact marked_pos ha hd hk
  | cons i L ih =>
    have hi := hl i List.mem_cons_self
    have ht (j) (hj : j ∈ L) := hl j (List.mem_cons_of_mem _ hj)
    rw [plan]
    exact scale_pos hu ((ih ht hk).add (scale_pos (by positivity)
      ((ih ht (hk.add (nsmul_pos_entries hi.edge m))).mul hi.perm)))

theorem plan_boost (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hl : ∀ i ∈ L, Good a u v i) (hd : Positive D) (hk : EntryPos K)
    (hb : EntryPos B) (hm : 0 < m) :
    EntryPos ((m:ℝ)⁻¹ • plan a u v m D L (K+B+m • B) -
      plan a u v m (B::D) L K) := by
  induction L generalizing K with
  | nil =>
    have hx := boost_bound ha hd hk hb hm
    have hy := scale_pos (inv_pos.mpr (Nat.cast_pos.mpr hm : (0:ℝ) < m)).le
      (marked_pos ha (hd.cons hb) (hk.add (nsmul_pos_entries hb m)))
    rw [marked_cons B D,smul_sub,add_right_comm K (m • B)] at hy
    rw [plan,plan]
    simpa only [sub_add_sub_cancel] using hy.add hx
  | cons i L ih =>
    have hi := hl i List.mem_cons_self
    have ht (j) (hj : j ∈ L) := hl j (List.mem_cons_of_mem _ hj)
    have hg := (ih ht (hk.add (nsmul_pos_entries hi.edge m))).mul hi.perm
    have hj := scale_pos hu ((ih ht hk).add (scale_pos
      (by positivity : 0 ≤ v * (m:ℝ)⁻¹) hg))
    simp only [plan]
    rw [show K+B+m • B+m • i.rim = K+m • i.rim+B+m • B by abel,
      smul_comm,smul_add,smul_comm ((m:ℝ)⁻¹),← Matrix.smul_mul,← smul_sub,
      add_sub_add_comm,← smul_sub,← Matrix.sub_mul]
    exact hj

end CubicXY.Heat
