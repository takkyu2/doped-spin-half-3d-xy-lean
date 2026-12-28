module

public import CubicXY.CutBound
public import CubicXY.HeatLaw

/-! Bounding the full partition function after all local perturbations. -/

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

theorem ball_scale {d : ℝ} (hb : 0 < b) (h : gauge n A ≤ b ^ periods n * d) :
    Ball n d b A := by
  refine ⟨hb.le,((b⁻¹ : ℝ):ℂ) • A,?_,?_⟩
  · rw [gauge_scale,inv_pow,inv_mul_le_iff₀ (by positivity)]
    exact h
  · rw [smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hb.ne',Complex.ofReal_one,one_smul]

theorem Ball.rebase {d e : ℝ} (hr : Ball n d a A) (hb : 0 < b) (h : d ≤ b ^ periods n * e) :
    Ball n e (a*b) A := by
  obtain ⟨ha,V,hv,rfl⟩ := hr
  exact (ball_scale hb (hv.trans h)).scaled ha

theorem Ball.unit {d : ℝ} (hr : Ball n d a A) (hb : B*Bᴴ = 1) :
    Ball n d a (A*B) := by
  obtain ⟨ha,V,hv,rfl⟩ := hr
  refine ⟨ha,V*B,?_,Matrix.smul_mul _ _ _⟩
  unfold gauge
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc V B,hb,Matrix.mul_one]
  exact hv

theorem Ball.weight {d : ℝ} (hr : Ball n d a A) (hb : 0 ≤ b) :
    Ball n d (b*a) (b • A) := by
  have he : b • A = (b:ℂ) • A := by ext; simp [Complex.real_smul]
  rw [he]
  exact hr.scaled hb

structure Cheap (c : ℝ) (i : Cut X) : Prop where
  herm : i.rim.IsHermitian
  bound : ∀ ψ, mass ψ = 1 → (ev ψ i.rim).re ≤ c
  unit : i.swap * i.swapᴴ = 1

theorem Cheap.cost (hi : Cheap c i) (hk : K.IsHermitian) (m : ℕ) :
    part (K + m • i.rim) ≤ Real.exp c ^ m * part K := by
  have he : m • i.rim = (m:ℂ) • i.rim := (Nat.cast_smul_eq_nsmul ℂ _ _).symm
  have hh : (K + m • i.rim).IsHermitian :=
    hk.add (by rw [he,IsHermitian,conjTranspose_smul,hi.herm.eq,star_natCast])
  have h := part_le hh hk (c := m*c) fun ψ hψ => by
    rw [ev_add,he,ev_smul,Complex.add_re]
    simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hi.bound _ hψ) (by positivity))
  have hv := Real.exp_le_exp.mpr h
  rw [Real.exp_log (part_pos hh),Real.exp_add,Real.exp_log (part_pos hk),
    Real.exp_nat_mul,mul_comm] at hv
  exact hv

def bill (u v c : ℝ) (m : ℕ) := u * (1 + v * (m:ℝ)⁻¹ * Real.exp c)

theorem plan_ball (hk : K.IsHermitian) (hu : 0 ≤ u) (hv : 0 ≤ v) (n : ℕ)
    (hl : ∀ i ∈ L, Cheap c i) :
    Ball n (part K) (bill u v c (periods n) ^ L.length)
      (plan (periods n : ℝ)⁻¹ u v (periods n) [] L K) := by
  induction L generalizing K with
  | nil =>
    simp only [List.length_nil,pow_zero]
    refine ball_scale (by norm_num : (0:ℝ)<1) ?_
    change gauge n (flow K (periods n:ℝ)⁻¹) ≤ _
    rw [gauge_herm _ (flow_herm hk _),flow_pow _ _ (periods_pos _),one_pow,one_mul]
    exact le_rfl
  | cons i L ih =>
    have hi := hl i List.mem_cons_self
    have ht (j) (hj : j ∈ L) := hl j (List.mem_cons_of_mem _ hj)
    have he : ((periods n) • i.rim).IsHermitian := by
      rw [IsHermitian,conjTranspose_nsmul,hi.herm.eq]
    have h₀ := ih hk ht
    have h₁ := ((ih (hk.add he) ht).rebase (Real.exp_pos c) (hi.cost hk _)).unit hi.unit
    have hs := (h₀.add (h₁.weight
      (by positivity : 0 ≤ v * (periods n:ℝ)⁻¹))).weight hu
    rw [plan,List.length_cons,pow_succ]
    convert hs using 1
    unfold bill
    ring

theorem total_bill (hk : (deck L K).IsHermitian) (hp : EntryPos K)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (n : ℕ)
    (hl : ∀ i ∈ L, Good (periods n:ℝ)⁻¹ u v i)
    (hc : ∀ i ∈ L, Cheap c i) (hx : L.Pairwise Distinct) (hi : ∀ i ∈ L, Idle i K) :
    ((flow (deck L K) (periods n:ℝ)⁻¹ * pulses L) ^ periods n).trace.re ≤
      (bill u v c (periods n) ^ L.length) ^ periods n * part (deck L K) := by
  have hh := cut_bound (by positivity) hu hv (periods_pos n) hl hx hp
    (D := []) (by simp [Positive]) hi (by simp)
  exact (hh.pow _).trace.trans (plan_ball hk hu hv n hc).power

end CubicXY.Heat
