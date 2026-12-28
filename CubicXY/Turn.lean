module

public import CubicXY.PulseSlope

/-! Two-entry Hermitian pulses and their absolute majorants. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {X : Type} [Fintype X] {A B C : Op X} {a b c : ℝ} {n : ℕ}

open scoped ComplexOrder

variable {i j : Config X} {z : ℂ}

def turn (i j : Config X) (z : ℂ) : Op X :=
  Matrix.single i j z + Matrix.single j i (conj z)

def switch (i j : Config X) : Op X :=
  Matrix.of fun x y => if y = Equiv.swap i j x then 1 else 0

theorem switch_pos (i j : Config X) : EntryPos (switch i j) := by
  intro x y
  simp only [switch,of_apply]
  split <;> simp

theorem switch_unit (i j : Config X) : switch i j * (switch i j)ᴴ = 1 := by
  ext x y
  simp [switch,Matrix.mul_apply,Matrix.one_apply]
  by_cases h : x=y <;> simp [h,eq_comm]

theorem turn_herm (i j : Config X) (z : ℂ) : (turn i j z).IsHermitian := by
  rw [IsHermitian,turn,conjTranspose_add,conjTranspose_single,conjTranspose_single,
    Complex.star_def,starRingEnd_self_apply,add_comm]

theorem turn_nonpos (hz : z.re ≤ 0) (i j x y : Config X) : (turn i j z x y).re ≤ 0 := by
  simp only [turn,Matrix.add_apply,single_apply,Complex.add_re]
  split_ifs <;> simp only [Complex.zero_re,Complex.conj_re] <;> linarith

theorem turn_step (x y : Config X) (he : turn i j z x y ≠ 0) :
    (x=i ∧ y=j) ∨ (x=j ∧ y=i) := by
  by_contra! h
  simp [turn,show ¬(i=x ∧ j=y) from fun he => h.1 he.1.symm he.2.symm,
    show ¬(j=x ∧ i=y) from fun he => h.2 he.1.symm he.2.symm] at he

theorem turn_le (h : i ≠ j) (hz : ‖z‖ ≤ 1) (x y : Config X) : ‖turn i j z x y‖ ≤ 1 := by
  by_cases he : turn i j z x y = 0
  · simp [he]
  rcases turn_step x y he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simpa [turn,single_apply,h,Ne.symm h] using hz

theorem turn_swap {x y : Config X} (he : turn i j z x y ≠ 0) :
    y = Equiv.swap i j x := by
  rcases turn_step x y he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem turn_held (x y : Config X) (h : y ≠ x) (h' : y ≠ Equiv.swap i j x) (v : ℝ) :
    flow (turn i j z) v x y = 0 := by
  have he := held_zero (A := 1) (B := turn i j z) (i := x) (k := y)
    (fun k => k=x ∨ k=Equiv.swap i j x) (by
      intro k hk
      rw [Matrix.one_apply,ite_eq_right_iff]
      rintro rfl
      exact (hk (.inl rfl)).elim) (by
      intro l k hl hk
      rw [turn_swap hk]
      rcases hl with rfl|rfl
      · exact .inr rfl
      · simp) (not_or.mpr ⟨h,h'⟩) v
  simpa using he

theorem crude (h : i ≠ j) (hz : z.re ≤ 0) (hn : ‖z‖ ≤ 1) (hc : 0 < c) :
    ∀ᶠ v in 𝓝[>] (0:ℝ),
      Under (flow (turn i j z) v) (Real.exp (v*c) • (1 + (2*v) • switch i j)) := by
  let B := turn i j z
  have hh (x y : Config X) : ∀ᶠ v in 𝓝[>] (0:ℝ), ‖flow B v x y‖ ≤
      (Real.exp (v*c) • ((1:Op X) x y + (2*v) • switch i j x y)).re := by
    have hd : HasDerivAt (fun v => flow B v x y) (B x y) 0 := by
      simpa using entry_diff 1 B x y
    by_cases hx : y = x
    · subst y
      have hu := small_norm hd (by simp [flow_zero]) (by simp [flow_zero])
        (turn_nonpos hz i j x x) hc
      filter_upwards [hu,self_mem_nhdsWithin] with v hv hv'
      refine hv.trans ?_
      simp only [Complex.smul_re,smul_eq_mul,Complex.add_re,flow_zero]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg (by norm_num) (le_of_lt hv')) (Complex.nonneg_iff.mp (switch_pos i j _ _)).1))
        (Real.exp_pos _).le
    have hu := start_zero hd (by simp [flow_zero,Ne.symm hx]) (turn_le h hn x y)
    filter_upwards [hu,self_mem_nhdsWithin] with v hv hv'
    change 0 < v at hv'
    by_cases hy : y = Equiv.swap i j x
    · simp only [Matrix.one_apply,Ne.symm hx,ite_false,switch,of_apply,ite_eq_left hy,
        zero_add,Complex.smul_re,Complex.one_re,smul_eq_mul,mul_one]
      exact hv.trans (le_mul_of_one_le_left (by positivity)
        (Real.one_le_exp (show 0 ≤ v*c by positivity)))
    · simp [B,turn_held _ _ hx hy,switch,hy,Ne.symm hx]
  filter_upwards [eventually_all.mpr fun x => eventually_all.mpr (hh x),self_mem_nhdsWithin]
    with v hv hv'
  change 0 < v at hv'
  exact ⟨scale_pos (Real.exp_pos _).le ((one_pos X).add
    (scale_pos (by positivity) (switch_pos i j))),hv⟩

structure Pulse (A B C : Op X) : Prop where
  self : B.IsHermitian
  pos : EntryPos A
  clean : EntryPos C
  unit : C*Cᴴ = 1
  compare : ∀ a : ℝ, 0 < a → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ v in 𝓝[>] (0:ℝ),
      Under (flow A a * flow B v) (Real.exp (v*δ) • flow A a) ∧
      Under (flow B v) (Real.exp (v*δ) • (1 + (2*v) • C))

theorem pulse_turn (ha : EntryPos A) (hi : i ≠ j) (hf : Reach A i j)
    (hg : Reach A j i) (hz : z.re ≤ 0) (hn : ‖z‖ ≤ 1) :
    Pulse A (turn i j z) (switch i j) := by
  refine ⟨turn_herm _ _ _,ha,switch_pos _ _,switch_unit _ _,fun _ ht _ hc =>
    (free_pulse ha ht hc (turn_nonpos hz i j) ?_).and (crude hi hz hn hc)⟩
  intro x y h
  rcases turn_step _ _ h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hf
  · exact hg

end CubicXY.Heat
