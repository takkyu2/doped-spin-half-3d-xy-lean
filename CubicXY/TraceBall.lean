module

public import CubicXY.DyadicTrace

/-! Radii of dyadic trace balls add. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {X : Type} [Fintype X] {A B C : Op X} {a b c : ℝ} {n : ℕ}

def Ball (n : ℕ) (d r : ℝ) (A : Op X) :=
  0 ≤ r ∧ ∃ B : Op X, gauge n B ≤ d ∧ A = (r:ℂ) • B

variable {d r s : ℝ}

theorem ball_zero (hd : 0 ≤ d) (n : ℕ) (hr : 0 ≤ r) : Ball n d r (0 : Op X) := by
  refine ⟨hr,0,?_,by simp⟩
  simpa [gauge,zero_pow] using hd

theorem Ball.add (hx : Ball n d r A) (hy : Ball n d s B) : Ball n d (r+s) (A+B) := by
  obtain ⟨hr,U,hu,rfl⟩ := hx
  obtain ⟨hs,V,hv,rfl⟩ := hy
  rcases (add_nonneg hr hs).eq_or_lt with he|he
  · have ha : r = 0 := by linarith
    have hb : s = 0 := by linarith
    simp only [ha,hb,Complex.ofReal_zero,zero_smul,add_zero]
    exact ball_zero ((gauge_nonneg _ _).trans hu) _ (r := 0) le_rfl
  refine ⟨he.le,_,gauge_mix n (div_nonneg hr he.le) (div_nonneg hs he.le)
    (by rw [← add_div,div_self he.ne']) hu hv,?_⟩
  rw [smul_add,smul_smul,smul_smul,← Complex.ofReal_mul,← Complex.ofReal_mul,
    mul_div_cancel₀ _ he.ne',mul_div_cancel₀ _ he.ne']

theorem Ball.scaled (hx : Ball n d r A) (hc : 0 ≤ c) : Ball n d (c*r) ((c:ℂ) • A) := by
  obtain ⟨hr,U,hu,rfl⟩ := hx
  exact ⟨mul_nonneg hc hr,U,hu,by rw [smul_smul,Complex.ofReal_mul]⟩

theorem Ball.power (hx : Ball n d r A) :
    (A^periods n).trace.re ≤ r^periods n * d := by
  obtain ⟨hr,U,hu,rfl⟩ := hx
  refine ((dyadic n).1 _).trans ?_
  rw [gauge_scale]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem Ball.sum {ι : Type} (F : Finset ι) {X' : ι → Op X} {f : ι → ℝ}
    (hd : 0 ≤ d) (h : ∀ i ∈ F, Ball n d (f i) (X' i)) :
    Ball n d (∑ i ∈ F, f i) (∑ i ∈ F, X' i) := by
  induction F using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact ball_zero hd _ le_rfl
  | @insert i F hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end CubicXY.Heat
