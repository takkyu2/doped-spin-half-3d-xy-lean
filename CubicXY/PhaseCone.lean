module

public import CubicXY.SpinPackets

/-! Pointwise limits of positive Fourier sums in two phase variables. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

abbrev Phases := ℝ → ℝ → ℂ

def oscillation (s t : ℝ) : Phases :=
  fun x y => Complex.exp (((s*x + t*y:ℝ):ℂ)*Complex.I)

inductive PhasePos : Phases → Prop
  | basis (s t : ℝ) : PhasePos (oscillation s t)
  | add {f g : Phases} (hf : PhasePos f) (hg : PhasePos g) :
      PhasePos (fun x y => f x y + g x y)
  | scale (c : ℝ) (hc : 0 ≤ c) {f : Phases} (hf : PhasePos f) :
      PhasePos (fun x y => (c:ℂ) * f x y)
  | limit {ι : Type} {l : Filter ι} [hl : NeBot l] {f : ι → Phases} {g : Phases}
      (hf : ∀ i, PhasePos (f i)) (hg : ∀ x y, Tendsto (fun i => f i x y) l (𝓝 (g x y))) :
      PhasePos g

namespace PhasePos

variable {f g : Phases}

theorem const {z : ℂ} (hz : 0 ≤ z) : PhasePos (fun _ _ => z) := by
  rw [Complex.eq_coe_norm_of_nonneg hz]
  simpa [oscillation] using scale ‖z‖ (norm_nonneg _) (basis 0 0)

theorem zero : PhasePos (fun _ _ => 0) := const le_rfl

theorem sum {ι : Type} (s : Finset ι) (g : ι → Phases) (h : ∀ i ∈ s, PhasePos (g i)) :
    PhasePos (fun x y => ∑ i ∈ s, g i x y) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem oscillate (s t : ℝ) (hf : PhasePos f) :
    PhasePos (fun x y => oscillation s t x y * f x y) := by
  induction hf with
  | basis u v =>
    have he : (fun x y => oscillation s t x y * oscillation u v x y) =
        oscillation (s+u) (t+v) := by
      funext x y
      rw [oscillation,oscillation,oscillation,← Complex.exp_add,← add_mul,← Complex.ofReal_add]
      congr 3
      ring
    rw [he]
    exact basis _ _
  | add _ _ ih jh => simp only [mul_add]; exact ih.add jh
  | scale c hc _ ih => simp only [mul_left_comm _ (c:ℂ)]; exact scale c hc ih
  | @limit ι l _ g h _ hg ih =>
    exact limit (f:=fun i x y => oscillation s t x y * g i x y) ih
      (fun x y => (hg x y).const_mul _)

theorem mul (hf : PhasePos f) (hg : PhasePos g) :
    PhasePos (fun x y => f x y * g x y) := by
  induction hf with
  | basis s t => exact oscillate s t hg
  | add _ _ ih jh => simp only [add_mul]; exact ih.add jh
  | scale c hc _ ih => simp only [mul_assoc]; exact scale c hc ih
  | @limit ι l _ f h _ hh ih =>
    exact limit (f:=fun i x y => f i x y * g x y) ih (fun x y => (hh x y).mul_const _)

theorem positive (hf : PhasePos f) : 0 ≤ f 0 0 := by
  induction hf with
  | basis s t => simp [oscillation]
  | add _ _ ih jh => exact add_nonneg ih jh
  | scale c hc _ ih => exact mul_nonneg (by exact_mod_cast hc) ih
  | limit _ hg ih => exact ge_of_tendsto' (hg 0 0) ih

theorem phase_re {ι : Type} {l : Filter ι} {f : ι → ℂ} {z : ℂ}
    (h : Tendsto f l (𝓝 z)) : Tendsto (fun i => (f i).re) l (𝓝 z.re) :=
  Complex.continuous_re.continuousAt.tendsto.comp h

theorem bound (hf : PhasePos f) (x y : ℝ) : (f x y).re ≤ (f 0 0).re := by
  induction hf with
  | basis s t => simpa only [oscillation,Complex.exp_ofReal_mul_I_re,mul_zero,add_zero,cos_zero]
      using cos_le_one (s*x+t*y)
  | add _ _ ih jh => simp only [Complex.add_re]; exact add_le_add ih jh
  | scale c hc _ ih => simp only [real_mul_re]; exact mul_le_mul_of_nonneg_left ih hc
  | limit _ hg ih => exact le_of_tendsto_of_tendsto' (phase_re (hg x y)) (phase_re (hg 0 0)) ih

theorem even (hf : PhasePos f) (x y : ℝ) : (f (-x) (-y)).re = (f x y).re := by
  induction hf with
  | basis s t => simp only [oscillation,Complex.exp_ofReal_mul_I_re,mul_neg,← neg_add,cos_neg]
  | add _ _ ih jh => simp only [Complex.add_re,ih,jh]
  | scale c hc _ ih => simp only [real_mul_re,ih]
  | limit _ hg ih =>
    exact tendsto_nhds_unique_of_eventuallyEq (phase_re (hg (-x) (-y)))
      (phase_re (hg x y)) (.of_forall ih)

theorem dyadic (hf : PhasePos f) (x : ℝ) :
    (f 0 0).re - (f (2*x) 0).re ≤ 4*((f 0 0).re - (f x 0).re) := by
  induction hf with
  | basis s t =>
    simp only [oscillation,mul_zero,add_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
      Complex.one_re,Complex.exp_ofReal_mul_I_re]
    rw [← mul_assoc,mul_comm s, mul_assoc,Real.cos_two_mul]
    nlinarith [sq_nonneg (cos (s*x) - 1)]
  | add _ _ ih jh => simp only [Complex.add_re]; linarith
  | scale c hc _ ih => simp only [real_mul_re]; linarith [mul_le_mul_of_nonneg_left ih hc]
  | limit _ hg ih =>
    exact le_of_tendsto_of_tendsto' ((phase_re (hg 0 0)).sub (phase_re (hg (2*x) 0)))
      (((phase_re (hg 0 0)).sub (phase_re (hg x 0))).const_mul 4) ih

theorem aux_diff (hf : PhasePos f) (x y : ℝ) :
    (f x y).re + (f x (-y)).re - 2*(f x 0).re ≤ 2*((f 0 0).re - (f 0 y).re) := by
  induction hf with
  | basis s t =>
    simp only [oscillation,mul_zero,add_zero,zero_add,Complex.exp_ofReal_mul_I_re,
      mul_neg,← sub_eq_add_neg,cos_add,cos_sub,cos_zero]
    nlinarith [mul_nonneg (sub_nonneg.mpr (cos_le_one (t*y)))
      (show 0 ≤ 1 + cos (s*x) by linarith [neg_one_le_cos (s*x)])]
  | add _ _ ih jh => simp only [Complex.add_re]; linarith
  | scale c hc _ ih => simp only [real_mul_re]; linarith [mul_le_mul_of_nonneg_left ih hc]
  | limit _ hg ih =>
    have hh x y := phase_re (hg x y)
    exact le_of_tendsto_of_tendsto' (((hh x y).add (hh x (-y))).sub ((hh x 0).const_mul 2))
      (((hh 0 0).sub (hh 0 y)).const_mul 2) ih

theorem coupled (hf : PhasePos f) (x y c : ℝ) :
    c*((f x y).re - (f x (-y)).re) ≤
      2*c^2*((f 0 0).re - (f x 0).re) + 2*((f 0 0).re - (f 0 y).re) := by
  induction hf with
  | basis s t =>
    simp only [oscillation,mul_zero,add_zero,zero_add,Complex.exp_ofReal_mul_I_re,
      mul_neg,← sub_eq_add_neg,cos_add,cos_sub,cos_zero]
    have h (a : ℝ) : sin a ^ 2 ≤ 2 * (1-cos a) := by
      nlinarith [sin_sq_add_cos_sq a,sq_nonneg (1-cos a)]
    linarith [mul_le_mul_of_nonneg_left (h (s*x)) (sq_nonneg c),h (t*y),
      sq_nonneg (c*sin (s*x)+sin (t*y))]
  | add _ _ ih jh => simp only [Complex.add_re]; linarith
  | scale k hk _ ih => simp only [real_mul_re]; linarith [mul_le_mul_of_nonneg_left ih hk]
  | limit _ hg ih =>
    have hh x y := phase_re (hg x y)
    exact le_of_tendsto_of_tendsto' (((hh x y).sub (hh x (-y))).const_mul c)
      ((((hh 0 0).sub (hh x 0)).const_mul (2*c^2)).add
      (((hh 0 0).sub (hh 0 y)).const_mul 2)) ih

end PhasePos

end CubicXY.Heat
