module

public import CubicXY.PhaseCone

/-! The Fourier sign of matrix products and shifted heat kernels. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

abbrev PhaseOp (X : Type) := ℝ → ℝ → Op X

def SpectralSign (f : PhaseOp X) := ∀ i j, PhasePos (fun x y => f x y i j)

namespace SpectralSign

variable {f g : PhaseOp X}

omit [Fintype X] in
theorem const (h : EntryPos A) : SpectralSign (fun _ _ => A) :=
  fun i j => PhasePos.const (h i j)

omit [Fintype X] in
theorem add (h : SpectralSign f) (k : SpectralSign g) :
    SpectralSign (fun x y => f x y + g x y) :=
  fun i j => (h i j).add (k i j)

omit [Fintype X] in
theorem scale (h : SpectralSign f) (ha : 0 ≤ a) :
    SpectralSign (fun x y => a • f x y) := by
  intro i j
  simp only [Matrix.smul_apply,Complex.real_smul]
  exact PhasePos.scale a ha (h i j)

theorem mul (h : SpectralSign f) (k : SpectralSign g) :
    SpectralSign (fun x y => f x y * g x y) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact PhasePos.sum univ (fun l x y => f x y i l * g x y l j) fun l _ =>
    (h i l).mul (k l j)

theorem pow (h : SpectralSign f) (n : ℕ) : SpectralSign (fun x y => (f x y)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const (one_pos X)
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem flow_of (h : SpectralSign f) (ha : 0 ≤ a) :
    SpectralSign (fun x y => flow (f x y) a) := by
  intro i j
  let term := fun (n : ℕ) (x y : ℝ) => (n.factorial:ℝ)⁻¹ • ((a • f x y)^n)
  refine PhasePos.limit (l := atTop)
    (f:=fun (s : Finset ℕ) x y => ∑ n ∈ s, term n x y i j) ?_ ?_
  · intro s
    refine PhasePos.sum s (fun n x y => term n x y i j) fun n _ => ?_
    exact (((h.scale ha).pow n).scale (by positivity : 0 ≤ (n.factorial:ℝ)⁻¹)) i j
  intro x y
  have hc : Continuous (fun B : Op X => B i j) := by fun_prop
  simpa only [Function.comp_def,Matrix.sum_apply,term] using!
    hc.continuousAt.tendsto.comp (flow_series (f x y) a)

theorem shifted (h : SpectralSign (fun x y => f x y + (c:ℂ) • (1:Op X))) (ha : 0 ≤ a) :
    SpectralSign (fun x y => flow (f x y) a) := by
  have he (A : Op X) :
      flow (A+(c:ℂ) • (1:Op X)) a = exp (a*c) • flow A a := by
    have hh : NormedSpace.exp (((a*c:ℝ):ℂ) • (1:Op X)) = (exp (a*c):ℂ) • (1:Op X) := by
      rw [← diagonal_one,← diagonal_smul,← diagonal_smul,exp_diagonal]
      congr 1
      funext i
      rw [Pi.coe_exp,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
        mul_one,mul_one,Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]
    rw [flow,smul_add,Complex.coe_smul,smul_smul,← Complex.coe_smul (a*c),
      Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
      hh,Matrix.mul_smul,mul_one,Complex.coe_smul]
    rfl
  have hk := (h.flow_of ha).scale (inv_nonneg.mpr (exp_pos (a*c)).le)
  simp only [he,inv_smul_smul₀ (exp_pos (a*c)).ne'] at hk
  exact hk

omit [Fintype X] in
theorem wave (h : EntryPos A) (s t : ℝ) :
    SpectralSign (fun x y => waveBond A (s*x+t*y)) := by
  have he (x y : ℝ) :
      waveBond A (s*x+t*y) = oscillation s t x y • A + oscillation (-s) (-t) x y • Aᴴ := by
    let w := s*x+t*y
    have hz : oscillation s t x y = (cos w:ℂ) + (sin w:ℂ)*Complex.I := by
      rw [oscillation,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
    have hz' : oscillation (-s) (-t) x y = (cos w:ℂ) - (sin w:ℂ)*Complex.I := by
      rw [oscillation,neg_mul,neg_mul,← neg_add,Complex.exp_mul_I,Complex.ofReal_neg,
        Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_cos,← Complex.ofReal_sin,
        neg_mul,← sub_eq_add_neg]
    rw [hz,hz',waveBond,evenPart,oddPart,smul_add,smul_smul,smul_sub,add_smul,
      sub_smul]
    unfold w
    abel
  simp only [he]
  exact add (fun i j => (PhasePos.basis s t).mul (PhasePos.const (h i j)))
    (fun i j => (PhasePos.basis (-s) (-t)).mul (PhasePos.const (h.adj i j)))

theorem ev (hf : SpectralSign f) (hv : ∀ i, 0 ≤ v i) :
    PhasePos (fun x y => CubicXY.ev v (f x y)) := by
  simp only [CubicXY.ev,Matrix.mulVec,dotProduct,Finset.mul_sum]
  refine PhasePos.sum univ _ fun i _ => PhasePos.sum univ _ fun j _ => ?_
  have hi : 0 ≤ conj (v i) := by
    rw [Complex.eq_coe_norm_of_nonneg (hv i),Complex.conj_ofReal]; positivity
  exact (PhasePos.const hi).mul ((hf i j).mul (PhasePos.const (hv j)))

end SpectralSign

end CubicXY.Heat
