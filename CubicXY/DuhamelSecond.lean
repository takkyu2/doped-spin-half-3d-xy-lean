module

public import CubicXY.DuhamelPath

/-! Differentiation of the logarithmic derivative, including its commutator term. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

theorem path_back {f : ℝ → Op X} (hf : HasDerivAt f A a) (s : ℝ) :
    HasDerivAt (fun x => flow (f x) (-s)) (-(flow (f a) (-s) * pushOp (f a) A s)) a := by
  have he := push_join (f a) A (-s) s
  rw [neg_add_cancel,push_zero,evolve,neg_neg] at he
  have h := path_deriv hf (-s)
  rw [eq_neg_of_add_eq_zero_left he.symm,neg_mul,mul_assoc,flow_cancel',mul_one] at h
  exact h

theorem evolve_deriv {f g : ℝ → Op X} (hf : HasDerivAt f A a) (hg : HasDerivAt g B a)
    (s : ℝ) : HasDerivAt (fun x => evolve (f x) s (g x))
      (evolve (f a) s B + adOp (pushOp (f a) A s) (evolve (f a) s (g a))) a := by
  have h := ((path_deriv hf s).mul hg).mul (path_back hf s)
  simp only [evolve,adOp,Pi.mul_def,add_mul,mul_neg,mul_assoc] at h ⊢
  convert h using 1
  abel

theorem integral_deriv {f g : ℝ → ℝ → Op X}
    (hf : ∀ x, Continuous (f x)) (hg : Continuous (fun z : ℝ × ℝ => g z.1 z.2))
    (hd : ∀ x s, HasDerivAt (fun y => f y s) (g x s) x) (a b d : ℝ) :
    HasDerivAt (fun x => ∫ s in a..b, f x s) (∫ s in a..b, g d s) d := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=d-1) (b:=d+1)).prod
    (isCompact_uIcc (a:=a) (b:=b))).exists_bound_of_continuousOn hg.continuousOn
  have hg' : Continuous (g d) := hg.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=f) (F':=g) (bound:=fun _ => C)
    (Icc_mem_nhds (by linarith : d-1 < d) (by linarith : d < d+1))
    (.of_forall fun x => (hf x).aestronglyMeasurable) ((hf d).intervalIntegrable _ _)
    hg'.aestronglyMeasurable
    (.of_forall fun s hs x hx => hC (x,s) ⟨hx,Set.uIoc_subset_uIcc hs⟩)
    intervalIntegrable_const (.of_forall fun s _ x _ => hd x s)).2

@[fun_prop] theorem cont_push {Y : Type} [TopologicalSpace Y] {f h : Y → Op X}
    {g : Y → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => pushOp (f x) (h x) (g x)) := by
  have he : Continuous (fderiv ℝ (NormedSpace.exp : Op X → Op X)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (NormedSpace.exp_analytic (𝕂:=ℝ) x).fderiv.continuousAt
  exact ((he.comp (hg.smul hf)).clm_apply (hg.smul hh)).mul (cont_flow hf hg.neg)

def forceOp (H A B : Op X) (s : ℝ) :=
  evolve H s B + adOp (pushOp H A s) (evolve H s A)

@[fun_prop] theorem cont_force {Y : Type} [TopologicalSpace Y] {f h i : Y → Op X}
    {g : Y → ℝ} (hf : Continuous f) (hh : Continuous h) (hi : Continuous i) (hg : Continuous g) :
    Continuous (fun x => forceOp (f x) (h x) (i x) (g x)) := by
  unfold forceOp adOp
  fun_prop

theorem push_path {f g h : ℝ → Op X} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (h x) x) (hh : Continuous h) (s d : ℝ) :
    HasDerivAt (fun x => pushOp (f x) (g x) s) (∫ r in (0:ℝ)..s, forceOp (f d) (g d) (h d) r) d := by
  have cf := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have cg := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  simp_rw [← push_integral]
  apply integral_deriv (g:=fun x r => forceOp (f x) (g x) (h x) r)
  · intro x; fun_prop
  · fun_prop
  exact fun x r => evolve_deriv (hf x) (hg x) r

theorem force_arc (H A B : Op X) (s : ℝ) :
    HasDerivAt (fun x => pushOp (arc H A B x) (speed A B x) s)
      (∫ r in (0:ℝ)..s, forceOp H A (-B) r) 0 := by
  let h x := (-sin x) • A - cos x • B
  have hd (x : ℝ) : HasDerivAt (speed A B) (h x) x :=
    ((hasDerivAt_cos x).smul_const A).sub ((hasDerivAt_sin x).smul_const B)
  have hv := push_path (arc_deriv H A B) hd (by unfold h; fun_prop) s 0
  simpa [h,speed,arc] using! hv

end CubicXY.Heat
