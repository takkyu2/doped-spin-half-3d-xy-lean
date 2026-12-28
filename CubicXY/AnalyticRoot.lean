module

public import Mathlib

/-! A finite-dimensional analytic form of the implicit-function step. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem regular_fiber {f : ℝ × E → E} {x : E} (hf : ContDiffAt ℝ ⊤ f (0,x))
    (h0 : f (0,x) = 0)
    (h : ∀ v, HasDerivAt (fun s : ℝ => f (0,x + s • v)) (f (0,x + v)) 0)
    (hi : ∀ v, f (0,x + v) = 0 → v = 0) :
    ∃ u : ℝ → E, u 0 = x ∧ ContDiffAt ℝ ⊤ u 0 ∧ ∀ᶠ s in 𝓝 0, f (s,u s) = 0 := by
  let T := (fderiv ℝ f (0,x)).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have ht (v) : T v = f (0,x + v) := by
    have hl : HasDerivAt (fun s : ℝ => ((0:ℝ),x + s • v)) ((0:ℝ),v) 0 := by
      simpa using (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk
        (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
    exact ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
      (by simp)).unique (h v)
  have hinj : Function.Injective T := by
    intro a b he
    apply sub_eq_zero.mp
    exact hi _ (by rw [← ht,map_sub,he,sub_self])
  have he : T.IsInvertible := by
    have hk : T.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have hr : T.toLinearMap.range = ⊤ :=
      LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj)
    exact ⟨ContinuousLinearEquiv.ofBijective T hk hr,rfl⟩
  have pn : (⊤ : ℕ∞ω) ≠ 0 := by simp
  exact ⟨hf.implicitFunction pn he,hf.implicitFunction_apply_self pn he,
    hf.contDiffAt_implicitFunction pn he,(hf.eventually_apply_implicitFunction pn he).mono
      fun _ h => h.trans h0⟩

end CubicXY
