module

public import CubicXY.MinBranches

/-! First and second derivatives on an analytic eigenvalue branch. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

variable {X : Type} [Fintype X] {t μ : ℝ} {L n : ℕ}
  {ψ : Wave (Site L)} {k : Axis} {u : ℝ → Wave (Site L)} {e : ℝ → ℝ}

theorem mulVec_deriv {v : ℝ → Wave X} {w : Wave X} {x : ℝ}
    (A : Op X) (h : HasDerivAt v w x) : HasDerivAt (fun a => A *ᵥ v a) (A *ᵥ w) x := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [Matrix.mulVec,dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.mp h j).const_mul _

theorem br_deriv {v : ℝ → Wave X} {w : Wave X} {x : ℝ}
    (φ : Wave X) (h : HasDerivAt v w x) : HasDerivAt (fun a => br φ (v a)) (br φ w) x := by
  unfold br
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.mp h j).const_mul _

def matrixPart (ψ : Wave X) (B : Op X) (u : ℝ → Wave X) (s : ℝ) :=
  (br ψ (B *ᵥ u s)).re

theorem part_deriv {v : ℝ → Wave X} {w : Wave X} {x : ℝ}
    (φ : Wave X) (B : Op X) (h : HasDerivAt v w x) :
    HasDerivAt (matrixPart φ B v) (br φ (B *ᵥ w)).re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (br_deriv φ (mulVec_deriv B h))

theorem part_smooth {v : ℝ → Wave X} (φ : Wave X) (B : Op X) (h : ContDiffAt ℝ ⊤ v 0) :
    ContDiffAt ℝ ⊤ (matrixPart φ B v) 0 := by
  have he : ContDiff ℝ ⊤ (fun w => br φ (B *ᵥ w)) := by
    simp only [br,Matrix.mulVec,dotProduct]
    fun_prop
  exact Complex.reCLM.contDiff.contDiffAt.comp 0 (he.contDiffAt.comp 0 h)

theorem second_trig {F f g : ℝ → ℝ} {c : ℝ} (hf : ContDiffAt ℝ ⊤ f 0)
    (hg : ContDiffAt ℝ ⊤ g 0)
    (he : F =ᶠ[𝓝 0] fun s => c + ((1 - Real.cos s)*f s - Real.sin s*g s)) :
    HasDerivAt (deriv F) (f 0 - 2 * deriv g 0) 0 := by
  have hd : deriv F =ᶠ[𝓝 0] fun s => Real.sin s*f s + (1 - Real.cos s)*deriv f s -
      (Real.cos s*g s + Real.sin s*deriv g s) := by
    filter_upwards [he.eventuallyEq_nhds,hf.eventually (by simp),hg.eventually (by simp)]
      with s hs h₁ h₂
    have ha := (((((Real.hasDerivAt_cos s).const_sub 1).mul
      (h₁.differentiableAt (by simp)).hasDerivAt).sub ((Real.hasDerivAt_sin s).mul
      (h₂.differentiableAt (by simp)).hasDerivAt)).const_add c).congr_of_eventuallyEq hs
    simpa [mul_comm] using ha.deriv
  have h1 := (hf.differentiableAt (by simp)).hasDerivAt
  have h2 := (hg.differentiableAt (by simp)).hasDerivAt
  have h3 := hf.analyticAt.deriv.differentiableAt.hasDerivAt
  have h4 := hg.analyticAt.deriv.differentiableAt.hasDerivAt
  have h5 := (((Real.hasDerivAt_sin 0).mul h1).add
    (((Real.hasDerivAt_cos 0).const_sub 1).mul h3)).sub
    (((Real.hasDerivAt_cos 0).mul h2).add ((Real.hasDerivAt_sin 0).mul h4))
  simpa [two_mul] using h5.congr_of_eventuallyEq hd

namespace FollowsBranch

theorem deriv_zero (h : FollowsBranch t μ L n ψ k u e) (hp : Fixed n ψ) (hu : mass ψ = 1) :
    HasDerivAt e 0 0 := by
  have ha := h.value hp hu μ
  have hf := ((h.analytic.differentiableAt (by simp)).hasDerivAt.const_add
    (energy t μ L ψ)).congr_of_eventuallyEq ha
  have hz := even_deriv (even_free _ _ _ _ _) hf.differentiableAt
  have he := hf.unique hz
  simpa only [he] using (h.analytic.differentiableAt (by simp)).hasDerivAt

theorem orthogonal (h : FollowsBranch t μ L n ψ k u e) : br (deriv u 0) ψ = 0 := by
  have hd := br_deriv ψ (h.smooth.differentiableAt (by simp)).hasDerivAt
  have hf : HasDerivAt (fun s => br ψ (u s)) 0 0 :=
    (hasDerivAt_const (0:ℝ) (1:ℂ)).congr_of_eventuallyEq (h.equation.mono fun _ hh => hh.1)
  rw [br_flip,hd.unique hf,map_zero]

theorem count (h : FollowsBranch t μ L n ψ k u e) : HasCount n (deriv u 0) := by
  intro σ hσ
  by_contra hn
  have hz : HasDerivAt (fun s => u s σ) 0 0 := by
    apply (hasDerivAt_const (0:ℝ) (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [h.equation] with s hs
    by_contra hh
    exact hn (hs.2.1 σ hh)
  exact hσ ((hasDerivAt_pi.mp (h.smooth.differentiableAt (by simp)).hasDerivAt σ).unique hz)

theorem vector_gap (h : FollowsBranch t μ L n ψ k u e) (hp : Fixed n ψ) (hu : mass ψ = 1) :
    shifted t μ (energy t μ L ψ) L *ᵥ deriv u 0 = current t L k *ᵥ ψ := by
  let A := shifted t μ (energy t μ L ψ) L
  have he : (fun s => A *ᵥ u s + ((1 - Real.cos s:ℝ):ℂ) • (stress t L k *ᵥ u s) -
      (Real.sin s:ℂ) • (current t L k *ᵥ u s)) =ᶠ[𝓝 0] fun s => (e s:ℂ) • u s := by
    filter_upwards [h.equation] with s hs
    rw [← hs.2.2]
    simp only [A,phaseGap,phaseH,shifted,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec]
    abel
  have hd := (h.smooth.differentiableAt (by simp)).hasDerivAt
  have h1 := (mulVec_deriv A hd).add (((Real.hasDerivAt_cos 0).const_sub 1).ofReal_comp.smul
    (mulVec_deriv (stress t L k) hd))
  have h2 := h1.sub ((Real.hasDerivAt_sin 0).ofReal_comp.smul (mulVec_deriv (current t L k) hd))
  have h3 := (h.deriv_zero hp hu).ofReal_comp.smul hd
  have hh := h2.unique (h3.congr_of_eventuallyEq he)
  simpa [A,h.vector,h.level,sub_eq_zero] using hh

theorem formula (h : FollowsBranch t μ L n ψ k u e) (hp : Fixed n ψ)
    (hg : Ground t μ L ψ) (η : ℝ) :
    HasDerivAt (deriv (groundFree t η L (some n) k))
      ((ev ψ (stress t L k)).re - 2 * (br (deriv u 0) (current t L k *ᵥ ψ)).re) 0 := by
  let A := shifted t μ (energy t μ L ψ) L
  have hz : A *ᵥ ψ = 0 := by
    unfold A
    rw [← gap_zero_field]
    exact hg.toField.zero
  have hh : A.IsHermitian := shifted_hermitian _ _ _ _
  have hw (s) : br ψ (A *ᵥ u s) = 0 := by rw [← hh.eq,← br_adj,hz,zero_br]
  have he : groundFree t η L (some n) k =ᶠ[𝓝 0] fun s => energy t η L ψ +
      ((1 - Real.cos s)*matrixPart ψ (stress t L k) u s -
        Real.sin s*matrixPart ψ (current t L k) u s) := by
    filter_upwards [h.value hp hg.1 η,h.equation] with s hs hv
    rw [hs]
    apply congrArg (_ + ·)
    have hl := congrArg (br ψ) hv.2.2
    have ha : phaseGap t μ (energy t μ L ψ) L k s =
        A + ((1 - Real.cos s:ℝ):ℂ) • stress t L k - (Real.sin s:ℂ) • current t L k := by
      unfold A phaseGap phaseH shifted
      abel
    rw [ha,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
      br_sub,br_add,hw,br_smul,br_smul,br_smul,hv.1,mul_one,zero_add] at hl
    simpa only [matrixPart,Complex.sub_re,real_mul_re,Complex.ofReal_re] using
      congrArg Complex.re hl.symm
  have hd := second_trig (part_smooth _ _ h.smooth) (part_smooth _ _ h.smooth) he
  have hc := (part_deriv ψ (current t L k) (h.smooth.differentiableAt (by simp)).hasDerivAt).deriv
  rw [hc,br_symm (current_hermitian _ _ _) ψ,show matrixPart ψ (stress t L k) u 0 =
    (ev ψ (stress t L k)).re by rw [matrixPart,h.vector,br_ev]] at hd
  exact hd

end FollowsBranch

end CubicXY
