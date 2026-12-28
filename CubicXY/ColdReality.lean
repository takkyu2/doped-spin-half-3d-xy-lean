module

public import CubicXY.HotNeutral

/-! Reality for the number-preserving algebra of an arbitrary joint ground state. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {r : Table Layers} {i j : Row X}

theorem cold_even (hr : Joint t μ r) (ht : 0 < t) (hμ : μ ∈ band t)
    (her : ErgodicTable layers r) : EvenPositive r := by
  intro Y _ f a b hn hp
  obtain ⟨g,u,hg⟩ := polar_exists hr.1
  have hk := (hg.dominates f a b).trans (hg.even ht hμ hr her f a b hn hp).le
  refine Complex.nonneg_iff.mpr ⟨(norm_nonneg _).trans hk,?_⟩
  have hl := pow_le_pow_left₀ (norm_nonneg _) hk 2
  rw [Complex.sq_norm,Complex.normSq_apply] at hl
  nlinarith [sq_nonneg (localAmp r f a b).im]

theorem cold_amp_peak (hr : Joint t μ r) (w : ℂ) (f : X ↪ Cell)
    (a b : Row X) :
    ∃ p, Joint t μ p ∧ ErgodicTable layers p ∧ weak r w f a b ≤ weak p w f a b := by
  let F (p : Table Layers) := weak p w f a b
  have hc : Continuous F := by
    unfold F weak localAmp panel face folded basisChange moment pull
    fun_prop
  have ha (p q u) (hm : Mid u p q) : F u = (F p + F q)/2 := by
    unfold F weak localAmp panel face folded basisChange moment pull
    unfold Mid at hm
    simp only [hm,← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib]
    simp
  obtain ⟨p,hp,he,hm⟩ := peak (compact_joint t μ) hr hc ha
  refine ⟨p,hp,⟨hp.1,?_⟩,he⟩
  intro u v hu hv hmid
  obtain ⟨hu',hv'⟩ := Joint.split hp hu hv hmid
  exact hm _ hu' _ hv' hmid

theorem cold_real_all (hr : Joint t μ r) (ht : 0 < t) (hμ : μ ∈ band t)
    (f : X ↪ Cell) (hn : totalN i = totalN j) : conj (localAmp r f i j) = localAmp r f i j := by
  have hh (w : ℂ) (hw : w.re = 0) : weak r w f i j ≤ 0 := by
    obtain ⟨p,hp,her,he⟩ := cold_amp_peak hr w f i j
    have hl := congrArg Complex.im (EvenPositive.real (cold_even hp ht hμ her) her f hn)
    rw [Complex.conj_im] at hl
    refine he.trans ?_
    simp [weak,Complex.mul_re,hw,show (localAmp p f i j).im = 0 from by linarith]
  have h₁ := hh Complex.I rfl
  have h₂ := hh (-Complex.I) (by simp)
  simp [weak,Complex.mul_re] at h₁ h₂
  exact Complex.ext rfl (by rw [Complex.conj_im]; linarith)

end CubicXY.Heat
