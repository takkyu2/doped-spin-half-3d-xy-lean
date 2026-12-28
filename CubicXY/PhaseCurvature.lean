module

public import CubicXY.PhaseCone

/-! Converting characteristic function inequalities to finite-volume curvature bounds. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

def Second (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ x, HasDerivAt f (g x) x) ∧ HasDerivAt g c 0

namespace Second

variable {f g : ℝ → ℝ}

theorem add (h : Second f a) (k : Second g b) : Second (fun x => f x + g x) (a+b) := by
  obtain ⟨_,h₁,h₂⟩ := h
  obtain ⟨_,k₁,k₂⟩ := k
  exact ⟨_,fun x => (h₁ x).add (k₁ x),h₂.add k₂⟩

theorem sub (h : Second f a) (k : Second g b) : Second (fun x => f x - g x) (a-b) := by
  obtain ⟨_,h₁,h₂⟩ := h
  obtain ⟨_,k₁,k₂⟩ := k
  exact ⟨_,fun x => (h₁ x).sub (k₁ x),h₂.sub k₂⟩

theorem scale (h : Second f a) (c : ℝ) : Second (fun x => c * f x) (c*a) := by
  obtain ⟨_,h₁,h₂⟩ := h
  exact ⟨_,fun x => (h₁ x).const_mul c,h₂.const_mul c⟩

theorem reverse (h : Second f a) : Second (fun x => f (-x)) a := by
  obtain ⟨g,h₁,h₂⟩ := h
  refine ⟨fun x => -g (-x),fun x => ?_,?_⟩
  · simpa using! (h₁ (-x)).comp x (hasDerivAt_id' x).neg
  simpa using! ((show HasDerivAt g a (-(0:ℝ)) by simpa using! h₂).comp 0
    (hasDerivAt_id' (0:ℝ)).neg).neg

theorem linear (h : Second f a) (hd : HasDerivAt f c 0) :
    Second (fun x => x * f x) (2*c) := by
  obtain ⟨g,h₁,h₂⟩ := h
  have he := (h₁ _).unique hd
  refine ⟨fun x => f x + x * g x,fun x => by simpa using! (hasDerivAt_id' x).mul (h₁ x),?_⟩
  simpa only [one_mul,zero_mul,add_zero,he,two_mul] using! hd.add ((hasDerivAt_id' (0:ℝ)).mul h₂)

theorem square : Second (fun x : ℝ => x^2) 2 := by
  refine ⟨fun x => 2*x,fun x => by simpa using! (hasDerivAt_id' x).pow 2,?_⟩
  simpa using! (hasDerivAt_id' (0:ℝ)).const_mul 2

theorem maximum (h : Second f a) (hm : ∀ x, f x ≤ f 0) : a ≤ 0 := by
  obtain ⟨_,h₁,h₂⟩ := h
  exact (second_at_max h₁ hm h₂).2

theorem dyadic_loss (h : Second f c) (hm : ∀ x, f x ≤ f 0)
    (hd : ∀ x, f 0 - f (2*x) ≤ 4 * (f 0 - f x)) {x : ℝ} (hx : 0 < x) :
    2*(f 0 - f x) ≤ -c*x^2 := by
  obtain ⟨g,h₁,h₂⟩ := h
  have hz := (second_at_max h₁ hm h₂).1
  let C := (f 0 - f x)/x^2
  have he : C*x^2 = f 0 - f x := div_mul_cancel₀ _ (by positivity)
  by_contra! hh
  have hp : 0 < c+2*C := by
    apply pos_of_mul_pos_left _ (sq_nonneg x)
    linarith
  let F y := f y + C*y^2
  let G y := g y + (2*C)*y
  have hF (y) : HasDerivAt F (G y) y := by
    simpa [F,G,mul_left_comm,mul_comm,mul_assoc] using!
      (h₁ y).add (((hasDerivAt_id' y).pow 2).const_mul C)
  have hG : HasDerivAt G (c+2*C) 0 := by
    simpa [G] using! h₂.add ((hasDerivAt_id' (0:ℝ)).const_mul (2*C))
  obtain ⟨ε,hε,hg⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (slope_right hG (by simp [G,hz]) hp)
  have hb (n : ℕ) : F (x*(1/2:ℝ)^n) ≤ F 0 := by
    induction n with
    | zero => simp only [F,pow_zero,mul_one,he]; linarith
    | succ n ih =>
      let y := x*(1/2:ℝ)^(n+1)
      have eq : x*(1/2:ℝ)^n = 2*y := by unfold y; rw [pow_succ]; ring
      rw [eq] at ih
      change F y ≤ _
      unfold F at ih ⊢
      linarith [hd y]
  have ht : Tendsto (fun n : ℕ => x*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using! (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul x
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  have hn' : x*(1/2:ℝ)^n < ε := hn
  have hn₀ : 0 < x*(1/2:ℝ)^n := by positivity
  obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope F G hn₀
    (fun z _ => (hF z).continuousAt.continuousWithinAt) (fun z _ => hF z)
  have hy₀ : 0 < G y := hg ⟨hy.1,(hy.2.trans hn').le⟩
  rw [hy',sub_zero] at hy₀
  exact hy₀.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hb n)) hn₀.le)

end Second

namespace PhasePos

variable {f g : Phases}

theorem curvature (hf : PhasePos f) {x : ℝ}
    (h₀ : Second (fun d => (f 0 d).re) b) (h : Second (fun d => (f x d).re) c) : c ≤ -b := by
  have hc := ((h.add h.reverse).add (h₀.scale 2)).maximum fun y => by
    simp only [neg_zero]
    linarith [hf.aux_diff x y]
  linarith

theorem cross (hp : PhasePos (fun x y => f x y + g x y))
    (hm : PhasePos (fun x y => f x y - g x y)) {x : ℝ}
    (h₀ : Second (fun d => (f 0 d).re) b) (h : Second (fun d => (g x d).re) c)
    (hd : HasDerivAt (fun d => (g x d).re) a 0) (s : ℝ) :
    2*s*a ≤ 2*s^2*((f 0 0).re - (f x 0).re) - b := by
  have hn : HasDerivAt (fun d => (g x (-d)).re) (-a) 0 := by
    simpa using! (show HasDerivAt (fun d => (g x d).re) a (-0) by simpa using! hd).comp 0
      (hasDerivAt_id' (0:ℝ)).neg
  let δ := (f 0 0).re - (f x 0).re
  have hs := ((((h.sub h.reverse).linear (hd.sub hn)).scale s).sub
    (Second.square.scale (2*s^2*δ))).add (h₀.scale 2)
  have hu := hs.maximum fun y => by
    have h₁ := hp.coupled x y (s*y)
    have h₂ := hm.coupled x y (-(s*y))
    simp only [Complex.add_re,Complex.sub_re] at h₁ h₂
    dsimp only [δ]
    linarith only [h₁,h₂]
  unfold δ at hu
  linarith

end PhasePos

end CubicXY.Heat
