module

public import CubicXY.HotEven

/-! Squaring an odd matrix unit by clustering of its translates. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset
open scoped ComplexOrder

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X ↪ Cell} {t T μ : ℝ}
  {ω η : State} {r : Table Layers} {a b : Row X}

theorem patch_twice {j k : X ↪ Y} {σ τ υ : Row Y}
    (h : σ ∘ j = a) (ht : τ = patch j σ b)
    (g : τ ∘ k = a) (hu : υ = patch k τ b) :
    parity σ = parity υ := by
  have h₁ : parity τ * parity σ = parity b * parity a := by
    rw [ht,parity_patch,h]
  have h₂ : parity υ * parity τ = parity b * parity a := by
    rw [hu,parity_patch,g]
  exact mul_left_cancel₀ (parity_nonzero τ) ((h₁.trans h₂.symm).trans (mul_comm _ _))

def EvenPositive (r : Table Layers) : Prop :=
  ∀ {X : Type} [Fintype X] (f : X ↪ Cell) (a b : Row X),
    totalN a = totalN b → parity a = parity b → 0 ≤ localAmp r f a b

theorem EvenPositive.duplicate (hr : EvenPositive r) (f : Y ↪ Cell) (j k : X ↪ Y) (hn : totalN a = totalN b) :
    0 ≤ moment (face r f) (embeddedUnit j a b * embeddedUnit k a b) := by
  rw [moment_panel]
  refine sum_nonneg fun σ _ => sum_nonneg fun υ _ => ?_
  rw [Matrix.mul_apply,← (bits Y).sum_comp,Finset.sum_mul]
  refine sum_nonneg fun τ _ => ?_
  simp only [embedded_entry]
  split
  · rename_i h
    split
    · rename_i g
      rw [one_mul,one_mul]
      have h₁ : totalN τ = totalN σ := h.2.symm ▸ patch_count h.1 hn
      have h₂ : totalN υ = totalN τ := g.2.symm ▸ patch_count g.1 hn
      exact hr f σ υ (h₂.trans h₁).symm
        (patch_twice h.1 h.2 g.1 g.2)
    · simp
  · simp

theorem EvenPositive.duplicate_point (hr : EvenPositive r) (hv : Valid r) (f : X ↪ Cell) (hn : totalN a = totalN b) (z : Cell) :
    0 ≤ twoPoint r (both f) (unfoldOp (rowUnit a b)) (both f) (unfoldOp (rowUnit a b)) z := by
  obtain ⟨F,j,k,hj,hk⟩ := pick_union f (moveFrame f z)
  have he : ⇑(both (inPatch F)) ∘ both k = layers.τ z ∘ both f := by
    rw [← Function.Embedding.coe_trans,both_trans,hk]
    rfl
  conv_rhs => arg 2; rw [← hj,← both_trans]
  rw [twoPoint_eval hv _ _ _ _ _ he]
  have h := hr.duplicate (inPatch F) j k hn
  have hm : ∀ A B : Op (F × Bool), unfoldOp (A*B) = unfoldOp A * unfoldOp B :=
    (mixers_unit F).adj.act_mul
  rwa [face,folded_moment,hm,embeddedUnit,embeddedUnit,unfold_extend,unfold_extend] at h

theorem sample_positive {f : Cell → ℂ} {z : ℂ}
    (h : Tendsto (fun L => sample L f) atTop (𝓝 z)) (hf : ∀ x, 0 ≤ f x) : 0 ≤ z := by
  refine ge_of_tendsto h (.of_forall fun L =>
    sum_nonneg fun x _ => smul_nonneg (inv_nonneg.mpr (volume_pos L).le)
      (sum_nonneg fun y _ => smul_nonneg (inv_nonneg.mpr (volume_pos L).le) (hf _)))

theorem square_real {z : ℂ} (h : 0 ≤ z * z) : conj z = z := by
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp h
  rw [Complex.mul_re] at hr
  rw [Complex.mul_im] at hi
  have hz : z.re * z.im = 0 := by linarith
  have him : z.im = 0 := by
    rcases mul_eq_zero.mp hz with ha|ha
    · rw [ha] at hr
      nlinarith
    exact ha
  exact Complex.ext rfl (by simp [him])

theorem EvenPositive.real (hr : EvenPositive r)
    (her : ErgodicTable layers r) (f : X ↪ Cell) (hn : totalN a = totalN b) :
    conj (localAmp r f a b) = localAmp r f a b := by
  apply square_real
  rw [localAmp,panel_moment (ensemble_family (face_ensemble her.1.1 _)),face,folded_moment]
  exact sample_positive (twoPoint_limit her _ _ _ _) (hr.duplicate_point her.1.1 f hn)

theorem Paired.even_positive (hr : Paired t T μ r) (hT : 0 < T) (ht : T ≤ t)
    (her : ErgodicTable layers r) : EvenPositive r :=
  fun f a b => hr.even hT ht her f a b

theorem Paired.duplicate (hr : Paired t T μ r) (hT : 0 < T) (ht : T ≤ t)
    (her : ErgodicTable layers r) (f : Y ↪ Cell) (j k : X ↪ Y) (hn : totalN a = totalN b) :
    0 ≤ moment (face r f) (embeddedUnit j a b * embeddedUnit k a b) :=
  EvenPositive.duplicate (hr.even_positive hT ht her) f j k hn

theorem Paired.real (hr : Paired t T μ r) (hT : 0 < T) (ht : T ≤ t)
    (her : ErgodicTable layers r) (f : X ↪ Cell) (hn : totalN a = totalN b) :
    conj (localAmp r f a b) = localAmp r f a b :=
  EvenPositive.real (hr.even_positive hT ht her) her f hn

end CubicXY.Heat
