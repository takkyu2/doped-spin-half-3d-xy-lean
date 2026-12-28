module

public import CubicXY.FoldSupport

/-! One elementary move in a folded ground eigenvector. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

open Tile
open scoped ComplexOrder

variable {X : Type} [Fintype X] {L : ℕ} {t μ E : ℝ} {ψ φ : Wave (Site L)}

theorem Ground.same (hg : Ground t μ L ψ) (hf : Ground t μ L φ) :
    energy t μ L ψ = energy t μ L φ := (hg.2 φ hf.1).antisymm (hf.2 ψ hg.1)

theorem Deforms.kernel {A B C : Op X} (h : Deforms A B C) (hA : A.IsHermitian)
    (ha : ∀ v, 0 ≤ (ev v A).re) {v : Wave X} (hv : A *ᵥ v = 0) :
    A *ᵥ modulus v = 0 := by
  have hp := ev_real_le_posSemidef hA ha
  rw [← quadratic_kernel hp] at hv ⊢
  have hs := (show ∀ᶠ s : ℝ in 𝓝 0, ∀ v, (ev (modulus v) A).re ≤
    (ev v A).re - s * (ev v B).re + bend s * (ev v C).re from h).self_of_nhds v
  exact le_antisymm (by simpa [bend,hv] using hs) (ha _)

theorem Ground.rows_kernel (hg : Ground t μ L ψ) (ht : 0 < t) (hf : Ground t μ L φ) :
    foldOp (lift2 (shifted t μ (energy t μ L ψ) L)) *ᵥ CubicXY.modulus (packRow ψ φ) = 0 := by
  rw [← gap_zero_field]
  apply (deform_gap ht.le (le_refl 0) μ _ L 0 0 0).kernel
  · rw [Matrix.IsHermitian,← fold_adj,← lift2_adj,(gap_hermitian _ _ _ _ _).eq]
  · intro v
    rw [foldOp,act,← ev_post]
    exact ev_lift2_nonneg hg.toField.lower _
  · have he := hf.toField.zero
    rw [← hg.same hf] at he
    rw [packRow,rows_action,lift2_action,hg.toField.zero,he]
    have hz : tensorWave 0 φ + tensorWave ψ 0 = 0 := by
      funext α
      simp [tensorWave]
    rw [hz,intoRows,Matrix.mulVec_zero]

theorem conducts (x y : X) : EntryPos (conduct x y) :=
  ((entry_pipe x c).adj.mul (entry_pipe y c)).add ((entry_pipe x s).adj.mul (entry_pipe y s))

theorem pass_nonneg (x y : X) (v : Wave (X × Bool)) (σ : Row X) :
    0 ≤ ((conduct x y *ᵥ modulus v) (bits X σ)).re := by
  rw [Matrix.mulVec,dotProduct,Complex.re_sum]
  refine Finset.sum_nonneg fun τ _ => ?_
  rw [Complex.eq_coe_norm_of_nonneg (conducts x y _ τ)]
  simp [modulus]
  positivity

theorem channel_zero (ht : 0 < t) {v : Wave (Site L × Bool)}
    (hv : foldOp (lift2 (shifted t μ E L)) *ᵥ modulus v = 0)
    {σ : Row (Site L)} (hz : v (bits (Site L) σ) = 0) (x : Site L) (a : Axis) :
    ((conduct x (x + project L (step a)) *ᵥ modulus v) (bits (Site L) σ)).re = 0 := by
  have hh := congrFun hv (bits (Site L) σ)
  have hw : modulus v (bits (Site L) σ) = 0 := by simp [modulus,hz]
  simp only [shifted,hamiltonian,bond,lift2_sub,lift2_smul,lift2_one,lift2_sum,lift2_add,
    lift2_adj,lift2_hop,fold_sub,fold_smul,fold_add,fold_sum,fold_adj,fold_duplex,fold_one,
    Matrix.sub_mulVec,Matrix.sum_mulVec,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,
    Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,Pi.add_apply,Pi.zero_apply,number_diagonal,
    diag_act,conduct_adj,hw,mul_zero,add_zero,sub_zero,smul_eq_mul,← Finset.mul_sum] at hh
  have hn : -(t:ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast ht.ne')
  have hs := congrArg Complex.re ((mul_eq_zero.mp hh).resolve_left hn)
  simp only [Complex.re_sum,Complex.add_re,Complex.zero_re] at hs
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Finset.sum_nonneg fun _ _ => add_nonneg (pass_nonneg _ _ v σ) (pass_nonneg _ _ v σ))).mp
    hs x (Finset.mem_univ x)
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    add_nonneg (pass_nonneg _ _ v σ) (pass_nonneg _ _ v σ))).mp he a (Finset.mem_univ a)
  exact (add_eq_zero_iff_of_nonneg (pass_nonneg _ _ v σ) (pass_nonneg _ _ v σ)).mp hk |>.1

theorem unit_zero (v : Wave (X × Bool)) (σ : Row X) (f : Bool ↪ X)
    (h : ((conduct (f false) (f true) *ᵥ modulus v) (bits X σ)).re = 0)
    (u : Move) (hu : σ ∘ f = headPair u) : v (bits X (patch f σ (tailPair u))) = 0 := by
  rw [conduct_moves,Matrix.sum_mulVec,Finset.sum_apply,Complex.re_sum] at h
  simp only [embedded_action,modulus,apply_ite Complex.re,Complex.ofReal_re,Complex.zero_re] at h
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by
    split <;> positivity)).mp h u (Finset.mem_univ _)
  simpa [hu] using he

end CubicXY
