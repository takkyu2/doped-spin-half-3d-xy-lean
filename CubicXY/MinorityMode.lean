module

public import CubicXY.HotFourier

/-! The same finite inequalities for particles and holes. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {m : Table (Site L)} {ω : State}

theorem finite_rho (h : Homogeneous m) :
    0 ≤ rho (periodic m) ∧ rho (periodic m) ≤ 1 := by
  have he := ensemble_pair h.1 (neighbor_ne L 0 0)
  simpa [rho,pair,periodic] using And.intro he.1 he.2.1

theorem grand_rho (t T μ : ℝ) (L : ℕ) :
    0 ≤ rho (gibbs t μ T⁻¹ L) ∧ rho (gibbs t μ T⁻¹ L) ≤ 1 :=
  finite_rho (homogeneous_grand t T μ L)

theorem sum_gamma (L : ℕ) : ∑ p : Site L, gamma p = 0 := by
  have h (k : Axis) : project L (step k) ≠ 0 := by
    simpa [ne_comm] using neighbor_ne L 0 k
  simp only [gamma,← Finset.sum_div,Finset.sum_add_distrib,cosP,tone_real_sum,h,
    ite_false,zero_add,zero_div]

def chargeCost (t T μ : ℝ) (p : Site L) := weightP p * modeCost t T μ p

theorem modeCost_nn (ht : 0 < t) (hT : 0 < T) (μ : ℝ) (p : Site L) :
    0 ≤ modeCost t T μ p :=
  interCost_nn (gen_herm _ _ _ _) (gen_comm _ _ _ _) (div_pos hT ht) _

theorem chargeCost_nn (ht : 0 < t) (hT : 0 < T) (μ : ℝ) (p : Site L) :
    0 ≤ chargeCost t T μ p := mul_nonneg (weightP_nonneg _) (modeCost_nn ht hT _ _)

theorem momentum (ht : 0 < t) (hT : 0 < T) (μ : ℝ) (L : ℕ) :
    block L (smallMode t T μ) = minority (gibbs t μ T⁻¹ L) ∧
    block L (fun p => gamma p*smallMode t T μ p) = G (gibbs t μ T⁻¹ L) ∧
    block L (chargeCost t T μ) ≤ 3*G (gibbs t μ T⁻¹ L)/4 := by
  have hv := volume_pos L
  simp only [block_formula,small_shift,mul_add,Finset.sum_add_distrib,sum_occupation,sum_band,
    ← Finset.sum_mul,sum_gamma,zero_mul,add_zero,Finset.sum_const,card_univ,nsmul_eq_mul,
    show (Fintype.card (Site L):ℝ) = volume L from rfl]
  refine ⟨?_,by field_simp,?_⟩
  · rw [← mul_add,mul_div_cancel_left₀ _ hv.ne',← min_add_add_left,add_zero,minority]
    congr 1
    ring
  rw [div_le_iff₀ hv]
  exact (auxiliary_budget hT ht μ L).trans_eq (by ring)

theorem fourth_both (hh : H.IsHermitian) (hc : Commute (numOp X) H)
    {θ : ℝ} (hθ : 0 < θ) (hd : |strength H Aᴴ-strength H A| ≤ 1) :
    let a := min (strength H A) (strength H Aᴴ)
    (a^2)^2 ≤ ((first H Aᴴ+first H A)*θ + θ)*a*interCost θ H A +
      4*θ^2*interCost θ H A^2 := by
  dsimp only
  rcases le_total (strength H A) (strength H Aᴴ) with he|he
  · rw [min_eq_left he]
    exact fourth hh hc hθ he (abs_le.mp hd).2
  rw [min_eq_right he]
  have h := fourth (A:=Aᴴ) hh hc hθ (by rw [conjTranspose_conjTranspose]; exact he)
    (by rw [conjTranspose_conjTranspose]; linarith [(abs_le.mp hd).1])
  obtain ⟨s'⟩ := pair_levels hh hc
  have hi : interlayer Aᴴ = (interlayer A)ᴴ := by
    rw [interlayer_adjoint,interlayer,conjTranspose_conjTranspose]
  rw [conjTranspose_conjTranspose,interCost,hi,s'.susceptibility_adj,add_comm (first H A)] at h
  exact h

end CubicXY.Heat
