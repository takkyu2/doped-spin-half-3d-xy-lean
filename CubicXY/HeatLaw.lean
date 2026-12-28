module

public import CubicXY.FactorTrace

/-! The Gibbs optimizer and comparison by arbitrary finite test states. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Real Finset
open scoped ComplexOrder

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {m n : Table X} {H A B : Op X}

def law (H : Op X) : Table X :=
  fun w => (NormedSpace.exp H * wordOp w).trace / (NormedSpace.exp H).trace

theorem law_mix (k : H.IsHermitian) :
    law H = ∑ i, weight k.eigenvalues (-1) i • pureMoments (mode k i) := by
  funext w
  simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_neg,one_smul,law,Finset.sum_apply,
    Pi.smul_apply,pureMoments] using gibbs_expansion k (-1) (wordOp w)

theorem law_ensemble (k : H.IsHermitian) : law H ∈ ensembles X := by
  rw [law_mix k]
  exact convex_closedConvexHull.sum_mem (fun i _ => (weight_pos _ _ i).le) (weight_sum _ _)
    (fun i _ => pure_ensemble (mode_unit k i))

theorem law_work (_k : H.IsHermitian) (A : Op X) :
    moment (law H) A = (NormedSpace.exp H * A).trace / (NormedSpace.exp H).trace := by
  conv_rhs => rw [matrix_expansion A]
  simp only [moment,law,Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,
    Finset.sum_div,mul_div_assoc]

theorem law_mixture (k : H.IsHermitian) :
    Mixture (law H) (weight k.eigenvalues (-1)) (mode k) := by
  refine ⟨mode_complete k,fun i => (weight_pos _ _ i).le,weight_sum _ _,fun A => ?_⟩
  rw [law_work k]
  simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_neg,one_smul,Complex.real_smul]
    using gibbs_expansion k (-1) A

theorem law_optimal (k : H.IsHermitian) :
    entropy (law H) + (moment (law H) H).re = Real.log (part H) := by
  have hw := law_mixture k
  refine le_antisymm (upper (law_ensemble k) k) ?_
  refine le_trans ?_ (add_le_add_left (hw.le (law_ensemble k)) _)
  rw [hw.2.2.2,Complex.re_sum,ent,← Finset.sum_add_distrib]
  let p := weight k.eigenvalues (-1)
  have hp (i) : Real.log (p i) = k.eigenvalues i - Real.log (part H) := by
    rw [part_spectrum k]
    have he : p i = Real.exp (k.eigenvalues i) / (∑ i, Real.exp (k.eigenvalues i)) := by
      simp [p,weight,partition]
    rw [he,Real.log_div (Real.exp_pos _).ne'
      (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne',Real.log_exp]
  have hg (i) : negMulLog (p i) + ((p i:ℂ) * ev (mode k i) H).re =
      p i * Real.log (part H) := by
    simp only [negMulLog,hp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,mode_energy]
    ring
  unfold p at hg
  simp only [hg,← Finset.sum_mul,weight_sum,one_mul,le_refl]

theorem part_le (k : H.IsHermitian) (ha : A.IsHermitian)
    {c : ℝ} (hh : ∀ ψ, mass ψ = 1 → (ev ψ H).re ≤ (ev ψ A).re + c) :
    Real.log (part H) ≤ Real.log (part A) + c := by
  have hw := law_mixture k
  have he : (moment (law H) H).re ≤ (moment (law H) A).re + c := by
    have hs := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hh _ (mode_unit k i)) (hw.2.1 i)
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hw.2.2.1,one_mul] at hs
    simp only [hw.2.2.2,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    exact hs
  linarith [upper (law_ensemble k) ha,law_optimal k]

end CubicXY.Heat
