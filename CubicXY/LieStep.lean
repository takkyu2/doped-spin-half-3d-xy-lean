module

public import CubicXY.FactorTrace

/-! Product approximation by first-order agreement at zero. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {X : Type} [Fintype X] {A B C : Op X} {a b c : ℝ} {n : ℕ}

open scoped Matrix.Norms.Operator

theorem pow_difference (ha : ‖A‖ ≤ c) (hb : ‖B‖ ≤ c) (hc : 1 ≤ c) (n : ℕ) :
    ‖A^n - B^n‖ ≤ n * ‖A-B‖ * c^n := by
  have hc' : 0 ≤ c := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show A^(n+1) - B^(n+1) = (A^n-B^n)*A + B^n*(A-B) by
      rw [Matrix.sub_mul,Matrix.mul_sub,pow_succ,pow_succ]; abel]
    refine (norm_add_le ..).trans ?_
    refine (add_le_add ((norm_mul_le ..).trans (mul_le_mul ih ha (norm_nonneg _) (by positivity)))
      ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right ((norm_pow_le B n).trans
        (pow_le_pow_left₀ (norm_nonneg _) hb n)) (norm_nonneg _)))).trans ?_
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ c^n * ‖A-B‖ by positivity)]

def flow (A : Op X) (s : ℝ) := NormedSpace.exp (s • A)

theorem flow_zero (A : Op X) : flow A 0 = 1 := by simp [flow]

theorem flow_diff (A : Op X) : HasDerivAt (flow A) A 0 := by
  simpa [flow] using! hasDerivAt_exp_smul_const A (0:ℝ)

theorem flow_pow (A : Op X) (n : ℕ) (hn : 0 < n) :
    (flow A (n:ℝ)⁻¹)^n = NormedSpace.exp A := by
  rw [flow,← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    mul_inv_cancel₀ (by positivity),one_smul]

theorem tangent_seq {f : ℝ → Op X} (h : HasDerivAt f A 0) (hf : f 0 = 1) :
    Tendsto (fun n : ℕ => (n:ℝ) • (f (n:ℝ)⁻¹ - 1)) atTop (𝓝 A) := by
  have hv := (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
  have he := (hasDerivAt_iff_tendsto_slope_zero.mp h).comp
    (hv.mono_right (nhdsGT_le_nhdsNE _))
  simpa only [Function.comp_def,inv_inv,zero_add,hf] using! he

theorem power_limit {f : ℝ → Op X} (h : HasDerivAt f A 0) (hf : f 0 = 1) :
    Tendsto (fun n : ℕ => (f (n:ℝ)⁻¹)^n) atTop (𝓝 (NormedSpace.exp A)) := by
  have u := tangent_seq h hf
  have v := tangent_seq (flow_diff A) (flow_zero A)
  let c := ‖A‖ + 1
  have hc : ‖A‖ < c := lt_add_one _
  have hm := (((u.sub v).norm).mul_const (Real.exp c))
  rw [sub_self,norm_zero,zero_mul] at hm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hm
  filter_upwards [eventually_gt_atTop (0:ℕ),u.norm.eventually (gt_mem_nhds hc),
    v.norm.eventually (gt_mem_nhds hc)] with n hn hu hv
  have hn' : (0:ℝ) < n := by positivity
  have hq : 1 ≤ Real.exp (c/n) := Real.one_le_exp (by unfold c; positivity)
  have ha (U : Op X) (hu : ‖(n:ℝ) • (U-1)‖ < c) : ‖U‖ ≤ Real.exp (c/n) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hn',mul_comm] at hu
    have hw := (lt_div_iff₀ hn').mpr hu
    have ht := norm_add_le (U-1) 1
    rw [sub_add_cancel,norm_one] at ht
    linarith [Real.add_one_le_exp (c/n)]
  rw [← flow_pow A n hn]
  refine (pow_difference (ha _ hu) (ha _ hv) hq n).trans_eq ?_
  simp only [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hn',
    ← Real.exp_nat_mul,mul_div_cancel₀ _ hn'.ne']

theorem lie_limit (A B : Op X) :
    Tendsto (fun n : ℕ => (flow A (n:ℝ)⁻¹ * flow B (n:ℝ)⁻¹)^n)
      atTop (𝓝 (NormedSpace.exp (A+B))) := by
  have h := (flow_diff A).mul (flow_diff B)
  rw [flow_zero,flow_zero,one_mul,mul_one] at h
  exact power_limit h (by simp [flow_zero])

end CubicXY.Heat
