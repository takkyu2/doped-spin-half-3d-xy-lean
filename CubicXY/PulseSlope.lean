module

public import CubicXY.Reach

/-! Small positive-time perturbations of nonzero and zero entries. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {X : Type} [Fintype X] {A B C : Op X} {a b c : ℝ} {n : ℕ}

open scoped ComplexOrder

theorem slope_right {f : ℝ → ℝ} (h : HasDerivAt f a 0) (hf : f 0 = 0) (ha : 0 < a) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), 0 < f v := by
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp h).mono_left (nhdsGT_le_nhdsNE _)
  filter_upwards [ht.eventually (lt_mem_nhds ha),self_mem_nhdsWithin] with v hv h'
  simp only [zero_add,hf,sub_zero,smul_eq_mul] at hv
  exact pos_of_mul_pos_right hv (inv_nonneg.mpr (le_of_lt h'))

theorem small_norm {f : ℝ → ℂ} {z : ℂ} (h : HasDerivAt f z 0)
    (hp : 0 ≤ f 0) (hn : f 0 ≠ 0) (hz : z.re ≤ 0) (hc : 0 < c) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), ‖f v‖ ≤ Real.exp (v*c) * (f 0).re := by
  have hm := Complex.eq_coe_norm_of_nonneg hp
  have he : (f 0).re = ‖f 0‖ := congrArg Complex.re hm
  have hi : inner ℝ (f 0) z ≤ 0 := by
    change (z * conj (f 0)).re ≤ 0
    rw [hm,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hz (norm_nonneg _)
  have hd := (((((hasDerivAt_id' (0:ℝ)).mul_const c).exp).mul_const (f 0).re).pow 2).sub h.norm_sq
  have hv : 0 < (f 0).re := he ▸ norm_pos_iff.mpr hn
  simp only [zero_mul,Real.exp_zero,one_mul,show (2:ℕ)-1=1 by decide,pow_one,
    Nat.cast_ofNat] at hd
  have ht := slope_right hd (by simp [he]) (by
    have ha : 0 < 2 * (f 0).re * (c * (f 0).re) := by positivity
    linarith)
  filter_upwards [ht] with v hv'
  exact le_of_sq_le_sq (sub_nonneg.mp hv'.le) (by positivity)

theorem start_zero {f : ℝ → ℂ} {z : ℂ} (h : HasDerivAt f z 0) (hf : f 0 = 0)
    (hz : ‖z‖ ≤ 1) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), ‖f v‖ ≤ 2*v := by
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp h).mono_left (nhdsGT_le_nhdsNE _)
  filter_upwards [ht.norm.eventually (gt_mem_nhds (show ‖z‖ < 2 by linarith)),
    self_mem_nhdsWithin] with v hv h'
  change 0 < v at h'
  simp only [zero_add,hf,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h')] at hv
  exact (inv_mul_le_iff₀ h').mp hv.le |>.trans_eq (mul_comm _ _)

open scoped Matrix.Norms.Operator in
theorem entry_diff (A B : Op X) (i j : Config X) :
    HasDerivAt (fun v => (A * flow B v) i j) ((A*B) i j) 0 := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp ((flow_diff B).const_mul A)
  have hc : Continuous (fun C : Op X => C i j) := by fun_prop
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [Function.comp_def,Matrix.smul_apply,Matrix.sub_apply] using!
    hc.continuousAt.tendsto.comp h

theorem slope_nonpos (ha : EntryPos A) (hb : ∀ i j, (B i j).re ≤ 0)
    (i j : Config X) : ((A*B) i j).re ≤ 0 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  refine sum_nonpos fun k _ => ?_
  rw [Complex.mul_re,← (Complex.nonneg_iff.mp (ha i k)).2,zero_mul,sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (Complex.nonneg_iff.mp (ha i k)).1 (hb _ _)

theorem free_pulse (ha : EntryPos A) (ht : 0 < a) (hc : 0 < c)
    (hb : ∀ i j, (B i j).re ≤ 0) (hs : ∀ i j, B i j ≠ 0 → Reach A i j) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), Under (flow A a * flow B v) (Real.exp (v*c) • flow A a) := by
  have he := flow_pos ha ht.le
  have hh (i j) : ∀ᶠ v in 𝓝[>] (0:ℝ), ‖(flow A a * flow B v) i j‖ ≤
      (Real.exp (v*c) • flow A a i j).re := by
    by_cases hi : Reach A i j
    · have hd := entry_diff (flow A a) B i j
      have h₀ : (flow A a * flow B 0) i j = flow A a i j := by rw [flow_zero,Matrix.mul_one]
      have hu := small_norm hd (h₀.symm ▸ he _ _) (by rw [h₀]; exact hi.flow_ne ha ht)
        (slope_nonpos he hb _ _) hc
      simpa only [h₀,Complex.smul_re,smul_eq_mul] using hu
    have hz : flow A a i j = 0 := by_contra fun h => hi (flow_reach ha h)
    refine .of_forall fun v => ?_
    have hw := held_zero (i := i) (A := flow A a) (B := B) (Reach A i)
      (fun _ hn => by_contra fun h => hn (flow_reach ha h))
      (fun _ _ hv hw => Reach.trans ha hv (hs _ _ hw)) hi v
    simp [hw,hz]
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hh i)] with v hv
  exact ⟨scale_pos (Real.exp_pos _).le he,hv⟩

end CubicXY.Heat
