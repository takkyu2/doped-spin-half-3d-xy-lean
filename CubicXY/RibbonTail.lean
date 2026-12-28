module

public import CubicXY.RibbonBound

/-! The mesh gap and the concentration of the zero-time pair of ladders. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

open Grid

variable {Q : ℕ → Option ℕ} {p : Site L} {x ε : ℝ}

theorem sine_gap (h : sinP p k ≠ 0) : 2 ≤ (L+4:ℝ)*|sinP p k| := by
  have hn : 1 ≤ (indexDist (component p k) : ℝ) := by
    have hn : indexDist (component p k) ≠ 0 := by
      intro he
      apply h
      rw [sinP_eq,← abs_eq_zero,angle_short,he]
      simp
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hh := angle_lower (component p k)
  rw [← sinP_eq,div_le_iff₀ (by positivity)] at hh
  linarith

theorem weight_gap (h : weightP p ≠ 0) : 1 ≤ (L+4:ℝ)^2 * weightP p := by
  have he : ∃ k, sinP p k ≠ 0 := by
    by_contra! hn
    exact h (by simp [weightP,hn])
  obtain ⟨k,hk⟩ := he
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (sine_gap hk) 2
  rw [mul_pow,sq_abs] at hs
  have hi : sinP p k ^ 2 ≤ weightP p := by
    rw [weightP]
    fin_cases k <;> simp <;> nlinarith [sq_nonneg (sinP p 0),sq_nonneg (sinP p 1),
      sq_nonneg (sinP p 2)]
  linarith only [hs,mul_le_mul_of_nonneg_left hi (sq_nonneg (L+4:ℝ))]

theorem ribbon_gap (U : Op (Site L)) (p : Site L) {w : ℝ} (h : 1 ≤ (L+4:ℝ)^2*w) :
    hsSq (ribbon U p) ≤ (L+4:ℝ)^2 * (w * content U p) := by
  rw [← mul_assoc]
  exact (le_add_of_nonneg_right (sq_nonneg (matter U p))).trans
    (le_mul_of_one_le_left (content_nn U p) h)

theorem tail_anchor (ht : 0 < t) (hT : 0 < T) (μ : ℝ) (hq : admissible (Site L) q) :
    let U := anchor t T μ L q
    tailSq U ≤ (3*infraredPrice t T μ / (L+4:ℝ) + (residue U 0).re - peak U)*volume L^2 := by
  intro U
  have hu : U.IsHermitian := (levels _ _ _ _).half_herm _ _
  have hp := volume_pos L
  have he (p : Site L) :
      hsSq (ribbon U p) ≤ (L+4:ℝ)^2 * (weightP p * content U p) + volume L * pointPart U p := by
    by_cases h : weightP p = 0
    · simpa [pointPart,h] using ribbon_upper hu p
    simpa [pointPart,h] using ribbon_gap U p (weight_gap h)
  have hi : ∑ p ∈ univ.erase 0, weightP p * content U p ≤ 3*infraredPrice t T μ * volume L :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ =>
      mul_nonneg (weightP_nonneg _) (content_nn _ _))).trans (anchor_budget ht hT μ hq)
  have hh : (∑ p ∈ univ.erase 0, pointPart U p) = (∑ p, pointPart U p) - matter U 0 := by
    rw [eq_sub_iff_add_eq,← point_origin]
    exact sum_erase_add _ _ (mem_univ _)
  refine (sum_le_sum (s:=univ.erase 0) (fun p _ => he p)).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hh]
  refine (add_le_add (mul_le_mul_of_nonneg_left hi (sq_nonneg _)) le_rfl).trans_eq ?_
  rw [residue_zero,peak,volume_eq]
  field_simp
  ring

theorem ThermalSeq.anchored_tail (hs : ThermalSeq t T μ Q (hotState t T ν))
    (hT : 0 < T) (ht : T ≤ t) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, tailSq (anchor t T μ L (Q L)) ≤ ε*volume L^2 := by
  have h : Tendsto (fun L : ℕ => 3*infraredPrice t T μ / (L+4:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop)
  have hf := (h.add (re_limit (hs.residue_limit hT ht 0))).sub (hs.peak_limit hT ht)
  rw [Complex.ofReal_re,zero_add,sub_self] at hf
  filter_upwards [hf.eventually (gt_mem_nhds hε)] with L hL
  exact (tail_anchor (hT.trans_le ht) hT μ (hs.1 L)).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hL) (sq_nonneg _))

def phaseStep (x : ℝ) (L : ℕ) := x/√(volume L)

theorem phase_pos (hx : 0 < x) (L : ℕ) : 0 < phaseStep x L :=
  div_pos hx (Real.sqrt_pos.mpr (volume_pos L))

theorem phase_small (hx : x ≤ 1) (L : ℕ) : (L+4:ℝ)*phaseStep x L ≤ 1 := by
  have he : (L+4:ℝ) ≤ √(volume L) := by
    apply Real.le_sqrt_of_sq_le
    rw [volume_eq,pow_succ _ 2]
    exact le_mul_of_one_le_right (sq_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) L])
  rw [phaseStep,← mul_div_assoc,div_le_iff₀ (Real.sqrt_pos.mpr (volume_pos L)),one_mul]
  exact (mul_le_of_le_one_right (by positivity) hx).trans he

theorem phase_sq (x : ℝ) (L : ℕ) : volume L * phaseStep x L ^ 2 = x^2 := by
  rw [phaseStep,div_pow,Real.sq_sqrt (volume_pos L).le,mul_div_cancel₀ _ (volume_pos L).ne']

theorem slope_gap (hx : 0 < x) (hx' : x ≤ 1) (hp : sinP p k ≠ 0) :
    1 ≤ (L+4:ℝ)^2 * slopeWeight k (phaseStep x L) p ^ 2 := by
  have h := abs_sin_sub_sin_le (angle (component p k)) (angle (component p k) - phaseStep x L)
  rw [sub_sub_cancel,abs_of_pos (phase_pos hx L),← sinP_eq,← slope_eq] at h
  have hi : |sinP p k| - |slopeWeight k (phaseStep x L) p| ≤ phaseStep x L :=
    (abs_sub_abs_le_abs_sub _ _).trans h
  have he : 1 ≤ (L+4:ℝ) * |slopeWeight k (phaseStep x L) p| := by
    linarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ (L+4:ℝ) by positivity),
      sine_gap hp,phase_small hx' L]
  simpa only [mul_pow,one_pow,sq_abs] using pow_le_pow_left₀ zero_le_one he 2


theorem phase_close (ht : 0 < t) (hT : 0 < T) (μ : ℝ) (hq : admissible (Site L) q)
    (k : Axis) (x : ℝ) :
    hsSq (plate t T μ L q k (phaseStep x L) - anchor t T μ L q) ≤ 2*(t/T)*x^2 := by
  apply (plate_close ht hT μ hq k _).trans_eq
  rw [mul_assoc,phase_sq]

theorem phase_bounds (ht : 0 < t) (hT : 0 < T) (μ : ℝ) (hq : admissible (Site L) q)
    (k : Axis) (x : ℝ) :
    let U := plate t T μ L q k (phaseStep x L)
    let W := anchor t T μ L q
    peak W ≤ 2*(peak U + 2*(t/T)*x^2) ∧
    tailSq U ≤ 2 * (tailSq W + volume L^2 * (2*(t/T)*x^2)) := by
  intro U W
  have h := phase_close ht hT μ hq k x
  have h' : hsSq (W-U) = hsSq (U-W) := by
    rw [hs_dist,hs_dist,hs_flip]; ring
  obtain ⟨S⟩ := levels_twisted t T μ L k (phaseStep x L)
  have hu : U.IsHermitian := S.half_herm _ _
  have hw : W.IsHermitian := (levels _ _ _ _).half_herm _ _
  constructor
  · exact (peak_move U W).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (h'.le.trans h)) (by norm_num))
  exact (tail_move hu hw).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (sq_nonneg _))) (by norm_num))

end CubicXY.Heat
