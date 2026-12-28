module

public import CubicXY.SectorAtom

/-! A projected tangent bound for the overlap of two Gibbs square roots. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

theorem hs_dist (A B : Op X) :
    hsSq (A-B) = hsSq A + hsSq B - 2 * hsPair B A := by
  have h := hs_flip A B
  simp only [hsSq,hsPair,conjTranspose_sub,sub_mul,mul_sub,trace_sub,Complex.sub_re] at h ⊢
  linarith

theorem hs_double (A B : Op X) : hsSq (A+B) ≤ 2 * (hsSq A + hsSq B) := by
  have h := hs_nn (A-B)
  simp only [hsSq,hsPair,conjTranspose_sub,sub_mul,mul_sub,trace_sub,Complex.sub_re,
    conjTranspose_add,add_mul,mul_add,trace_add,Complex.add_re] at h ⊢
  linarith

theorem Levels.half_tangent (s : Levels H) (ha : A.IsHermitian) (q : Option ℕ) (c : ℝ)
    (i : Config X) :
    (s.halfWeight q c i)^2 * (2 + (ev (s.vec i) (A-H)).re) ≤
    2 * c * s.halfWeight q c i * (ev (s.vec i) (flow A (1/2))).re := by
  by_cases hi : accepts q (s.N i)
  · have hj := peierls (ha.smul (show IsSelfAdjoint (1/2:ℝ) by simp [IsSelfAdjoint]))
      _ (s.unit i)
    rw [← Complex.coe_smul,ev_smul,real_mul_re,Complex.coe_smul] at hj
    have he := mul_le_mul_of_nonneg_left
      (add_one_le_exp (1/2 * (ev (s.vec i) A).re - 1/2 * s.E i)) (exp_pos (1/2*s.E i)).le
    rw [← exp_add,add_sub_cancel] at he
    have hx := mul_le_mul_of_nonneg_left (he.trans hj)
      (show 0 ≤ 2*c^2*exp (1/2*s.E i) by positivity)
    rw [halfWeight,ite_eq_left hi,ev_sub,Complex.sub_re,← s.mat_diag H,s.energy,diagonal_apply_eq,
      Complex.ofReal_re,flow]
    linarith only [hx]
  · simp [halfWeight,hi]

theorem Levels.half_overlap (s : Levels H) (ha : A.IsHermitian) (q : Option ℕ) (c : ℝ) :
    let U := halfState H q c
    2 * hsSq U + (U * U * (A-H)).trace.re ≤ 2 * hsPair U (halfState A q c) := by
  let U := halfState H q c
  have hm : U * mask X q = U := by
    apply s.mat_inj
    rw [s.mat_mul,s.mat_mask,s.mat_half,diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases he : accepts q (s.N i) <;> simp [halfWeight,he]
  have he : s.mat (U*U) = diagonal fun i => ((s.halfWeight q c i ^ 2:ℝ):ℂ) := by
    rw [s.mat_mul,s.mat_half,diagonal_mul_diagonal]
    simp [pow_two]
  change 2 * hsSq U + (U * U * (A-H)).trace.re ≤ 2 * hsPair U (halfState A q c)
  have hu : U.IsHermitian := s.half_herm q c
  rw [hsSq,hsPair,hsPair,hu.eq,s.mat_trace_diag he,s.mat_trace_left he,show halfState A q c = (c:ℂ) • (mask X q * flow A (1/2)) by rfl,
    Matrix.mul_smul,← mul_assoc,hm,trace_smul,smul_eq_mul,real_mul_re,
    s.mat_trace_left (s.mat_half q c)]
  simp only [Complex.re_sum,Complex.ofReal_re,real_mul_re,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith only [s.half_tangent ha q c i]


theorem plate_gap (ht : 0 ≤ t/T) (μ : ℝ) (hq : admissible (Site L) q) (k : Axis) (a : ℝ) :
    hsSq (plate t T μ L q k a - anchor t T μ L q) ≤
      -(moment (torusState t T μ L q) (twisted t T μ L k a - gen t T μ L)).re := by
  obtain ⟨s⟩ := levels_twisted t T μ L k a
  have h := (levels t T μ L).half_overlap s.selfadjoint q (rootFactor t T μ L q)
  change 2*hsSq (anchor t T μ L q) + (anchor t T μ L q * anchor t T μ L q * (twisted t T μ L k a - gen t T μ L)).trace.re ≤
    2 * hsPair (anchor t T μ L q) (plate t T μ L q k a) at h
  rw [hs_dist,anchor_moment _ _ _ hq]
  linarith only [h,plate_bound ht μ hq k a,anchor_unit t T μ hq]

theorem cos_gap (a : ℝ) : 2 * (1 - cos a) ≤ a^2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x:=a/2)) 2
  rw [sq_abs,sq_abs] at hs
  have hc := cos_two_mul' (a/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc
  linarith only [hc,hs,sin_sq_add_cos_sq (a/2)]

theorem plate_close (ht : 0 < t) (hT : 0 < T) (μ : ℝ) (hq : admissible (Site L) q)
    (k : Axis) (a : ℝ) :
    hsSq (plate t T μ L q k a - anchor t T μ L q) ≤ 2*(t/T)*volume L*a^2 := by
  have h := plate_gap (div_pos ht hT).le μ hq k a
  have h' := plate_gap (div_pos ht hT).le μ hq k (-a)
  have hh : hsSq (plate t T μ L q k a - anchor t T μ L q) ≤
      2 * (1-cos a) * (T⁻¹ * contact t T μ L q k) := by
    simp only [twisted,arc,moment_sub,Complex.sub_re,sin_neg,cos_neg,← Complex.coe_smul,
      moment_add,moment_smul,Complex.add_re,real_mul_re] at h h'
    unfold contact
    have hz := hs_nn (plate t T μ L q k (-a) - anchor t T μ L q)
    linarith only [h,h',hz]
  have hb : signal (periodic (torusState t T μ L q)) k ≤ 1 :=
    (Complex.re_le_norm _).trans (mem_bounded.mp (hom hq t T μ).bounded _)
  have hc : T⁻¹ * contact t T μ L q k ≤ 2*(t/T)*volume L := by
    rw [(div_eq_iff (volume_pos L).ne').mp (contact_eq hq t T μ k)]
    have hv := volume_pos L
    rw [div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left hb
      (show 0 ≤ 2*t*T⁻¹*volume L by positivity)]
  have hv := volume_pos L
  exact hh.trans ((mul_le_mul_of_nonneg_left hc (by linarith [cos_le_one a])).trans
    ((mul_le_mul_of_nonneg_right (cos_gap a) (by positivity)).trans_eq (mul_comm _ _)))

end CubicXY.Heat
