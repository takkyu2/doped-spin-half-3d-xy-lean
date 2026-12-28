module

public import CubicXY.TwistLoss

/-! The projected half Boltzmann matrix and Hilbert–Schmidt products. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

def hsPair (A B : Op X) := (Aᴴ * B).trace.re
def hsSq (A : Op X) := hsPair A A

theorem hs_wave (A : Op X) : hsSq A = mass (asWave A) := by
  rw [hsSq,hsPair,← asWave_br,br_self,Complex.ofReal_re]

theorem hs_bend (r : Equiv.Perm X) (A : Op X) : hsSq A = mass (bend r A) := by
  rw [hsSq,hsPair,← bend_br r,br_self,Complex.ofReal_re]

theorem hs_nn (A : Op X) : 0 ≤ hsSq A := by rw [hs_wave]; exact mass_nonneg _

theorem hs_flip (A B : Op X) : hsPair A B = hsPair B A := by
  rw [hsPair,hsPair,← asWave_br,← asWave_br,br_re_flip]

theorem hs_adj (A B : Op X) : hsPair Aᴴ Bᴴ = hsPair B A := by
  rw [hsPair,hsPair,conjTranspose_conjTranspose,trace_mul_comm]

theorem hsSq_adj (A : Op X) : hsSq Aᴴ = hsSq A := hs_adj _ _

theorem hs_adjoint_pair (A B : Op X) : (A * Bᴴ).trace = conj (Aᴴ * B).trace := by
  rw [trace_mul_comm,starRingEnd_apply,← trace_conjTranspose,conjTranspose_mul,
    conjTranspose_conjTranspose]

theorem hs_left (A B : Op X) : hsSq (A*B) ≤ ‖A‖^2 * hsSq B := by
  have h (j : Config X) := mass_op A (fun i => B i j)
  have hc (U : Op X) : hsSq U = ∑ j, mass (fun i => U i j) := by
    rw [hsSq,hsPair,Matrix.trace,Complex.re_sum]
    simp only [diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
      Complex.re_sum,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re,mass]
  rw [hc,hc,Finset.mul_sum]
  exact sum_le_sum fun j _ => h j

theorem hs_right (A B : Op X) : hsSq (A*B) ≤ ‖B‖^2 * hsSq A := by
  rw [← hsSq_adj,conjTranspose_mul]
  have hn : ‖Bᴴ‖ = ‖B‖ := norm_star B
  simpa only [hsSq_adj,hn] using hs_left Bᴴ Aᴴ

def halfState (H : Op X) (q : Option ℕ) (c : ℝ) := (c:ℂ) • (mask X q * flow H (1/2))

theorem Levels.num_move (s : Levels H) : Commute (numOp X) H := by
  apply s.mat_inj
  rw [s.mat_mul,s.mat_mul,s.numbers,s.energy,diagonal_mul_diagonal,diagonal_mul_diagonal]
  simp only [mul_comm]

theorem Levels.mask_number (s : Levels H) (q : Option ℕ) : Commute (numOp X) (mask X q) := by
  apply s.mat_inj
  rw [s.mat_mul,s.mat_mul,s.numbers,s.mat_mask,diagonal_mul_diagonal,diagonal_mul_diagonal]
  simp only [mul_comm]

theorem Levels.half_number (s : Levels H) (q : Option ℕ) (c : ℝ) :
    Commute (numOp X) (halfState H q c) :=
  ((s.mask_number q).mul_right ((s.num_move.smul_right (1/2:ℝ)).exp_right)).smul_right _

theorem Levels.half_move (s : Levels H) (q : Option ℕ) (c a : ℝ) :
    Commute (flow H a) (halfState H q c) :=
  (((s.mask_move q).symm.mul_right ((Commute.refl H).smul_right
    (1/2:ℝ)).exp_right).smul_right _).smul_left a |>.exp_left

theorem Levels.half_herm (s : Levels H) (q : Option ℕ) (c : ℝ) :
    (halfState H q c).IsHermitian := by
  rw [IsHermitian,halfState,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    conjTranspose_mul,flow_adj s.selfadjoint,mask_adj,
    (show Commute (flow H (1/2)) (mask X q) from
      ((s.mask_move q).smul_right (1/2:ℝ)).exp_right.symm).eq]

theorem Levels.half_square (s : Levels H) (q : Option ℕ) (c : ℝ) :
    halfState H q c * halfState H q c = ((c^2:ℝ):ℂ) • restricted H q := by
  have he : Commute (flow H (1/2)) (mask X q) :=
    ((s.mask_move q).smul_right (1/2:ℝ)).exp_right.symm
  rw [halfState,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_two,Complex.ofReal_pow,
    ← mul_assoc,mul_assoc (mask X q),he.eq,← mul_assoc,mask_self,mul_assoc,flow_join,
    show (1/2:ℝ)+1/2=1 by norm_num,flow,one_smul]
  rfl

def plate (t T μ : ℝ) (L : ℕ) (q : Option ℕ) (k : Axis) (a : ℝ) :=
  halfState (twisted t T μ L k a) q (rootFactor t T μ L q)

theorem window_bend (t T μ : ℝ) (q : Option ℕ) (k : Axis) (z : Site L) (a : ℝ) :
    windowWave t T μ q k z a = bend (inversion z) (plate t T μ L q k a) := by
  obtain ⟨s⟩ := levels_twisted t T μ L k a
  rw [windowWave,strip s _ (mirror_twisted z t T μ k a),show (1/4:ℝ)+1/4=1/2 by norm_num,
    plate,halfState,bend_smul]

theorem plate_bound (h : 0 ≤ t/T) (μ : ℝ) (hq : admissible (Site L) q) (k : Axis) (a : ℝ) :
    hsSq (plate t T μ L q k a) ≤ 1 := by
  rw [hs_bend (inversion 0),← window_bend]
  exact window_max h μ hq k 0 a

end CubicXY.Heat
