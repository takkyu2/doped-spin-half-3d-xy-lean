module

public import CubicXY.ThermalShift

/-! Equal-time and neighbouring-sector lower bounds without inverting the projected matrix. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {U : Op X}

theorem hs_young (A B : Op X) : |hsPair A B| ≤ hsSq A + hsSq B := by
  rw [hsPair,← asWave_br,hs_wave,hs_wave,abs_le]
  have hn := wave_test (asWave A) (asWave B) (-1)
  have hp := wave_test (asWave A) (asWave B) 1
  constructor <;> linarith [mass_nonneg (asWave A),mass_nonneg (asWave B)]

theorem weave_cycle (U A B : Op X) : weave U A B = weave U B A := by
  rw [weave,weave,mul_assoc (U*A),trace_mul_comm,← mul_assoc]

theorem weave_diag (hu : U.IsHermitian) (A : Op X) :
    weave U (Aᴴ*A) (Aᴴ*A) = hsSq (A*U*Aᴴ) := by
  rw [weave,hsSq,hsPair,conjTranspose_mul,conjTranspose_mul,hu.eq,conjTranspose_conjTranspose]
  simp only [mul_assoc]
  rw [trace_mul_comm A]
  simp only [mul_assoc]

theorem sandwich_sq (hu : U.IsHermitian) (A : Op X) :
    hsSq (A*U) = (U*U*(Aᴴ*A)).trace.re := by
  rw [hsSq,hsPair,conjTranspose_mul,hu.eq,← mul_assoc,trace_mul_cycle (U*Aᴴ) A U]
  simp only [mul_assoc]

theorem Levels.weave_nn (s : Levels H) (q : Option ℕ) (c : ℝ) (ha : A.IsHermitian) :
    0 ≤ weave (halfState H q c) A A := by
  rw [s.woven (s.mat_half q c)]
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  rw [s.line_square ha]
  refine mul_nonneg ?_ (sq_nonneg _)
  unfold halfWeight
  split <;> split <;> simp
  rw [mul_mul_mul_comm,← pow_two]
  positivity

theorem Levels.occupation_sq (s : Levels H) (q : Option ℕ) (c : ℝ)
    (hu : hsSq (halfState H q c) ≤ 1) (A : Op X) :
    hsSq (A*halfState H q c)^2 ≤ weave (halfState H q c) (Aᴴ*A) (Aᴴ*A) := by
  let V := halfState H q c
  let x := hsSq (A*V)
  let D := Aᴴ*A
  let P := (x:ℂ) • (1 : Op X)
  have ha : (D-P).IsHermitian := by
    simp [IsHermitian,D,P,conjTranspose_smul]
  have hh : 0 ≤ weave V (D-P) (D-P) := s.weave_nn q c ha
  have he : (V*V*D).trace.re = x := (sandwich_sq (s.half_herm q c) A).symm
  have hf : (V*V).trace.re = hsSq V := by rw [hsSq,hsPair,(s.half_herm q c).eq]
  have hg : (V*D*V).trace.re = x := by rw [trace_mul_cycle]; exact he
  simp only [weave,P,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,trace_sub,
    trace_smul,Complex.sub_re,smul_eq_mul,real_mul_re,he,hf,hg] at hh
  change x^2 ≤ (V*D*V*D).trace.re
  have hx := mul_le_mul_of_nonneg_left (show hsSq V ≤ 1 from hu) (sq_nonneg x)
  linarith only [hh,hx]

theorem evolve_ad (H A B : Op X) (s : ℝ) :
    evolve H s (adOp A B) = adOp (evolve H s A) (evolve H s B) := by
  rw [adOp,adOp,← evolve_mul,← evolve_mul]
  simp only [evolve,mul_sub,sub_mul]

theorem evolve_fixed (hc : Commute H A) (s : ℝ) : evolve H s A = A := by
  have hf : Commute (flow H s) A := (hc.smul_left s).exp_left
  rw [evolve,hf.eq,mul_assoc,flow_cancel',mul_one]

def atTime (H B : Op X) (d : ℝ) := (evolve H (-d) B)ᴴ * evolve H (-d) B

theorem time_herm (H B : Op X) (d : ℝ) : (atTime H B d).IsHermitian := by
  simp [IsHermitian,atTime]

theorem moved_half (s : Levels H) (q : Option ℕ) (c d : ℝ) :
    evolve H d (halfState H q c) = halfState H q c := by
  rw [evolve,(s.half_move q c d).eq,mul_assoc,flow_cancel',mul_one]

theorem Levels.neighbour (s : Levels H) (q : Option ℕ) (c : ℝ) (B : Op X) (d : ℝ) :
    let V := halfState H q c
    weave V (Bᴴ*B) (Bᴴ*B) ≤ weave V (atTime H B d) (atTime H B (-d)) := by
  dsimp only
  rw [weave_diag (s.half_herm q c)]
  have hh : (B * halfState H q c * Bᴴ).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      (s.half_herm q c).eq,mul_assoc]
  refine (s.shifted_square hh d).trans_eq ?_
  simp only [weave,atTime,evolve_mul,moved_half s q c,neg_neg,evolve_adj s.selfadjoint,
    mul_assoc]
  rw [trace_mul_comm (evolve H d B)]
  simp only [mul_assoc]

end CubicXY.Heat
