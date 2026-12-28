module

public import CubicXY.SectorInfrared
public import CubicXY.GrandCorner
public import CubicXY.HotOptics
public import CubicXY.ThermalOrder

/-! Fourier inversion and a square estimate on the physical one-body matrix. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

def anchor (t T μ : ℝ) (L : ℕ) (q : Option ℕ) :=
  halfState (gen t T μ L) q (rootFactor t T μ L q)

@[simp] theorem plate_zero (t T μ : ℝ) (L : ℕ) (q : Option ℕ) (k : Axis) :
    plate t T μ L q k 0 = anchor t T μ L q := by rw [plate,twisted_zero,anchor]

theorem anchor_unit (t T μ : ℝ) (hq : admissible (Site L) q) :
    hsSq (anchor t T μ L q) = 1 := by
  rw [← plate_zero _ _ _ _ _ 0,hs_bend (inversion 0),← window_bend,window_one _ _ _ hq]

theorem anchor_square (t T μ : ℝ) (hq : admissible (Site L) q) :
    anchor t T μ L q * anchor t T μ L q =
      ((Z (gen t T μ L) q)⁻¹:ℂ) • restricted (gen t T μ L) q := by
  rw [anchor,(levels _ _ _ _).half_square,rootFactor,inv_pow,
    Real.sq_sqrt (gen_positive t T μ hq).le]
  simp

theorem anchor_moment (t T μ : ℝ) (hq : admissible (Site L) q) (A : Op (Site L)) :
    moment (torusState t T μ L q) A =
      (anchor t T μ L q * anchor t T μ L q * A).trace := by
  rw [torusState,moment_state,anchor_square _ _ _ hq,Matrix.smul_mul,trace_smul,
    smul_eq_mul,(levels _ _ _ _).real_trace,div_eq_inv_mul]

theorem hs_complex (A : Op X) : (hsSq A:ℂ) = (Aᴴ*A).trace := by
  rw [hs_wave,← br_self,asWave_br]

theorem matter_eq (t T μ : ℝ) (hq : admissible (Site L) q) (p : Site L) :
    moment (torusState t T μ L q) ((bMode p)ᴴ * bMode p) =
      (matter (anchor t T μ L q) p:ℂ) := by
  have hu : (anchor t T μ L q).IsHermitian := (levels t T μ L).half_herm _ _
  rw [anchor_moment _ _ _ hq,matter,hs_complex,conjTranspose_mul,hu.eq,
    ← mul_assoc (anchor t T μ L q * (bMode p)ᴴ),trace_mul_cycle (anchor t T μ L q * (bMode p)ᴴ) (bMode p) (anchor t T μ L q)]
  simp only [mul_assoc]

theorem sector_inverse (t T μ : ℝ) (hq : admissible (Site L) q) (u : Site L) :
    boxPair (torusState t T μ L q) u = seriesBox (matter (anchor t T μ L q)) u := by
  have hi := hom hq t T μ
  have he := congrArg (moment (torusState t T μ L q)) (hop_mode u)
  simp only [moment_sum,moment_smul,hi.pair,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,matter_eq _ _ _ hq] at he
  rw [seriesBox,he,show (Fintype.card (Site L):ℂ) = (volume L:ℂ) by simp [volume],
    inv_mul_cancel_left₀ (volume_ne _)]

def peak (U : Op (Site L)) := matter U 0 / volume L

theorem sector_peak (t T μ : ℝ) (hq : admissible (Site L) q) :
    hotRowMean L (periodic (torusState t T μ L q)) = (peak (anchor t T μ L q):ℂ) := by
  have he := sum_series (matter (anchor t T μ L q)) (0 : Site L)
  simp only [zero_tone,one_mul,← sector_inverse _ _ _ hq] at he
  change (∑ x : Site L, corr (periodic (torusState t T μ L q)) 0 (liftSite L x)) / (volume L:ℂ) = _
  rw [peak,Complex.ofReal_div,← he]
  congr 1
  exact sum_congr rfl fun x _ => by rw [← (hom hq _ _ _).project,lift_project]

theorem axis_anchor (ht : 0 < t) (hT : 0 < T) (μ : ℝ) (hq : admissible (Site L) q)
    (k : Axis) :
    ∑ p, sinP p k ^ 2 * content (anchor t T μ L q) p ≤ infraredPrice t T μ * volume L := by
  simpa [slopeWeight] using sector_infrared ht hT μ hq k 0

theorem anchor_budget (ht : 0 < t) (hT : 0 < T) (μ : ℝ) (hq : admissible (Site L) q) :
    ∑ p, weightP p * content (anchor t T μ L q) p ≤ 3 * infraredPrice t T μ * volume L := by
  simp only [weightP,add_mul,sum_add_distrib]
  have he := axis_anchor ht hT μ hq
  linarith only [he 0,he 1,he 2]

theorem matter_budget (ht : 0 < t) (hT : 0 < T) (μ : ℝ) (hq : admissible (Site L) q) :
    ∑ p, weightP p * matter (anchor t T μ L q) p ^ 2 ≤ 3 * infraredPrice t T μ * volume L :=
  (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (hs_nn _)) (weightP_nonneg p)).trans (anchor_budget ht hT μ hq)

end CubicXY.Heat
