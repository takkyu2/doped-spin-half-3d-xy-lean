module

public import CubicXY.OverlapCost

/-! A weighted square budget for every single sector at every real physical twist. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {s e : ℝ} {H U : Op (Site L)}

def slopeWeight (k : Axis) (a : ℝ) (p : Site L) := sinP p k * cos a - cosP p k * sin a

theorem slope_eq (k : Axis) (a : ℝ) (p : Site L) :
    slopeWeight k a p = sin (angle (component p k) - a) := by
  rw [slopeWeight,sinP_eq,cosP_eq,sin_sub]

theorem flow_sq (t T : ℝ) (k : Axis) (a : ℝ) (p : Site L) :
    flowWeight t T k a p ^ 2 ≤ (2*(t/T))^2 := by
  change (2*(t/T) * slopeWeight k a p)^2 ≤ _
  rw [slope_eq,mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one _) 2)

@[fun_prop] theorem cont_overlap (H U : Op (Site L)) (p : Site L) :
    Continuous (overlapEven H U p) := by
  change Continuous (fun s => overlapEven H U p s)
  simp only [overlapEven,overlapAt,hsPair,rising]
  fun_prop

theorem test_floor (t T μ : ℝ) (q : Option ℕ) (k : Axis) (a : ℝ) (f : Site L → ℝ)
    {D : ℝ} (hd : ∀ s, |s| ≤ spanTime (sizeRate t T μ) →
      D ≤ ∑ p, f p * flowWeight t T k a p *
        overlapEven (twisted t T μ L k a) (plate t T μ L q k a) p s) :
    2*spanTime (sizeRate t T μ)*D ≤ colourTest t T μ q k a f := by
  let e := spanTime (sizeRate t T μ)
  have he : 0 < e := span_pos (size_min _ _ _)
  let F s := ∑ p, f p * flowWeight t T k a p *
        overlapEven (twisted t T μ L k a) (plate t T μ L q k a) p s
  have hc : Continuous F := by unfold F; fun_prop
  have hm := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume)
    (by linarith : -e ≤ e) (intervalIntegrable_const (c:=D)) (hc.intervalIntegrable _ _)
    (fun s hs => hd s (abs_le.mpr hs))
  rw [intervalIntegral.integral_const,smul_eq_mul,show e - -e = 2*e by ring] at hm
  rw [colour_integral]
  exact hm

theorem content_estimate (h : 0 ≤ t/T) (μ : ℝ) (hq : admissible (Site L) q)
    (k : Axis) (a : ℝ) :
    let K := sizeRate t T μ
    let e := spanTime K
    let W := flowWeight (L:=L) t T k a
    let U := plate t T μ L q k a
    e^2 * (∑ p, W p ^ 2 * content U p) ≤
      (slabCost K + 2*e^2*(2*(t/T))^2*remainderPrice K)*volume L := by
  intro K e W U
  let H := twisted t T μ L k a
  let M := ∑ p, W p ^ 2 * content U p
  have he : 0 < e := span_pos (size_min _ _ _)
  have hf : ∀ s, |s| ≤ e → M - (2*(t/T))^2*(remainderPrice K * volume L) ≤
      ∑ p, W p * flowWeight t T k a p * overlapEven H U p s := by
    intro s hs
    obtain ⟨hp,hr⟩ := twist_remainder h μ hq k a hs
    rw [sub_le_iff_le_add]
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr (sq_nonneg _)))
    rw [Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    have hl := mul_le_mul_of_nonneg_right (flow_sq t T k a p) (remainder_nn H U p s)
    have hv := mul_le_mul_of_nonneg_left (hp p) (sq_nonneg (W p))
    change W p ^ 2 * content U p ≤ W p * W p * _ + _
    change W p ^ 2 * remainderAt H U p s ≤ _ at hl
    change W p ^ 2 * content U p ≤ W p^2*(overlapEven H U p s + remainderAt H U p s) at hv
    linarith only [hv,hl]
  have ht : 2*e*(M - (2*(t/T))^2*(remainderPrice K * volume L)) ≤ colourTest t T μ q k a W :=
    test_floor t T μ q k a W hf
  have hu := colour_test_bound h μ hq k a e W
  have hv : (∑ p, W p ^ 2 * hsSq (rising H U p 0)) ≤ M := by
    refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [rising_zero]; exact le_add_of_nonneg_right (sq_nonneg _)
  change e*colourTest t T μ q k a W ≤ e^2*(∑ p, W p ^ 2 * hsSq (rising H U p 0)) +
    slabCost K * volume L at hu
  change e^2*M ≤ _
  linarith only [hu,mul_le_mul_of_nonneg_left ht he.le,mul_le_mul_of_nonneg_left hv (sq_nonneg e)]

def infraredPrice (t T μ : ℝ) :=
  let K := sizeRate t T μ
  let e := spanTime K
  (slabCost K + 2*e^2*(2*(t/T))^2*remainderPrice K) / (e^2*(2*(t/T))^2)

theorem infrared_price_nn (t T μ : ℝ) : 0 ≤ infraredPrice t T μ := by
  have h : 0 < sizeRate t T μ := lt_of_lt_of_le zero_lt_one (size_min _ _ _)
  unfold infraredPrice slabCost remainderPrice fourPrice tradePrice
  dsimp only
  positivity

theorem sector_infrared (ht : 0 < t) (hT : 0 < T) (μ : ℝ) (hq : admissible (Site L) q)
    (k : Axis) (a : ℝ) :
    ∑ p, slopeWeight k a p ^ 2 * content (plate t T μ L q k a) p ≤
      infraredPrice t T μ * volume L := by
  have he := span_pos (size_min t T μ)
  unfold infraredPrice
  dsimp only
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm,mul_assoc,Finset.mul_sum]
  have hh := content_estimate (div_pos ht hT).le μ hq k a
  dsimp only at hh
  simpa only [flowWeight,slopeWeight,mul_pow,mul_assoc] using! hh

end CubicXY.Heat
