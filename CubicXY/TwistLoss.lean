module

public import CubicXY.WindowBudget
public import CubicXY.FiniteHeat

/-! A finite shift costs at most its quadratic approximation at the origin. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

theorem arc_second (ha : ∀ x, Nonempty (Levels (arc H A B x))) (hq : admissible X q) :
    Second (fun x => (Z H q)⁻¹ * Z (arc H A B x) q)
      (action H q A A + (moment (state H q) (-B)).re) := by
  let s x := Classical.choice (ha x)
  have hp : 0 < Z H q := by simpa only [arc_zero] using (s 0).positive q hq
  have hh : Second (fun x => Z (arc H A B x) q)
      (Z H q * (action H q A A + (moment (state H q) (-B)).re)) := by
    refine ⟨_,fun x => (s x).deriv_Z q (arc_deriv H A B x),?_⟩
    simpa only [arc_zero,speed_zero] using! (s 0).curve hq (arc_deriv H A B 0) (speed_deriv A B)
  simpa only [inv_mul_cancel_left₀ hp.ne'] using! hh.scale (Z H q)⁻¹

theorem physical_second (hT : 0 < T) (ht : 0 ≤ t) (μ : ℝ) (hq : admissible (Site L) q)
    (k : Axis) (z : Site L) :
    Second (fun a => (windowAmp t T μ q k z 1 a 0).re)
      (-(volume L * helicity L (hotFree t T μ L q k) / T)) := by
  have hm := fun x => (arc_under (div_nonneg ht hT.le) μ L k q x).trace
  have hf (x : ℝ) : hotFree t T μ L q k x =
      -T*log (Z (arc (gen t T μ L) (T⁻¹ • current t L k) (T⁻¹ • stress t L k) x) q) := by
    rw [Z,restricted,arc_eq,mask_eq]; rfl
  have hy := (arc_response (arc_levels t T μ L k) hq hm hf hT L).2.2
  simp only [windowAmp_plain,window_mass t T μ hq,hy]
  convert arc_second (arc_levels t T μ L k) hq using 1
  · rfl
  have := volume_pos L
  field_simp

theorem twist_loss (hT : 0 < T) (ht : 0 ≤ t) (μ : ℝ) (hq : admissible (Site L) q)
    (k : Axis) (z : Site L) (ha : 0 < a) :
    2*(1 - mass (windowWave t T μ q k z a)) ≤
      volume L * helicity L (hotFree t T μ L q k) / T * a^2 := by
  have hp := plain_pos (div_nonneg ht hT.le) μ q k z
  have hh := (physical_second hT ht μ hq k z).dyadic_loss (fun x => hp.bound x 0) hp.dyadic ha
  rwa [windowAmp_plain,windowAmp_plain,window_one _ _ _ hq,neg_neg] at hh

theorem signal_to_twist (hT : 0 < T) (ht : 0 ≤ t) (μ : ℝ) (hq : admissible (Site L) q)
    (k : Axis) (z : Site L) (ha : 0 < a) (s : ℝ) :
    2*s*windowSignal t T μ q k z a ≤
      s^2*(volume L * helicity L (hotFree t T μ L q k) / T * a^2) +
        slabCost (sizeRate t T μ) * volume L + 2*|s| * tagCost (sizeRate t T μ) := by
  refine (window_compare (div_nonneg ht hT.le) μ hq k z a s).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (twist_loss hT ht μ hq k z ha) (sq_nonneg s)]

end CubicXY.Heat
