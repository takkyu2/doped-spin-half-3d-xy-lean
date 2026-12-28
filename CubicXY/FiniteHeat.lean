module

public import CubicXY.ArcUnder

/-! Exact positive-temperature twist curvature before taking the volume limit. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

theorem action_scale (H A B : Op X) (q : Option ℕ) (a b : ℝ) :
    action H q (a • A) (b • B) = a*b * action H q A B := by
  simp only [action,map_smul,Matrix.mul_smul,Matrix.smul_mul,trace_smul,Complex.smul_re,
    smul_eq_mul]
  ring

theorem arc_response (ha : ∀ x, Nonempty (Levels (arc H A B x))) (hq : admissible X q)
    (hm : ∀ x, Z (arc H A B x) q ≤ Z H q)
    {F : ℝ → ℝ} (he : ∀ x, F x = -T*log (Z (arc H A B x) q)) (hT : 0 < T) (L : ℕ) :
    TwistRegular L F ∧ 0 ≤ helicity L F ∧ helicity L F =
      -T*(action H q A A + (moment (state H q) (-B)).re) / volume L := by
  let s x := Classical.choice (ha x)
  let z x := (restricted (arc H A B x) q * speed A B x).trace.re
  refine curvature (w:=fun x => Z (arc H A B x) q) (z:=z) L hT he
    (fun x => (s x).positive _ hq) (fun x => (s x).deriv_Z q (arc_deriv H A B x))
    (fun x => by rw [arc_zero]; exact hm x) ?_
  simpa only [arc_zero,speed_zero,z] using! (s 0).curve hq (arc_deriv H A B 0)
    (speed_deriv A B)

def contact (t T μ : ℝ) (L : ℕ) (q : Option ℕ) (k : Axis) :=
  (moment (torusState t T μ L q) (stress t L k)).re

def staticCost (t T μ : ℝ) (L : ℕ) (q : Option ℕ) (k : Axis) :=
  action (gen t T μ L) q (current t L k) (current t L k) / T

theorem static_response (hT : 0 < T) (ht : 0 ≤ t) (hq : admissible (Site L) q) (μ : ℝ) (k : Axis) :
    TwistRegular L (hotFree t T μ L q k) ∧ 0 ≤ helicity L (hotFree t T μ L q k) ∧
      helicity L (hotFree t T μ L q k) =
        (contact t T μ L q k-staticCost t T μ L q k) / volume L := by
  have hm := fun x => (arc_under (div_nonneg ht hT.le) μ L k q x).trace
  have hf (x : ℝ) : hotFree t T μ L q k x =
      -T*log (Z (arc (gen t T μ L) (T⁻¹ • current t L k) (T⁻¹ • stress t L k) x) q) := by
    rw [Z,restricted,arc_eq,mask_eq]; rfl
  obtain ⟨hr,hy,he⟩ := arc_response (arc_levels t T μ L k) hq hm hf hT L
  refine ⟨hr,hy,he.trans ?_⟩
  rw [action_scale,← neg_smul,← Complex.coe_smul,moment_smul,real_mul_re]
  unfold contact staticCost torusState
  congr 1
  field_simp
  ring

end CubicXY.Heat
