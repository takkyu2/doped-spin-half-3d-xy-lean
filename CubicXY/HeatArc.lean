module

public import CubicXY.ThermalCurve

/-! Sine and cosine paths with the physical current and contact. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

def arc (H A B : Op X) (x : ℝ) := H + sin x • A + (cos x-1) • B
def speed (A B : Op X) (x : ℝ) := cos x • A - sin x • B

omit [Fintype X] in
@[simp] theorem arc_zero (H A B : Op X) : arc H A B 0 = H := by simp [arc]
omit [Fintype X] in
@[simp] theorem speed_zero (A B : Op X) : speed A B 0 = A := by simp [speed]

theorem arc_deriv (H A B : Op X) (x : ℝ) :
    HasDerivAt (arc H A B) (speed A B x) x := by
  simpa only [neg_smul,sub_eq_add_neg,speed,arc] using!
    (((hasDerivAt_sin x).smul_const A).const_add H).add
      (((hasDerivAt_cos x).sub_const 1).smul_const B)

theorem speed_deriv (A B : Op X) : HasDerivAt (speed A B) (-B) 0 := by
  simpa only [speed,sin_zero,cos_zero,neg_zero,zero_smul,one_smul,zero_sub] using!
    ((hasDerivAt_cos 0).smul_const A).sub ((hasDerivAt_sin 0).smul_const B)

omit [Fintype X] in
theorem arc_add (G H A B C D : Op X) (x : ℝ) :
    arc (G+H) (A+B) (C+D) x = arc G A C x + arc H B D x := by
  simp only [arc,smul_add]
  abel

omit [Fintype X] in
theorem arc_sum {ι : Type} (S : Finset ι) (H A B : ι → Op X) (x : ℝ) :
    arc (∑ i ∈ S, H i) (∑ i ∈ S, A i) (∑ i ∈ S, B i) x =
      ∑ i ∈ S, arc (H i) (A i) (B i) x := by
  simp only [arc,Finset.smul_sum,sum_add_distrib]

omit [Fintype X] in
theorem arc_scale (H A B : Op X) (x c : ℝ) :
    arc ((c:ℂ) • H) ((c:ℂ) • A) ((c:ℂ) • B) x = (c:ℂ) • arc H A B x := by
  simp only [arc,smul_add,Complex.coe_smul,smul_smul]
  rw [mul_comm _ c,mul_comm _ c]

omit [Fintype X] in
theorem arc_bond (A : Op X) (x : ℝ) :
    arc (evenPart A) (oddPart A) (evenPart A) x = waveBond A x := by
  rw [arc,waveBond,Complex.coe_smul,Complex.coe_smul,sub_smul,one_smul]
  abel

theorem arc_eq (t T μ : ℝ) (L : ℕ) (k : Axis) (x : ℝ) :
    arc (gen t T μ L) (T⁻¹ • current t L k) (T⁻¹ • stress t L k) x =
      (-((T⁻¹:ℝ):ℂ)) • phaseH t μ L k x := by
  rw [arc,gen,phaseH,smul_sub,smul_add,neg_smul,neg_smul,neg_smul]
  simp only [Complex.coe_smul,smul_smul,sub_smul,one_smul,smul_sub]
  rw [mul_comm (sin x),sub_mul,one_mul,mul_comm (cos x),sub_smul]
  abel

theorem arc_levels (t T μ : ℝ) (L : ℕ) (k : Axis) (x : ℝ) :
    Nonempty (Levels (arc (gen t T μ L) (T⁻¹ • current t L k) (T⁻¹ • stress t L k) x)) := by
  rw [arc_eq]
  apply levels_exist
  · simp [Matrix.IsHermitian,(phaseH_hermitian t μ L k x).eq]
  exact (number_phaseH _ _ _ _ _).smul_right _

theorem arc_split (t T μ : ℝ) (L : ℕ) (k : Axis) (x : ℝ) :
    arc (gen t T μ L) (T⁻¹ • current t L k) (T⁻¹ • stress t L k) x =
      bias (arc (gen t T 0 L) (T⁻¹ • current t L k) (T⁻¹ • stress t L k) x) (μ/T) := by
  rw [gen_bias]
  unfold arc bias
  abel

end CubicXY.Heat
