module

public import CubicXY.HeatArc

/-! Domination for a uniform phase in every single number sector. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

omit [Fintype X] in
theorem arc_span {x : ℝ} {D : Op X} (h : Under (arc H A B x) H) (hd : EntryPos D) :
    Under (arc (H+D) A B x) (H+D) := by
  have hu := h.add (under_self hd)
  rw [show arc (H+D) A B x = arc H A B x + D by unfold arc; abel]
  exact hu

omit [Fintype X] in
theorem arc_direction (P : Axis → Op X) (hp : ∀ i, EntryPos (P i)) (x : ℝ)
    (h : Under (arc (P k) A B x) (P k)) : Under (arc (∑ i, P i) A B x) (∑ i, P i) := by
  rw [← Finset.add_sum_erase _ P (mem_univ k)]
  exact arc_span h (sum_pos_entries fun i _ => hp _)

theorem bare_expansion (t T : ℝ) (L : ℕ) :
    gen t T 0 L = ∑ x : Site L, ((t/T:ℝ):ℂ) • (∑ i, evenPart (bond L x i)) := by
  rw [← term_total,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_option]
  simp only [term,evenPart,zero_add,Finset.smul_sum]

theorem thermo_current (t T : ℝ) (L : ℕ) (k : Axis) :
    T⁻¹ • current t L k = ∑ x, ((t/T:ℝ):ℂ) • oddPart (bond L x k) := by
  rw [← Complex.coe_smul T⁻¹]
  simp only [current,oddPart,Finset.smul_sum,smul_smul,div_eq_mul_inv,Complex.ofReal_mul]
  rw [show ((T⁻¹:ℝ):ℂ) * (Complex.I * t) = (t:ℂ)*↑(T⁻¹)*Complex.I by ring]

theorem thermo_stress (t T : ℝ) (L : ℕ) (k : Axis) :
    T⁻¹ • stress t L k = ∑ x, ((t/T:ℝ):ℂ) • evenPart (bond L x k) := by
  rw [← Complex.coe_smul T⁻¹]
  simp only [stress,evenPart,Finset.smul_sum,smul_smul,div_eq_mul_inv,Complex.ofReal_mul]
  rw [mul_comm _ (t:ℂ)]

theorem arc_under (ha : 0 ≤ t/T) (μ : ℝ) (L : ℕ) (k : Axis) (q : Option ℕ) (x : ℝ) :
    Under (restricted (arc (gen t T μ L) (T⁻¹ • current t L k)
      (T⁻¹ • stress t L k) x) q) (restricted (gen t T μ L) q) := by
  rw [arc_split,gen_bias t T μ]
  refine Under.restrict ?_ ?_ (gen_comm _ _ _ _) _ _
  · rw [bare_expansion,thermo_current,thermo_stress,arc_sum]
    refine under_sum _ _ _ fun y _ => ?_
    rw [arc_scale]
    have hp (i : Axis) : EntryPos (bond L y i) := (ladder_pos _ _).mul (ladder_pos _ _)
    refine Under.scaleC (arc_direction (fun i => evenPart (bond L y i)) (fun i => (hp i).add (hp i).adj) _ (k:=k) ?_) ha
    rw [arc_bond]
    exact wave_under (hp _) _
  · rw [arc_eq]
    exact (number_phaseH _ _ _ _ _).smul_right _

theorem restricted_pos (ha : 0 ≤ t/T) (μ : ℝ) (L : ℕ) (q : Option ℕ) :
    EntryPos (restricted (gen t T μ L) q) := (arc_under ha μ L 0 q 0).1

end CubicXY.Heat
