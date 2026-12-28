module

public import CubicXY.Tag

/-! A cyclic family of phase comparisons for the curvature. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

variable {t μ : ℝ} {L : ℕ} {k : Axis} {r : Site L} {F : ℝ → ℝ} {ψ v : Wave (Site L)}

abbrev Two (L : ℕ) := Op (Site L × Bool)

def tagged (x : Site L) (k : Axis) (r : Site L) :=
  tag x (x + project L (step k)) (x-r)

def tagSum (t : ℝ) (k : Axis) (r : Site L) (f : Two L → Two L) :=
  ∑ x : Site L, (t:ℂ) • f (tagged x k r)

theorem tag_site (x : Site L) (k : Axis) (r : Site L) (d : ℝ) (ht : 0 ≤ t) :
    Deforms (foldOp (lift2 ((-(t:ℂ)) • (∑ i, (bond L x i + (bond L x i)ᴴ)))))
      (foldOp ((t:ℂ) • (lift2 (oddPart (bond L x k)) + (d:ℂ) • oddPart (tagged x k r))))
      (foldOp ((t:ℂ) • (((1+d^2:ℝ):ℂ) • lift2 (evenPart (bond L x k)) +
        ((2*d:ℝ):ℂ) • evenPart (tagged x k r)))) := by
  rw [lift2_smul,fold_smul,fold_smul,fold_smul,neg_smul,← smul_neg,Fin.sum_univ_three,
    lift2_add,lift2_add,fold_add,fold_add,neg_add,neg_add]
  apply Deforms.scale _ ht
  have h (i : Axis) := tag_pair x (x + project L (step i)) (x-r) d
  fin_cases k
  · exact ((h 0).plus_static (deform_still x 1)).plus_static (deform_still x 2)
  · rw [add_comm (-foldOp _)]
    exact ((h 1).plus_static (deform_still x 0)).plus_static (deform_still x 2)
  · rw [add_comm (_ + _),← add_assoc]
    exact ((h 2).plus_static (deform_still x 0)).plus_static (deform_still x 1)

def tagDrive (t : ℝ) (k : Axis) (r : Site L) (d : ℝ) :=
  lift2 (current t L k) + (d:ℂ) • tagSum t k r oddPart

def tagCurve (t : ℝ) (k : Axis) (r : Site L) (d : ℝ) :=
  ((1+d^2:ℝ):ℂ) • lift2 (stress t L k) + ((2*d:ℝ):ℂ) • tagSum t k r evenPart

theorem tagDrive_sum (t : ℝ) (k : Axis) (r : Site L) (d : ℝ) :
    tagDrive t k r d = ∑ x, (t:ℂ) • (lift2 (oddPart (bond L x k)) +
      (d:ℂ) • oddPart (tagged x k r)) := by
  simp only [tagDrive,tagSum,current,Finset.smul_sum,lift2_sum,lift2_smul,smul_add,
    Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [oddPart,lift2_smul,smul_smul,mul_comm]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem tagCurve_sum (t : ℝ) (k : Axis) (r : Site L) (d : ℝ) :
    tagCurve t k r d = ∑ x, (t:ℂ) • (((1+d^2:ℝ):ℂ) • lift2 (evenPart (bond L x k)) +
      ((2*d:ℝ):ℂ) • evenPart (tagged x k r)) := by
  rw [tagCurve,stress,lift2_smul,lift2_sum]
  simp only [tagSum,Finset.smul_sum,smul_add,
    Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => smul_comm _ _ _)
    (Finset.sum_congr rfl fun _ _ => smul_comm _ _ _)

theorem tag_total (ht : 0 ≤ t) (μ : ℝ) (k : Axis) (r : Site L) (d : ℝ) :
    Deforms (foldOp (lift2 (hamiltonian t μ L))) (foldOp (tagDrive t k r d))
      (foldOp (tagCurve t k r d)) := by
  rw [hamiltonian,lift2_sum,fold_sum,tagDrive_sum,tagCurve_sum,fold_sum,fold_sum]
  apply deform_sum
  intro x _
  rw [lift2_sub,fold_sub,sub_eq_add_neg]
  exact (tag_site x k r d ht).plus_static (deform_density x μ)

theorem tag_gap (ht : 0 ≤ t) (μ E : ℝ) (k : Axis) (r : Site L) (d : ℝ) :
    Deforms (foldOp (lift2 (shifted t μ E L))) (foldOp (tagDrive t k r d))
      (foldOp (tagCurve t k r d)) := by
  rw [shifted,lift2_sub,fold_sub,sub_eq_add_neg]
  apply (tag_total ht μ k r d).plus_static
  rw [lift2_smul,lift2_one,fold_smul,fold_add,fold_one,smul_add,neg_add,
    ← neg_smul,← Complex.ofReal_neg]
  exact (deform_constant (-E)).plus_static (deform_constant (-E))

theorem tag_hermitian (t : ℝ) (k : Axis) (r : Site L) (d : ℝ) :
    (tagDrive t k r d).IsHermitian := by
  simp only [Matrix.IsHermitian,tagDrive,tagSum,Matrix.conjTranspose_add,
    Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    ← lift2_adj,(current_hermitian t L k).eq,fun x => (oddPart_hermitian x).eq]

theorem StaticProbe.tag_bound (h : StaticProbe t μ L k F ψ v) (ht : 0 < t)
    (r : Site L) (d : ℝ) :
    2*d*(br (tangent ψ v) (tagSum t k r oddPart *ᵥ tensorWave ψ ψ)).re -
      d*(ev (tensorWave ψ ψ) (tagSum t k r evenPart)).re -
      d^2*(ev ψ (stress t L k)).re ≤ helicity L F * volume L := by
  let A := shifted t μ (energy t μ L ψ) L
  have hl : ∀ w, 0 ≤ (ev w A).re := by
    intro w
    unfold A
    rw [← gap_zero_field]
    exact h.ground.toField.lower _
  have hz : ev ψ A = 0 := by
    unfold A
    rw [← gap_zero_field]
    exact h.ground.toField.ev_zero
  have hu := h.ground.1
  have hp := deformation_pos (mixers_unit _) (tag_gap ht.le μ (energy t μ L ψ) k r d)
    (ev_lift2_nonneg hl)
  have he := hp.hessian (ψ:=tensorWave ψ ψ)
    (by rw [ev_lift2 _ _ hu,show ev ψ _ = _ from hz,mul_zero,Complex.zero_re])
    (tag_hermitian _ _ _ _) (tangent ψ v)
  have hn : ev v A = br v (current t L k *ᵥ ψ) := by
    rw [← br_ev,show A *ᵥ v = _ from h.action]
  unfold A at hz hn
  rw [tagDrive,tagCurve,Matrix.add_mulVec,Matrix.smul_mulVec,br_add,br_smul,tangent_lift hu h.orth,
    tangent_energy hu h.orth hz,hn,ev_add,ev_smul,ev_smul,ev_lift2 _ _ hu] at he
  simp only [Complex.add_re,real_mul_re,two_mul] at he
  rw [h.value,div_mul_cancel₀ _ (volume_pos L).ne']
  linarith only [he]

end CubicXY
