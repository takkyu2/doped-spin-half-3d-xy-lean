module

public import CubicXY.FieldIndependence
public import CubicXY.TwistModel

/-! Orthogonal number projections and the phased Hamiltonian. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

variable {X : Type} [Fintype X] {L : ℕ} {m : ℤ} {ψ v w : Wave X}

theorem HasCount.fixed (h : HasCount m v) : sector m v = v := by
  funext σ
  by_cases hz : v σ = 0
  · simp [sector,hz]
  simp [sector,h σ hz]

theorem HasCount.of_fixed (h : sector m v = v) : HasCount m v := by
  rw [← h]
  exact sector_count _ _

theorem HasCount.of_eigen (h : numOp X *ᵥ v = (m:ℂ) • v) : HasCount m v := by
  intro σ hv
  have he := congrFun h σ
  rw [number_act,Pi.smul_apply,smul_eq_mul] at he
  exact_mod_cast mul_right_cancel₀ hv he

theorem HasCount.act (hv : HasCount m v) {A : Op X} (ha : Commute (numOp X) A) :
    HasCount m (A *ᵥ v) :=
  HasCount.of_eigen (number_action_preserve ha hv.eigen)

theorem sector_add (m : ℤ) (v w : Wave X) : sector m (v+w) = sector m v + sector m w := by
  funext i
  by_cases he : countBits i = m <;> simp [sector,he]

theorem sector_sub (m : ℤ) (v w : Wave X) : sector m (v-w) = sector m v - sector m w := by
  funext i
  by_cases he : countBits i = m <;> simp [sector,he]

theorem sector_smul (m : ℤ) (z : ℂ) (v : Wave X) : sector m (z • v) = z • sector m v := by
  funext i
  by_cases he : countBits i = m <;> simp [sector,he]

theorem sector_br (m : ℤ) (v w : Wave X) : br (sector m v) w = br v (sector m w) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : countBits i = m <;> simp [sector,he]

theorem HasCount.br_sector (hv : HasCount m v) (w : Wave X) :
    br v (sector m w) = br v w := by rw [← sector_br,hv.fixed]

theorem HasCount.sub (hv : HasCount m v) (hw : HasCount m w) : HasCount m (v-w) :=
  HasCount.of_fixed (by rw [sector_sub,hv.fixed,hw.fixed])

theorem HasCount.add (hv : HasCount m v) (hw : HasCount m w) : HasCount m (v+w) :=
  HasCount.of_fixed (by rw [sector_add,hv.fixed,hw.fixed])

theorem sector_mulVec {A : Op X} (hc : Commute (numOp X) A) (hh : A.IsHermitian)
    (m : ℤ) (v : Wave X) : sector m (A *ᵥ v) = A *ᵥ sector m v := by
  have he (u : Wave X) : br u (sector m (A *ᵥ v)) = br u (A *ᵥ sector m v) := by
    have hs (u w : Wave X) : br u (A *ᵥ w) = br (A *ᵥ u) w := by rw [br_adj,hh.eq]
    rw [← sector_br,hs,hs]
    rw [← ((sector_count m u).act hc).br_sector v,br_adj,hh.eq,sector_br,
      ((sector_count m v).act hc).fixed,br_adj,hh.eq]
  have hz := he (sector m (A *ᵥ v) - A *ᵥ sector m v)
  rw [← sub_eq_zero,← br_sub,br_self,Complex.ofReal_eq_zero] at hz
  apply sub_eq_zero.mp
  funext σ
  by_contra hn
  exact (mass_pos_at hn).ne' hz

theorem stress_hermitian (t : ℝ) (L : ℕ) (k : Axis) :
    (stress t L k).IsHermitian := by
  simp [Matrix.IsHermitian,stress,Matrix.conjTranspose_sum,Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul,add_comm]

theorem number_stress (t : ℝ) (L : ℕ) (k : Axis) :
    Commute (numOp _) (stress t L k) := by
  apply Commute.smul_right
  apply Commute.sum_right
  intro x _
  rw [bond,hop_adj]
  exact (comm_num_hop _ _).add_right (comm_num_hop _ _)

@[simp] theorem phaseH_zero (t μ : ℝ) (L : ℕ) (k : Axis) :
    phaseH t μ L k 0 = hamiltonian t μ L := by simp [phaseH]

theorem phaseH_hermitian (t μ : ℝ) (L : ℕ) (k : Axis) (a : ℝ) :
    (phaseH t μ L k a).IsHermitian := by
  simp only [Matrix.IsHermitian,phaseH,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,(stress_hermitian t L k).eq,
    (hamiltonian_hermitian t μ L).eq,(current_hermitian t L k).eq]

theorem number_phaseH (t μ : ℝ) (L : ℕ) (k : Axis) (a : ℝ) :
    Commute (numOp _) (phaseH t μ L k a) :=
  ((number_hamiltonian t μ L).add_right ((number_stress t L k).smul_right _)).sub_right
    ((number_current t L k).smul_right _)

def phaseGap (t μ E : ℝ) (L : ℕ) (k : Axis) (a : ℝ) :=
  phaseH t μ L k a - (E:ℂ) • (1 : Op (Site L))

@[simp] theorem phaseGap_zero (t μ E : ℝ) (L : ℕ) (k : Axis) :
    phaseGap t μ E L k 0 = shifted t μ E L := by simp [phaseGap,shifted]

theorem phaseGap_hermitian (t μ E : ℝ) (L : ℕ) (k : Axis) (a : ℝ) :
    (phaseGap t μ E L k a).IsHermitian := by
  apply (phaseH_hermitian t μ L k a).sub
  simp [Matrix.IsHermitian,Matrix.conjTranspose_smul]

theorem number_phaseGap (t μ E : ℝ) (L : ℕ) (k : Axis) (a : ℝ) :
    Commute (numOp _) (phaseGap t μ E L k a) :=
  (number_phaseH t μ L k a).sub_right ((Commute.one_right _).smul_right _)

end CubicXY
