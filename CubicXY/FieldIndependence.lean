module

public import CubicXY.Selection
public import CubicXY.Kubo

/-! The bare and supporting-field resolvents agree on the prescribed number sector. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

section Number

variable {t μ η : ℝ} {L : ℕ} {X : Type} [Fintype X]

theorem number_hamiltonian (t μ : ℝ) (L : ℕ) :
    Commute (numOp (Site L)) (hamiltonian t μ L) := by
  apply Commute.sum_right
  intro x _
  apply Commute.sub_right _ ((comm_num_hop x x).smul_right _)
  apply Commute.smul_right
  apply Commute.sum_right
  intro a _
  rw [bond, hop_adj]
  exact (comm_num_hop _ _).add_right (comm_num_hop _ _)

theorem number_current (t : ℝ) (L : ℕ) (k : Axis) :
    Commute (numOp (Site L)) (current t L k) := by
  apply Commute.smul_right
  apply Commute.sum_right
  intro x _
  rw [bond,hop_adj]
  exact (comm_num_hop _ _).sub_right (comm_num_hop _ _)

theorem bare_field (t μ : ℝ) (L : ℕ) :
    hamiltonian t μ L = hamiltonian t 0 L - (μ:ℂ) • numOp (Site L) := by
  simp [hamiltonian,numOp,Finset.sum_sub_distrib,Finset.smul_sum]

theorem number_ad (t μ η : ℝ) (L : ℕ) (k : Axis) (n : ℕ) :
    Commute (numOp (Site L)) ((adOp (hamiltonian t μ L))^[n] (current t L k)) ∧
    (adOp (hamiltonian t μ L))^[n] (current t L k) =
      (adOp (hamiltonian t η L))^[n] (current t L k) := by
  induction n with
  | zero => exact ⟨number_current _ _ _,rfl⟩
  | succ n ih =>
    have hm := number_hamiltonian t μ L
    simp only [Function.iterate_succ_apply']
    refine ⟨(hm.mul_right ih.1).sub_right (ih.1.mul_right hm),?_⟩
    rw [← ih.2]
    have hz : adOp (numOp (Site L)) ((adOp (hamiltonian t μ L))^[n] (current t L k)) = 0 :=
      sub_eq_zero.mpr ih.1.eq
    generalize (adOp (hamiltonian t μ L))^[n] (current t L k) = A at hz ⊢
    rw [bare_field t μ,bare_field t η,sub_ad,sub_ad,smul_ad,smul_ad,hz,smul_zero,smul_zero]

theorem number_action_preserve {A : Op X} (ha : Commute (numOp X) A) {v : Wave X}
    {z : ℂ} (hv : numOp X *ᵥ v = z • v) : numOp X *ᵥ A.mulVec v = z • A.mulVec v := by
  rw [Matrix.mulVec_mulVec,ha.eq,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_smul]

theorem square_cancel {H : Op X} (hh : H.IsHermitian) {ν : ℝ} (hν : 0 < ν) :
    let Q := H^2 + ((ν:ℂ)^2) • (1:Op X)
    Q⁻¹ * Q = 1 ∧ Q * Q⁻¹ = 1 := by
  dsimp only
  have he : H^2 + ((ν:ℂ)^2) • (1:Op X) =
      resolve hh (fun i => (((hh.eigenvalues i)^2+ν^2:ℝ):ℂ)) := by
    rw [resolve_pow hh]
    conv_lhs => rw [← resolve_one hh,resolve_smul,resolve_add]
    simp only [Complex.ofReal_add,Complex.ofReal_pow,mul_one]
  have hn (i) : (((hh.eigenvalues i)^2+ν^2:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (show hh.eigenvalues i ^ 2 + ν ^ 2 ≠ 0 by positivity)
  rw [resolve_inv_square hh hν,he,resolve_mul,resolve_mul]
  simp only [inv_mul_cancel₀ (hn _),mul_inv_cancel₀ (hn _),resolve_one,and_self]

theorem filter_congr {A B : Op X} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : Commute (numOp X) A) {v : Wave X} {z : ℂ} (hv : numOp X *ᵥ v = z • v)
    {ν : ℝ} (hν : 0 < ν) (he : ∀ w, numOp X *ᵥ w = z • w → A *ᵥ w = B *ᵥ w) :
    filterOp A ν *ᵥ v = filterOp B ν *ᵥ v := by
  let R (H : Op X) := H^2 + ((ν:ℂ)^2) • (1:Op X)
  let w := (R A)⁻¹ *ᵥ v
  have hw : R A *ᵥ w = v := by
    unfold w R
    rw [Matrix.mulVec_mulVec,(square_cancel ha hν).2,Matrix.one_mulVec]
  have inj : Function.Injective (R A).mulVec := by
    intro x y h
    have hx := congrArg ((R A)⁻¹).mulVec h
    unfold R at hx
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,(square_cancel ha hν).1,Matrix.one_mulVec,
      Matrix.one_mulVec] at hx
  have hr : Commute (numOp X) (R A) :=
    (hc.pow_right 2).add_right ((Commute.one_right _).smul_right _)
  have hn : numOp X *ᵥ w = z • w := by
    apply inj
    rw [Matrix.mulVec_mulVec,← hr.eq,← Matrix.mulVec_mulVec,Matrix.mulVec_smul,hw,hv]
  have hw' : R B *ᵥ w = v := by
    rw [← hw]
    unfold R
    rw [Matrix.add_mulVec,Matrix.add_mulVec,sq A,sq B,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      he _ (number_action_preserve hc hn),he _ hn]
  have hk : (R B)⁻¹ *ᵥ v = w := by
    rw [← hw']
    unfold R
    rw [Matrix.mulVec_mulVec,(square_cancel hb hν).1,Matrix.one_mulVec]
  change (A * (R A)⁻¹) *ᵥ v = (B * (R B)⁻¹) *ᵥ v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hk]
  exact he _ hn

theorem number_shifted (t μ E : ℝ) (L : ℕ) :
    Commute (numOp (Site L)) (shifted t μ E L) :=
  (number_hamiltonian t μ L).sub_right ((Commute.one_right _).smul_right _)

theorem shifted_hermitian (t μ E : ℝ) (L : ℕ) : (shifted t μ E L).IsHermitian := by
  rw [← gap_zero_field]
  exact gap_hermitian _ _ _ _ _

theorem HasCount.kubo_bare {m : ℤ} {ψ : Wave (Site L)} (hp : HasCount m ψ)
    (hu : mass ψ = 1) (t μ : ℝ) (k : Axis) {ν : ℝ} (hν : 0 < ν) :
    kubo t μ k ν L ψ = kubo t 0 k ν L ψ := by
  let A (a : ℝ) := shifted t a (energy t a L ψ) L
  have he (w) (hw : numOp (Site L) *ᵥ w = (m:ℂ) • w) : A μ *ᵥ w = A 0 *ᵥ w := by
    unfold A shifted
    rw [bare_field t μ,hp.energy_field hu t μ]
    simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hw,smul_smul,
      Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_intCast,sub_smul]
    abel
  have hf := filter_congr (shifted_hermitian t μ (energy t μ L ψ) L)
    (shifted_hermitian t 0 (energy t 0 L ψ) L) (number_shifted _ _ _ _)
    (number_action_preserve (number_current t L k) hp.eigen) hν he
  have hk : ev (current t L k *ᵥ ψ) (filterOp (A μ) ν) =
            ev (current t L k *ᵥ ψ) (filterOp (A 0) ν) := by
    rw [← br_ev,← br_ev]
    exact congrArg (br _) hf
  unfold A filterOp shifted at hk
  simp only [kubo,hk]

end Number

end CubicXY
