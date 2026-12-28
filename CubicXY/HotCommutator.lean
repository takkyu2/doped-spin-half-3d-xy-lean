module

public import CubicXY.MinorityMode

/-! Thermal evaluation of the local commutators from Moments. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {m : Table (Site L)} {ω : State}

theorem pauli_move (e : Equiv.Perm X) (x : X) : MovesOp e (pauliZ x) (pauliZ (e x)) :=
  (MovesOp.one e).sub ((MovesOp.edge e x x).smul _)

theorem zz_forward (t T μ : ℝ) (x : Site L) (k : Axis) :
    moment (grand t T μ L) (pauliZ x * pauliZ (x+project L (step k))) =
      (longitudinal (gibbs t μ T⁻¹ L) (step 0):ℂ) := by
  have h := homogeneous_grand t T μ L
  have he := move_moment (cubic_steps L k) ((pauli_move _ 0).mul
    (pauli_move _ (project L (step 0)))) none t T μ
  rw [torusState,state_all,exchange_zero,exchange_step,Equiv.swap_apply_left] at he
  have hz (x : Site L) (i : Axis) : moment (grand t T μ L)
      (pauliZ x * pauliZ (x+project L (step i))) =
      (longitudinal (gibbs t μ T⁻¹ L) (step i):ℂ) := by
    rw [add_comm x]; exact h.zz _ _
  rw [hz,← hz 0 k,← hz 0 0,zero_add,zero_add]
  exact he

theorem zz_backward (t T μ : ℝ) (x : Site L) (k : Axis) :
    moment (grand t T μ L) (pauliZ x * pauliZ (x-project L (step k))) =
      (longitudinal (gibbs t μ T⁻¹ L) (step 0):ℂ) := by
  rw [z_commute]
  simpa only [sub_add_cancel] using zz_forward t T μ (x-project L (step k)) k

theorem thermal_ladder_avg (t T μ : ℝ) (x : Site L) :
    moment (grand t T μ L) (ladder x true * adjacentOp x false) = (6:ℂ) * ↑(G (gibbs t μ T⁻¹ L)) := by
  have hi := homogeneous_grand t T μ L
  have he (k : Axis) : boxPair (grand t T μ L) (project L (step k)) + conj (boxPair (grand t T μ L) (project L (step k))) =
      2*(G (gibbs t μ T⁻¹ L):ℂ) := by
    rw [Complex.add_conj,hi.project,grand_periodic,Complex.ofReal_mul,Complex.ofReal_ofNat]
    exact congrArg (fun r : ℝ => 2*(r:ℂ)) (grand_signal t T μ L k)
  have hopdef (i j : Site L) : ladder i true * ladder j false = hop i j := rfl
  simp only [adjacentOp,mul_add,hopdef,moment_add,hi.pair,
    hi.back,he,Fin.sum_univ_three]
  ring

theorem thermal_z_neighbor (t T μ : ℝ) (p x : Site L) (k : Axis) :
    moment (grand t T μ L) (pauliZ x * adOp (bMode p)ᴴ (ladder (x+project L (step k)) false +
        ladder (x-project L (step k)) false)) =
    -2 * conj (coeffP p x) * (cosP p k:ℂ) * (longitudinal (gibbs t μ T⁻¹ L) (step 0):ℂ) := by
  rw [ad_linear,ad_mode_create,ad_mode_create,mul_add,mul_neg,mul_neg,Matrix.mul_smul,
    Matrix.mul_smul,moment_add,moment_opposite,moment_opposite,moment_smul,moment_smul,zz_forward,zz_backward,
    coeffP_add,coeffP_sub,map_mul,map_mul,starRingEnd_self_apply,cosP,Complex.re_eq_add_conj]
  ring

theorem thermal_z_sum (t T μ : ℝ) (p x : Site L) :
    moment (grand t T μ L) (pauliZ x * adOp (bMode p)ᴴ (adjacentOp x false)) =
    -6 * conj (coeffP p x) * (gamma p:ℂ) * (longitudinal (gibbs t μ T⁻¹ L) (step 0):ℂ) := by
  rw [adjacentOp,ad_sum,Finset.mul_sum,moment_sum,Fin.sum_univ_three,thermal_z_neighbor,
    thermal_z_neighbor,thermal_z_neighbor,gamma]
  push_cast
  ring

theorem thermal_local_double (ht : 0 < t) (T μ : ℝ) (p x : Site L) :
    moment (grand t T μ L) (adOp (bMode p)ᴴ (adOp (hamiltonian t μ L) (ladder x false))) =
    conj (coeffP p x) * (t:ℂ) * ↑(bandMoment t μ (gibbs t μ T⁻¹ L) (gamma p)) := by
  have hi := homogeneous_grand t T μ L
  rw [ad_hamiltonian,ad_linear,ad_smul,ad_product,ad_mode_z,Matrix.smul_mul,ad_smul,
    ad_mode_create,moment_add,moment_smul,moment_smul,moment_add,moment_smul,thermal_ladder_avg,
    thermal_z_sum,moment_opposite,moment_smul,hi.pauli,grand_periodic,bandMoment]
  push_cast
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp
  ring

theorem thermal_both (hh : H.IsHermitian) (A : Op X) :
    first H Aᴴ + first H A = -(moment (law H) (adOp Aᴴ (adOp H A))).re := by
  have hr : Rep (law H) := ensemble_family (law_ensemble hh)
  rw [first,first,conjTranspose_conjTranspose]
  conv_rhs => rw [adOp,moment_sub,Complex.sub_re]
  have he := congrArg Complex.re (hr.adj (adOp H A * Aᴴ))
  rw [conjTranspose_mul,conjTranspose_conjTranspose,ad_adjoint,hh.eq,ad_swap Aᴴ,
    mul_neg,moment_opposite,Complex.neg_re,Complex.conj_re] at he
  linarith

theorem thermal_identity (ht : 0 < t) (hT : 0 < T) (μ : ℝ) (p : Site L) :
    (first (gen t T μ L) (bMode p)ᴴ + first (gen t T μ L) (bMode p))*(T/t) =
      bandMoment t μ (gibbs t μ T⁻¹ L) (gamma p) := by
  rw [thermal_both (gen_herm _ _ _ _)]
  change -(moment (grand t T μ L) (adOp _ (adOp (gen _ _ _ _) _))).re * _ = _
  rw [gen,smul_ad,ad_smul,moment_smul,neg_mul (↑T⁻¹ : ℂ),Complex.neg_re,neg_neg,real_mul_re]
  have he : adOp (hamiltonian t μ L) (bMode p) =
      ∑ x, coeffP p x • adOp (hamiltonian t μ L) (ladder x false) := by
    simp only [bMode,transform,ad_sum,ad_smul]
  rw [he,ad_sum,moment_sum]
  have hf (x : Site L) (z : ℂ) : coeffP p x * (conj (coeffP p x) * (t:ℂ) * z) =
      (volume L:ℂ)⁻¹ * ((t:ℂ) * z) := by
    rw [mul_assoc (conj _),← mul_assoc,mul_comm (coeffP _ _),coeffP_self]
  simp only [ad_smul,moment_smul,thermal_local_double ht,hf,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,show (Fintype.card (Site L):ℂ) = (volume L:ℂ) by simp [volume],
    mul_inv_cancel_left₀ (volume_ne L),real_mul_re,Complex.ofReal_re]
  field_simp

end CubicXY.Heat
