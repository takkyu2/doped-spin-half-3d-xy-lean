module

public import CubicXY.GateResponse

/-! Rotation of a single layer and spatial translations of the Fourier modes. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {z : ℂ}

def spinGate (X : Type) [Fintype X] (z : ℂ) : Op X :=
  diagonal (wavePhase fun _ => z)

theorem spin_unit (X : Type) [Fintype X] (hz : ‖z‖ = 1) : IsGate (spinGate X z) := by
  rw [IsGate,spinGate]
  ext i j : 1
  rw [mul_diagonal,conjTranspose_apply,diagonal_apply,Matrix.one_apply]
  have h (σ : Config X) : star (wavePhase (fun _ => z) σ) * wavePhase (fun _ => z) σ = 1 := by
    rw [Complex.star_def,Complex.conj_mul',wavePhase_norm _ (fun _ => hz)]
    norm_num
  by_cases he : i = j
  · subst j; simpa using h i
  simp [he,Ne.symm he]

theorem spin_word (hz : ‖z‖ = 1) (w : Word X) :
    act (spinGate X z) (wordOp w) = wordPhase (fun _ => z) w • wordOp w := by
  let U := spinGate X z
  have hu (ψ : Wave X) : U *ᵥ ψ = phased (fun _ => z) ψ := by
    funext i; unfold U spinGate; rw [Matrix.mulVec_diagonal]; rfl
  have he : wordOp w * U = wordPhase (fun _ => z) w • (U * wordOp w) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,hu,hu]
    exact funext (phase_action (fun _ => z) (fun _ => hz) v w)
  change Uᴴ*wordOp w*U = _
  rw [Matrix.mul_assoc,he,Matrix.mul_smul,← Matrix.mul_assoc,
    show Uᴴ * U = 1 from spin_unit _ hz,one_mul]

theorem spin_hop (hz : ‖z‖ = 1) (x y : X) :
    act (spinGate X z) (hop x y) = hop x y := by
  rw [← hop_word,spin_word hz,phase_constant hz]
  simp [diff]

theorem spin_gen (hz : ‖z‖ = 1) (t T μ : ℝ) (L : ℕ) :
    act (spinGate (Site L) z) (gen t T μ L) = gen t T μ L := by
  simp only [gen,hamiltonian,bond,act_smul,act_sum,act_sub,act_add,act_adj,spin_hop hz]

theorem spin_mode (hz : ‖z‖ = 1) (p : Site L) :
    act (spinGate (Site L) z) (bMode p) = z • bMode p := by
  have he (x : Site L) : act (spinGate (Site L) z) (ladder x false) =
      z • ladder x false := by simpa [wordPhase] using spin_word hz [(x,false)]
  simp only [bMode,transform,act_sum,act_smul,he,Finset.smul_sum,smul_smul,mul_comm z]

def shiftGate (x : Site L) := (transfer (Equiv.addLeft x))ᴴ

theorem shift_unit (x : Site L) : IsGate (shiftGate x) := (transfer_gate _).adj

theorem shift_gen (x : Site L) (t T μ : ℝ) :
    act (shiftGate x) (gen t T μ L) = gen t T μ L := by
  rw [act,shiftGate,gen,conjTranspose_conjTranspose,((comm_translate t μ L x).smul_right _).eq,
    Matrix.mul_assoc,(transfer_gate _).rev,mul_one]

theorem shift_mode (x p : Site L) :
    act (shiftGate x) (bMode p) = conj (tone p x) • bMode p := by
  have he (y : Site L) : act (shiftGate x) (ladder y false) = ladder (y+x) false := by
    have hw := (transfer_word (Equiv.addLeft x) [(y,false)]).eq
    simp only [wordOp_cons,wordOp_nil,relabel_cons,relabel_nil,mul_one,Equiv.coe_addLeft] at hw
    rw [act,shiftGate,conjTranspose_conjTranspose,hw,Matrix.mul_assoc,(transfer_gate _).rev,
      mul_one,add_comm]
  simp only [bMode,transform,act_sum,act_smul,he]
  exact transform_shift (fun y => ladder y false) p x

end CubicXY.Heat
