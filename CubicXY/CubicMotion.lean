module

public import CubicXY.FiniteProbe

/-! Cubic symmetry of the thermal spectral moments, also for single sectors. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

theorem moves_matrix {e : Equiv.Perm X} (h : MovesOp e A B) :
    transfer e * A = B * transfer e := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,transfer_action,transfer_action,h]

theorem move_moment {p : Equiv.Perm (Site L)} {d : Equiv.Perm Axis} {A B : Op (Site L)}
    (g : PreservesSteps p d) (h : MovesOp p A B) (q : Option ℕ) (t T μ : ℝ) :
    moment (torusState t T μ L q) B = moment (torusState t T μ L q) A := by
  have hc : Commute (transfer p) (restricted (gen t T μ L) q) :=
    (comm_mask _ _).mul_right (((show Commute (transfer p) (hamiltonian t μ L)
      from moves_matrix (g.ham t μ)).smul_right _).exp_right)
  rw [torusState,moment_state,moment_state,← gate_trace (transfer_gate p) (_ * B),
    (transfer_gate p).act_mul,(transfer_gate p).fixed hc.symm,act,Matrix.mul_assoc,
    ← moves_matrix h,← Matrix.mul_assoc (transfer p)ᴴ,show (transfer p)ᴴ * transfer p = 1 from transfer_gate _,
    one_mul]

theorem transfer_signal (hq : admissible (Site L) q) (t T μ : ℝ) (k : Axis) :
    signal (periodic (torusState t T μ L q)) k = G (periodic (torusState t T μ L q)) := by
  have h := move_moment (cubic_steps L k) ((cubic_steps L k).bond_eq 0 0) q t T μ
  rw [Equiv.swap_apply_left] at h
  have he := congrArg Complex.re h
  rw [(hom hq t T μ).bond_ev,(hom hq t T μ).bond_ev] at he
  exact he

theorem axis_probe (hq : admissible (Site L) q) (t T μ : ℝ) (k : Axis) (n : ℕ) :
    localMoment t k n (periodic (torusState t T μ L q)) =
    localMoment t 0 n (periodic (torusState t T μ L q)) := by
  have g := cubic_steps L k
  have h := g.flux t 0
  rw [Equiv.swap_apply_left] at h
  have hH := g.ham t 0
  have hn : MovesOp (exchangeAxes L k) ((adOp (hamiltonian t 0 L))^[n] (current t L 0))
      ((adOp (hamiltonian t 0 L))^[n] (current t L k)) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact (hH.mul ih).sub (ih.mul hH)
  have he := move_moment g ((h.mul hn).sub (hn.mul h)) q t T μ
  simp only [localMoment,Interaction.probe_eqm (hom hq t T μ),Interaction.field_total,
    Interaction.flux_total,fieldOp,Complex.ofReal_zero,zero_smul,sub_zero,adOp] at he ⊢
  rw [he]

end CubicXY.Heat
