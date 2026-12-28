module

public import CubicXY.ColorStrip
public import CubicXY.SpinPackets

/-! The right logarithmic derivative of a flow as an interval integral. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

def pushOp (H A : Op X) (s : ℝ) :=
  dexp (s • H) (s • A) * flow H (-s)

theorem flow_cancel (H : Op X) (s : ℝ) : flow H (-s) * flow H s = 1 := by
  rw [flow_join,neg_add_cancel,flow_zero]

theorem flow_cancel' (H : Op X) (s : ℝ) : flow H s * flow H (-s) = 1 := by
  rw [flow_join,add_neg_cancel,flow_zero]

theorem path_deriv {f : ℝ → Op X} (hf : HasDerivAt f A a) (s : ℝ) :
    HasDerivAt (fun x => flow (f x) s) (pushOp (f a) A s * flow (f a) s) a := by
  rw [pushOp,mul_assoc,flow_cancel,mul_one]
  exact deriv_exp (f:=fun x => s • f x) (hf.const_smul s)

@[simp] theorem push_zero (H A : Op X) : pushOp H A 0 = 0 := by
  simp [pushOp]

theorem push_join (H A : Op X) (a b : ℝ) :
    pushOp H A (a+b) = pushOp H A a + evolve H a (pushOp H A b) := by
  have hf : HasDerivAt (fun x : ℝ => H + x • A) A 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const A).const_add H
  have hg := (path_deriv hf a).mul (path_deriv hf b)
  simp only [Pi.mul_def,flow_join,zero_smul,add_zero] at hg
  have hh := path_deriv hf (a+b)
  simp only [zero_smul,add_zero] at hh
  have he := congrArg (fun U => U * flow H (-b) * flow H (-a)) (hh.unique hg)
  rw [← flow_join] at he
  simp only [add_mul,mul_assoc,flow_cancel',mul_one] at he
  simpa only [evolve,mul_assoc] using he

theorem push_at_zero (H A : Op X) : HasDerivAt (pushOp H A) A 0 := by
  have ha : DifferentiableAt ℝ (fun x : ℝ => dexp (x • H) A) 0 := by
    have hf := (NormedSpace.exp_analytic (𝕂:=ℝ) ((0:ℝ) • H)).fderiv.differentiableAt
    exact (hf.comp 0 ((hasDerivAt_id' (0:ℝ)).differentiableAt.smul_const H)).clm_apply
      (differentiableAt_const A)
  have he : dexp (0 : Op X) A = A := by
    rw [dexp_comm (Commute.zero_left _),NormedSpace.exp_zero,one_mul]
  have hb : HasDerivAt (fun x : ℝ => flow H (-x)) (-H) 0 := by
    simpa using! (show HasDerivAt (flow H) H (-0) by simpa using flow_diff H).scomp (0:ℝ)
      (hasDerivAt_id' (0:ℝ)).neg
  have hc : HasDerivAt (fun x : ℝ => x • dexp (x • H) A) A 0 := by
    simpa only [zero_smul,zero_add,he,one_smul] using!
      (hasDerivAt_id' (0:ℝ)).smul ha.hasDerivAt
  unfold pushOp
  simpa only [map_smul,neg_zero,zero_smul,
    flow_zero,mul_one,zero_mul,add_zero] using! hc.mul hb

theorem push_deriv (H A : Op X) (s : ℝ) :
    HasDerivAt (pushOp H A) (evolve H s A) s := by
  have he : (fun x => pushOp H A x) =
      fun x => pushOp H A s + flow H s * pushOp H A (x-s) * flow H (-s) := by
    funext x
    rw [← evolve,← push_join,add_sub_cancel]
  change HasDerivAt (fun x => pushOp H A x) _ _
  rw [he]
  have h : HasDerivAt (pushOp H A) A (s-s) := by rw [sub_self]; exact push_at_zero H A
  exact (((h.comp_sub_const s s).const_mul _).mul_const _).const_add _

@[fun_prop] theorem cont_flow {Y : Type} [TopologicalSpace Y] {f : Y → Op X}
    {g : Y → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => flow (f x) (g x)) := by
  have h : Continuous (NormedSpace.exp : Op X → Op X) :=
    continuous_iff_continuousAt.mpr fun x => (NormedSpace.exp_analytic (𝕂:=ℝ) x).continuousAt
  exact h.comp (hg.smul hf)

@[fun_prop] theorem cont_evolve {Y : Type} [TopologicalSpace Y] {f h : Y → Op X}
    {g : Y → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => evolve (f x) (g x) (h x)) :=
  ((cont_flow hf hg).mul hh).mul (cont_flow hf hg.neg)

theorem push_integral (H A : Op X) (s : ℝ) :
    (∫ x in (0:ℝ)..s, evolve H x A) = pushOp H A s := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=pushOp H A)
    (fun x _ => push_deriv H A x)
    ((show Continuous (fun x => evolve H x A) by fun_prop).intervalIntegrable _ _),
    push_zero,sub_zero]

end CubicXY.Heat
