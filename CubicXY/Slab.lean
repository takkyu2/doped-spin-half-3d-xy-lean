module

public import CubicXY.DuhamelSecond

/-! A centred interval of colour rotation and the two derivatives of its propagator. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

def slab (H A B : Op X) (e s x : ℝ) :=
  flow H (-e) * flow (arc H A B x) s * flow H (e-s)

def slabRate (H A B : Op X) (e s x : ℝ) :=
  evolve H (-e) (pushOp (arc H A B x) (speed A B x) s)

def integrated (H A : Op X) (a b : ℝ) := ∫ s in a..b, evolve H s A

def residual (H A B : Op X) (e : ℝ) :=
  evolve H (-e) (∫ s in (0:ℝ)..2*e, forceOp H A (-B) s)

def moving (H : Op X) (s : ℝ) : EndOp X := (rightOp (flow H (-s))).comp (leftOp (flow H s))

@[simp] theorem moving_apply (H A : Op X) (s : ℝ) : moving H s A = evolve H s A := rfl

theorem integrated_join (H A : Op X) (a b c : ℝ) :
    integrated H A a b + integrated H A b c = integrated H A a c := by
  have hc : Continuous (fun s => evolve H s A) := by fun_prop
  exact intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)

theorem moved_push (H A : Op X) (s e : ℝ) :
    evolve H (-e) (pushOp H A s) = integrated H A (-e) (s-e) := by
  have hc : Continuous (fun s => evolve H s A) := by fun_prop
  rw [← moving_apply,← push_integral,
    ← (moving H (-e)).intervalIntegral_comp_comm (hc.intervalIntegrable 0 s)]
  simp only [moving_apply,evolve_twice,add_comm (-e),← sub_eq_add_neg]
  rw [intervalIntegral.integral_comp_sub_right (fun x => evolve H x A),zero_sub]
  rfl

@[simp] theorem slab_zero (H A B : Op X) (e s : ℝ) : slab H A B e s 0 = 1 := by
  rw [slab,arc_zero,flow_join,flow_join,show -e+s+(e-s) = 0 by ring,flow_zero]

@[simp] theorem rate_zero (H A B : Op X) (e s : ℝ) :
    slabRate H A B e s 0 = integrated H A (-e) (s-e) := by
  rw [slabRate,arc_zero,speed_zero,moved_push]

theorem slab_deriv (H A B : Op X) (e s x : ℝ) :
    HasDerivAt (slab H A B e s) (slabRate H A B e s x * slab H A B e s x) x := by
  have he : slabRate H A B e s x * slab H A B e s x =
      flow H (-e) * (pushOp (arc H A B x) (speed A B x) s * flow (arc H A B x) s) *
        flow H (e-s) := by
    simp only [slabRate,evolve,slab,neg_neg,mul_assoc]
    rw [← mul_assoc (flow H e),flow_cancel',one_mul]
  rw [he]
  exact ((path_deriv (arc_deriv H A B x) s).const_mul _).mul_const _

theorem rate_deriv (H A B : Op X) (e s : ℝ) :
    HasDerivAt (slabRate H A B e s) (evolve H (-e) (∫ r in (0:ℝ)..s, forceOp H A (-B) r)) 0 :=
  ((force_arc H A B s).const_mul _).mul_const _

theorem integrated_herm (hh : H.IsHermitian) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (e : ℝ) : (integrated H A (-e) e).IsHermitian := by
  have h (x) : (arc H A B x).IsHermitian := by
    simp only [arc,IsHermitian,conjTranspose_add,conjTranspose_smul,star_trivial,
      hh.eq,ha.eq,hb.eq]
  have he : (fun x => star (slab H A B e (2*e) x)) = slab H A B e (2*e) := by
    funext x
    rw [Matrix.star_eq_conjTranspose,slab,conjTranspose_mul,conjTranspose_mul,
      flow_adj hh,flow_adj hh,flow_adj (h x),show e-2*e = -e by ring,mul_assoc]
  have hd := slab_deriv H A B e (2*e) 0
  rw [slab_zero,mul_one,rate_zero,show 2*e-e=e by ring] at hd
  have ht := hd.star
  rw [he] at ht
  exact ht.unique hd

def reading (v : Wave X) : Op X →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun A => (ev v A).re
    map_add' := by simp [ev_add]
    map_smul' := by simp [← Complex.coe_smul,ev_smul]
  } : Op X →ₗ[ℝ] ℝ)

theorem read_deriv {f : ℝ → Op X} (hv : Wave X) (hf : HasDerivAt f A a) :
    HasDerivAt (fun x => (ev hv (f x)).re) (ev hv A).re a :=
  (reading hv).hasFDerivAt.comp_hasDerivAt a hf

theorem slab_second (H A B : Op X) (e : ℝ) (v : Wave X) :
    Second (fun x => (ev v (slab H A B e (2*e) x)).re)
      (ev v (residual H A B e + integrated H A (-e) e * integrated H A (-e) e)).re := by
  refine ⟨_,fun x => read_deriv v (slab_deriv H A B e (2*e) x),read_deriv v ?_⟩
  simpa only [slab_zero,rate_zero,mul_one,show 2*e-e = e by ring] using!
    (rate_deriv H A B e (2*e)).mul (slab_deriv H A B e (2*e) 0)

end CubicXY.Heat
