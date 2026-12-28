module

public import CubicXY.Slab

/-! First derivative with a central insertion and exact cancellation of the outer flows. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

def inserted (H A B D : Op X) (e x : ℝ) :=
  slab H A B e e x * D * slab H A B 0 e x

theorem insert_one (H A B : Op X) (e x : ℝ) :
    inserted H A B 1 e x = slab H A B e (2*e) x := by
  simp only [inserted,slab,sub_self,neg_zero,zero_sub,flow_zero,mul_one,one_mul]
  rw [← mul_assoc, mul_assoc (flow H (-e)),flow_join,show e+e=2*e by ring,show e-2*e=-e by ring]

theorem insert_deriv (H A B D : Op X) (e : ℝ) (v : Wave X) :
    HasDerivAt (fun x => (ev v (inserted H A B D e x)).re)
      (ev v (D * integrated H A (-e) e + adOp (integrated H A (-e) 0) D)).re 0 := by
  refine read_deriv v ?_
  have hh := ((slab_deriv H A B e e 0).mul_const D).mul (slab_deriv H A B 0 e 0)
  simp only [slab_zero,rate_zero,mul_one,one_mul,neg_zero,sub_zero,sub_self] at hh
  rw [← integrated_join H A (-e) 0 e,adOp,mul_add]
  convert hh using 1 <;> first | rfl | abel

theorem insert_second (H A B D : Op X) (e : ℝ) (v : Wave X) :
    ∃ r, Second (fun x => (ev v (inserted H A B D e x)).re) r := by
  let G x := slabRate H A B e e x * slab H A B e e x * D * slab H A B 0 e x +
    slab H A B e e x * D * (slabRate H A B 0 e x * slab H A B 0 e x)
  have hd (x) : HasDerivAt (inserted H A B D e) (G x) x :=
    ((slab_deriv H A B e e x).mul_const D).mul (slab_deriv H A B 0 e x)
  have hs (a) := (slab_deriv H A B a e 0).differentiableAt
  have hr (a) := (rate_deriv H A B a e).differentiableAt
  have hg : DifferentiableAt ℝ G 0 :=
    ((((hr e).mul (hs e)).mul_const D).mul (hs 0)).add
      (((hs e).mul_const D).mul ((hr 0).mul (hs 0)))
  exact ⟨_,_,fun x => read_deriv v (hd x),read_deriv v hg.hasDerivAt⟩

theorem insert_outside (hh : H.IsHermitian) (A B D : Op X) (e x : ℝ) (v : Wave X) :
    ev (flow H (1/4) *ᵥ v) (inserted H A B D e x) =
    ev v (flow H (1/4-e) * flow (arc H A B x) e * D *
      flow (arc H A B x) e * flow H (1/4-e)) := by
  simp only [inserted,slab,sub_self,zero_sub,flow_zero,neg_zero,mul_one,one_mul]
  rw [← br_ev,br_adj,flow_adj hh,mulVec_mulVec,mulVec_mulVec,br_ev]
  simp only [mul_assoc,flow_join,show -e+1/4=1/4-e by ring]
  rw [← mul_assoc,flow_join,← sub_eq_add_neg]

theorem ev_small (hv : mass v ≤ 1) (A : Op X) : |(ev v A).re| ≤ ‖A‖ :=
  (Complex.abs_re_le_norm _).trans ((ev_op A v).trans
    (mul_le_of_le_one_right (norm_nonneg _) hv))

theorem insert_mixed (hv : mass v ≤ 1) {D : Op X} (hd : D.IsHermitian)
    (H A B : Op X) (e : ℝ) :
    ∃ r, HasDerivAt (fun x => (ev v (inserted H A B D e x)).re) r 0 ∧
      |r - (br (D *ᵥ v) (integrated H A (-e) e *ᵥ v)).re| ≤ ‖adOp (integrated H A (-e) 0) D‖ := by
  refine ⟨_,insert_deriv _ _ _ _ _ _,?_⟩
  rw [ev_add,Complex.add_re,br_adj,hd.eq,mulVec_mulVec,br_ev,add_sub_cancel_left]
  exact ev_small hv _

theorem insert_main (hv : mass v ≤ 1) (hh : H.IsHermitian) (ha : A.IsHermitian)
    (hb : B.IsHermitian) (e : ℝ) :
    ∃ r, Second (fun x => (ev v (inserted H A B 1 e x)).re) r ∧
      |r - mass (integrated H A (-e) e *ᵥ v)| ≤ ‖residual H A B e‖ := by
  simp only [insert_one]
  refine ⟨_,slab_second _ _ _ _ _,?_⟩
  have he := ev_square v (integrated H A (-e) e)
  rw [(integrated_herm hh ha hb e).eq] at he
  rw [ev_add,he,Complex.add_re,Complex.ofReal_re,add_sub_cancel_right]
  exact ev_small hv _

end CubicXY.Heat
