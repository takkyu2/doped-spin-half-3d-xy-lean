module

public import CubicXY.GrandCurve

/-! The two signed hopping directions can be varied independently. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {U : Op X}

omit [Fintype X] in
theorem even_herm (A : Op X) : (evenPart A).IsHermitian := by
  rw [IsHermitian,evenPart,conjTranspose_add,conjTranspose_conjTranspose,add_comm]

omit [Fintype X] in
theorem wave_herm (A : Op X) (x : ℝ) : (waveBond A x).IsHermitian := by
  rw [IsHermitian,waveBond,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,Complex.conj_ofReal,
    (even_herm A).eq,(oddPart_hermitian A).eq]

theorem wave_act (U A : Op X) (x : ℝ) :
    act U (waveBond A x) = waveBond (act U A) x := by
  simp only [waveBond,evenPart,oddPart,act_add,act_sub,act_smul,act_adj]

def waveSpeed (A : Op X) (a x : ℝ) :=
  (-sin (a*x)*a) • evenPart A + (cos (a*x)*a) • oddPart A

theorem wave_deriv (A : Op X) (a x : ℝ) :
    HasDerivAt (fun y => waveBond A (a*y)) (waveSpeed A a x) x := by
  have hd := (hasDerivAt_id' x).const_mul a
  simpa only [waveBond,waveSpeed,mul_one,Complex.coe_smul,neg_mul] using!
    (hd.cos.smul_const (evenPart A)).add (hd.sin.smul_const (oddPart A))

theorem wave_accel (A : Op X) (a : ℝ) :
    HasDerivAt (waveSpeed A a) (-(a^2 • evenPart A)) 0 := by
  have hd := (hasDerivAt_id' (0:ℝ)).const_mul a
  simpa only [waveSpeed,mul_zero,sin_zero,cos_zero,mul_one,one_mul,neg_mul,neg_zero,zero_mul,
    zero_smul,add_zero,neg_smul,sq] using!
    ((hd.sin.neg.mul_const a).smul_const (evenPart A)).add
      ((hd.cos.mul_const a).smul_const (oddPart A))

theorem two_arc (s : Levels H) (hh : H.IsHermitian) (hu : IsGate U)
    (ha : EntryPos (act U A)) (hb : EntryPos (act U B))
    (hr : EntryPos (act U (H-(evenPart A+evenPart B)) + (c:ℂ) • (1 : Op X)))
    (a b : ℝ) :
    action H none (a • oddPart A + b • oddPart B) (a • oddPart A + b • oddPart B) ≤
      (moment (law H) (a^2 • evenPart A + b^2 • evenPart B)).re := by
  let R := H-(evenPart A+evenPart B)
  let f x := R + (waveBond A (a*x) + waveBond B (b*x))
  let g x := waveSpeed A a x + waveSpeed B b x
  have hR : H = R + (evenPart A + evenPart B) := (sub_add_cancel _ _).symm
  refine Hessian_le (f:=f) (g:=g) s (fun x => ?_) (fun x => ?_) ?_ ?_ ?_ (fun x => ?_)
  · exact (hh.sub ((even_herm A).add (even_herm B))).add ((wave_herm _ _).add (wave_herm _ _))
  · exact ((wave_deriv A a x).add (wave_deriv B b x)).const_add R
  · rw [neg_add]
    exact (wave_accel _ _).add (wave_accel _ _)
  · simpa [f,waveBond] using hR.symm
  · simp [g,waveSpeed]
  apply thermal_majorant (c:=c) hu
  conv_rhs => rw [hR]
  unfold f
  rw [act_add,act_add,act_add U R,act_add U (evenPart A),
    wave_act,wave_act]
  have he (P : Op X) : act U (evenPart P) = evenPart (act U P) := by
    rw [evenPart,act_add,act_adj]; rfl
  rw [he,he,add_right_comm (act U R),add_right_comm (act U R) (evenPart _+_)]
  exact (under_self hr).add ((wave_under ha _).add (wave_under hb _))

end CubicXY.Heat
