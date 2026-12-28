module

public import CubicXY.OddKernel

/-! Positive frequency and odd moments of the physical current. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

namespace Levels

variable (s : Levels H) {J Y : Op X}

theorem measure {f : ℝ → ℝ} (hq : admissible X q) (hj : J.IsHermitian)
    (he : ∀ i j, s.mat Y j i = (f (s.delta T i j):ℂ) * s.mat J j i) :
    (moment (state H q) (J*Y)).re = s.average q T J f := by
  rw [(s.mixture hq).2.2.2,Complex.re_sum,average]
  refine sum_congr rfl fun i _ => ?_
  rw [real_mul_re,← s.mat_diag,s.mat_mul,Matrix.mul_apply,Complex.re_sum,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hu := s.line_adj J i j
  rw [hj.eq] at hu
  rw [he,hu,mul_left_comm,Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring

theorem nested_odd (hq : admissible X q) (h : A = -(T:ℂ) • H)
    (ha : A.IsHermitian) (hj : J.IsHermitian) {n : ℕ} (hn : Odd n) :
    (moment (state H q) (adOp J ((adOp A)^[n] J))).re =
      2*s.average q T J (fun x => x^n) := by
  let W := (adOp A)^[n] J
  have he : (moment (state H q) (J*W)).re = s.average q T J (fun x => x^n) :=
    s.measure hq hj (fun i j => by rw [Complex.ofReal_pow]; exact s.repeat_physical h J n i j)
  have hm : Rep (state H q) := ensemble_family (s.ensemble hq)
  have hh := hm.adj (W*J)
  have hw : Wᴴ = -W := by
    unfold W
    rw [iter_adjoint ha hj,hn.neg_one_pow,neg_one_smul]
  rw [conjTranspose_mul,hj.eq,hw,Matrix.mul_neg,← neg_one_smul ℂ,moment_smul,neg_one_mul] at hh
  have ht := congrArg Complex.re hh
  rw [Complex.neg_re,Complex.conj_re] at ht
  change (moment (state H q) (J*W-W*J)).re = _
  rw [moment_sub,Complex.sub_re]
  linarith

end Levels

theorem kubo_eq (hT : 0 < T) (hν : 0 < ν) (hq : admissible (Site L) q) (t μ : ℝ) (k : Axis) :
    hotKubo t T μ q k ν L =
      (contact t T μ L q k -
        2*(levels t T μ L).average q T (current t L k) (Lines.kernel ν)) / volume L := by
  let s := levels t T μ L
  let J := current t L k
  let Y := thermalFilter (hamiltonian t μ L) J ν
  have he : (moment (torusState t T μ L q) (J*Y)).re = s.average q T J (Lines.kernel ν) :=
    s.measure hq (current_hermitian _ _ _) (s.filtered (physical_gen hT t μ L) hν J)
  change _ = (contact t T μ L q k - 2 * s.average q T J (Lines.kernel ν))/volume L
  rw [← he,contact,torusState,moment_state,moment_state,restricted,mask_eq]
  simp only [hotKubo,hotWeight,J,Y,gen,Complex.sub_re,two_mul,Complex.add_re]

theorem kubo_static (hT : 0 < T) (ht : 0 ≤ t) (hν : 0 < ν)
    (hq : admissible (Site L) q) (μ : ℝ) (k : Axis) :
    helicity L (hotFree t T μ L q k) ≤ hotKubo t T μ q k ν L := by
  rw [kubo_eq hT hν hq,(static_response hT ht hq μ k).2.2]
  exact div_le_div_of_nonneg_right
    (sub_le_sub le_rfl ((levels t T μ L).static_le hT hν hq (current_hermitian _ _ _)
      (number_current _ _ _))) (volume_pos _).le

end CubicXY.Heat
