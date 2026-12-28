module

public import CubicXY.MirrorMode

/-! Exact Fourier resolution of the colour current and centre-averaged quadratic forms. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

def weightedLinks (f : Site L → ℝ) := ∑ p, (f p:ℂ) • linkP p

def flowWeight (t T : ℝ) (k : Axis) (a : ℝ) (p : Site L) :=
  2*(t/T)*(sinP p k * cos a - cosP p k * sin a)

theorem odd_swap (t T : ℝ) (L : ℕ) (k : Axis) :
    oddPart (swapHop t T L k) = auxiliary (t/T) L k := by
  simp only [oddPart,swapHop,rake,conjTranspose_sum,conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,← sum_sub_distrib,← smul_sub,Finset.smul_sum,
    smul_smul,auxiliary]

theorem even_swap (t T : ℝ) (L : ℕ) (k : Axis) :
    evenPart (swapHop t T L k) = ∑ p : Site L, ((2*(t/T)*cosP p k:ℝ):ℂ) • linkP p := by
  rw [evenPart,swapHop,rake,← Finset.smul_sum,← linkP_sum,conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,conjTranspose_sum]
  simp only [Finset.smul_sum,← sum_add_distrib,conjTranspose_smul,Complex.star_def,
    starRingEnd_self_apply,link_hermitian,smul_smul,← add_smul]
  refine sum_congr rfl fun p _ => ?_
  congr 1
  apply Complex.ext <;> simp [cosP]
  ring

theorem current_weight (t T : ℝ) (L : ℕ) (k : Axis) (a : ℝ) :
    colorCurrent t T L k a = weightedLinks (L:=L) (flowWeight t T k a) := by
  rw [colorCurrent,speed,odd_swap,auxiliary_eq,even_swap,← Complex.coe_smul,← Complex.coe_smul (sin a)]
  simp only [weightedLinks,Finset.smul_sum,← sum_sub_distrib,smul_smul,← sub_smul,flowWeight]
  refine sum_congr rfl fun p _ => ?_
  congr 1
  push_cast
  ring

theorem mean_weight (L : ℕ) :
    tagMean L = weightedLinks (L:=L) (fun _ => (volume L)⁻¹) := by
  have he : ∑ x : Site L, crossover x x = ∑ p : Site L, linkP p := by
    simpa using (linkP_sum (0:Site L)).symm
  rw [tagMean,he,← Complex.coe_smul,Finset.smul_sum,weightedLinks]

def centreMean (f : Site L → ℝ) := (volume L)⁻¹ * ∑ z, f z

theorem centre_mono {f g : Site L → ℝ} (h : ∀ z, f z ≤ g z) :
    centreMean f ≤ centreMean g := mul_le_mul_of_nonneg_left (sum_le_sum (fun z _ => h z))
      (inv_pos.mpr (volume_pos L)).le

@[simp] theorem centre_const (L : ℕ) (b : ℝ) : centreMean (L:=L) (fun _ => b) = b := by
  rw [centreMean,sum_const,card_univ,nsmul_eq_mul,
    show (Fintype.card (Site L):ℝ) = volume L from rfl,inv_mul_cancel_left₀ (volume_pos L).ne']

theorem centre_scale (c : ℝ) (f : Site L → ℝ) :
    centreMean (fun z => c*f z) = c*centreMean f := by
  rw [centreMean,centreMean,← Finset.mul_sum,mul_left_comm]

theorem centre_add (f g : Site L → ℝ) :
    centreMean (fun z => f z + g z) = centreMean f + centreMean g := by
  rw [centreMean,centreMean,centreMean,sum_add_distrib,mul_add]

section
variable {H U : Op (Site L)}
def ray (H U : Op (Site L)) (f : Site L → ℝ) (s : ℝ) (z : Site L) :=
  evolve (lift2 H) s (weightedLinks f) *ᵥ bend (inversion z) U

theorem ray_sum (hh : H.IsHermitian) (hu : U.IsHermitian) (f : Site L → ℝ) (s : ℝ)
    (z : Site L) (hm : reverseOp (inversion z) H = H) :
    ray H U f s z = ∑ p, (f p:ℂ) • bend (inversion z) (reflectedMode p z (rising H U p s)) := by
  simp only [ray,weightedLinks,evolve_sum,evolve_smul,Matrix.sum_mulVec,Matrix.smul_mulVec,
    mode_wave hh hu _ _ hm]

theorem centre_gram (hh : H.IsHermitian) (hu : U.IsHermitian)
    (hc : Commute (numOp _) H) (hd : Commute (numOp _) U)
    (hm : ∀ z, reverseOp (inversion z) H = H) (f g : Site L → ℝ) (a b : ℝ) :
    centreMean (fun z => (br (ray H U f a z) (ray H U g b z)).re) =
      2 * ∑ p, f p * g p * hsPair (rising H U p a) (rising H U p b) := by
  have eq (A B : Op (Site L)) : (Aᴴ * B).trace.re = hsPair A B := rfl
  simp only [centreMean,ray_sum hh hu _ _ _ (hm _),sum_br,br_sum,smul_br,br_smul,
    Complex.conj_ofReal,bend_br,Complex.re_sum,real_mul_re,eq]
  rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp_rw [← Finset.mul_sum,centre_orthogonal _ _ (rising_charge hc hd _ _) (rising_charge hc hd _ _)]
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  have := volume_pos L
  field_simp

end

end CubicXY.Heat
