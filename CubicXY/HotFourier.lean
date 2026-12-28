module

public import CubicXY.HotPairs

/-! Fourier inversion, the peak and the minority occupation in a Gibbs box. -/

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

theorem positive_moment (ha : 0 ≤ t/T) (hq : admissible (Site L) q) (μ : ℝ)
    {A : Op (Site L)} (he : EntryPos A) : 0 ≤ moment (torusState t T μ L q) A := by
  rw [torusState,moment_state,(levels _ _ _ _).real_trace]
  have h := (restricted_pos ha μ L q).mul he
  have ht := (levels t T μ L).positive q hq
  have hr : 0 ≤ (restricted (gen t T μ L) q * A).trace :=
    Finset.sum_nonneg fun i _ => h i i
  rw [Complex.nonneg_iff,Complex.div_ofReal_re,Complex.div_ofReal_im]
  rw [Complex.nonneg_iff] at hr
  exact ⟨div_nonneg hr.1 ht.le,by rw [← hr.2,zero_div]⟩

theorem positive_pair (ha : 0 ≤ t/T) (hq : admissible (Site L) q) (μ : ℝ) (x : Site L) :
    0 ≤ boxPair (torusState t T μ L q) x :=
  positive_moment ha hq μ ((ladder_pos _ _).mul (ladder_pos _ _))

theorem grand_signal (t T μ : ℝ) (L : ℕ) (k : Axis) :
    signal (gibbs t μ T⁻¹ L) k = G (gibbs t μ T⁻¹ L) := by
  simpa only [torus_full] using transfer_signal (admissible_all (Site L)) t T μ k

theorem transform_occupation (t T μ : ℝ) (u : Site L) :
    ∑ p, conj (tone p u) * (occupation t T μ p:ℂ) = ↑(volume L) * boxPair (grand t T μ L) u := by
  have hi := homogeneous_grand t T μ L
  have he := congrArg (moment (grand t T μ L)) (hop_mode u)
  simp only [moment_sum,moment_smul,hi.pair,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at he
  simpa only [grand,strength_cplx (gen_herm t T μ L),occupation,volume,Complex.ofReal_natCast] using he

theorem sum_occupation (t T μ : ℝ) (L : ℕ) :
    ∑ p : Site L, occupation t T μ p = volume L * rho (gibbs t μ T⁻¹ L) := by
  have he := congrArg Complex.re (transform_occupation t T μ (0 : Site L))
  rw [Complex.re_sum,real_mul_re,← project_zero L,(homogeneous_grand _ _ _ _).project] at he
  simpa [rho,corr,grand_periodic] using he

theorem sum_axis (t T μ : ℝ) (L : ℕ) (k : Axis) :
    ∑ p : Site L, cosP p k * occupation t T μ p = volume L * G (gibbs t μ T⁻¹ L) := by
  have he := congrArg Complex.re (transform_occupation t T μ (project L (step k)))
  rw [Complex.re_sum,real_mul_re,(homogeneous_grand _ _ _ _).project,grand_periodic] at he
  rw [← grand_signal t T μ L k]
  simpa [cosP,signal] using he

theorem sum_band (t T μ : ℝ) (L : ℕ) :
    ∑ p : Site L, gamma p * occupation t T μ p = volume L * G (gibbs t μ T⁻¹ L) := by
  simp only [gamma,div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib,sum_axis]
  ring

theorem inv_occupation (t T μ : ℝ) (u : Site L) :
    boxPair (grand t T μ L) u = seriesBox (occupation t T μ) u := by
  rw [seriesBox,transform_occupation,inv_mul_cancel_left₀ (volume_ne _)]

theorem sum_series (f : Site L → ℝ) (p : Site L) :
    ∑ x, tone p x * seriesBox f x = f p := by
  simp only [seriesBox,Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (q : Site L) :
      ∑ x, tone p x * ((volume L:ℂ)⁻¹ * (conj (tone q x) * (f q:ℂ))) =
        (volume L:ℂ)⁻¹ * (∑ x, conj (tone q x)*tone p x) * (f q:ℂ) := by
    simp only [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp [he,sum_conj_tone,ite_mul,mul_ite,volume_ne L]

theorem finite_max (ha : 0 ≤ t/T) (μ : ℝ) (p : Site L) :
    occupation t T μ p ≤ occupation t T μ (0 : Site L) := by
  have he (r : Site L) := congrArg Complex.re (sum_series (occupation t T μ) r)
  simp only [Complex.re_sum,← inv_occupation,Complex.ofReal_re] at he
  rw [← he p,← he 0]
  refine sum_le_sum fun x _ => ?_
  have h := positive_pair ha (admissible_all (Site L)) μ x
  rw [torusState,state_all,Complex.nonneg_iff] at h
  change 0 ≤ (boxPair (grand t T μ L) x).re ∧ 0 = (boxPair (grand t T μ L) x).im at h
  rw [zero_tone,one_mul,Complex.mul_re,← h.2,mul_zero,sub_zero]
  exact mul_le_of_le_one_left h.1 ((Complex.re_le_norm _).trans_eq (norm_tone p x))

def smallMode (t T μ : ℝ) (p : Site L) :=
  min (occupation t T μ p) (strength (gen t T μ L) (bMode p)ᴴ)

theorem small_nn (t T μ : ℝ) (p : Site L) : 0 ≤ smallMode t T μ p :=
  le_min (occ_nn _ _ _ _) (strength_nn (gen_herm _ _ _ _) _)

theorem small_shift (t T μ : ℝ) (p : Site L) :
    smallMode t T μ p = occupation t T μ p + min 0 (1 - 2*rho (gibbs t μ T⁻¹ L)) := by
  rw [smallMode,occ_vac,← min_add_add_left]
  simp

theorem small_max (ha : 0 ≤ t/T) (μ : ℝ) (p : Site L) :
    smallMode t T μ p ≤ smallMode t T μ (0 : Site L) := by
  rw [small_shift,small_shift]
  exact add_le_add_left (finite_max ha μ p) _

end CubicXY.Heat
