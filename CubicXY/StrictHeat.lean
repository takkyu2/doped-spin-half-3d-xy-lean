module

public import CubicXY.Unmarked

/-! Strict increase of equilibrium densities by a uniform midpoint gap. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {t T μ : ℝ} {L k : ℕ} {ω η : State} {m : Table (Site L)}

open Real

variable {ν a b : ℝ}

theorem no_touch (ha : 0 ≤ t/T) (x : Site L) (u : ℝ) :
    exp (-(16*(t/T))) * part (bias (gen t T 0 L) u) ≤
      tilt (NormedSpace.exp (spared (t/T) x)) u := by
  rw [tilt_eq (spared_comm _ _),← log_le_log_iff
    (mul_pos (exp_pos _) (part_pos (bias_herm (gen_herm _ _ _ _) _)))
    (part_pos (bias_herm (spared_herm _ _) _)),log_mul (exp_pos _).ne'
      (part_pos (bias_herm (gen_herm _ _ _ _) _)).ne',log_exp]
  linarith [cut_log ha x u]

theorem strict_log (ha : 0 ≤ t/T) (hne : a ≠ b) (L : ℕ) :
    (gapCoin a b * exp (-(16*(t/T)))) * volume L ≤
      log (part (bias (gen t T 0 L) a)) + log (part (bias (gen t T 0 L) b)) -
      2 * log (part (bias (gen t T 0 L) ((a+b)/2))) := by
  refine benefit_log (gen_herm _ _ _ _) ((number_hamiltonian _ _ _).smul_right _) _ _ _
    fun c d => ?_
  have h := untouched (term (t/T) (L := L)) misses (term_pos ha) (term_free _)
    univ univ [] (by simp [Positive]) (by simp) a b c d
  simp only [term_total,marked,chain,flow,one_smul] at h
  refine le_trans ?_ h
  have hz := sum_le_sum (s := univ) fun x _ => no_touch ha (L := L) x ((a+b)/2)
  rw [Finset.sum_const,card_univ,nsmul_eq_mul] at hz
  exact le_trans (le_of_eq (by unfold volume; ring))
    (mul_le_mul_of_nonneg_left hz (gap_pos hne).le)

theorem strict_box (ht : 0 ≤ t) (hT : 0 < T) (hne : μ ≠ ν) (L : ℕ) :
    T * (gapCoin (μ/T) (ν/T) * exp (-(16*(t/T)))) ≤
      hotBox t T μ L + hotBox t T ν L - 2 * hotBox t T ((μ+ν)/2) L := by
  have hd : μ/T ≠ ν/T := fun he => hne ((div_left_inj₀ hT.ne').mp he)
  have he := strict_log (div_nonneg ht hT.le) hd L
  rw [← gen_bias,← gen_bias,show (μ/T+ν/T)/2 = (μ+ν)/2/T by ring,← gen_bias] at he
  change _ ≤ T * log (part (gen t T μ L)) / volume L + T * log (part (gen t T ν L)) / volume L -
    2 * (T * log (part (gen t T ((μ+ν)/2) L)) / volume L)
  rw [← add_div,← mul_div_assoc (2:ℝ),← sub_div,le_div_iff₀ (volume_pos L)]
  linarith [mul_le_mul_of_nonneg_left he hT.le]

theorem pressure_gap (ht : 0 ≤ t) (hT : 0 < T) (hne : μ ≠ ν) :
    2 * hotPressure t T ((μ+ν)/2) < hotPressure t T μ + hotPressure t T ν := by
  have hd : μ/T ≠ ν/T := fun he => hne ((div_left_inj₀ hT.ne').mp he)
  have h := ge_of_tendsto (((hot_limit hT t μ).add (hot_limit hT t ν)).sub
    ((hot_limit hT t ((μ+ν)/2)).const_mul 2)) (.of_forall (strict_box ht hT hne))
  exact sub_pos.mp ((mul_pos hT (mul_pos (gap_pos hd) (exp_pos _))).trans_le h)

theorem Equilibrium.support (h : Equilibrium t T μ ω) (hT : 0 < T) (ν : ℝ) :
    hotPressure t T μ + (ν-μ)*rho ω ≤ hotPressure t T ν := by
  rw [h.pressure hT]
  refine le_trans ?_ (variational hT _ _ h.1)
  unfold score
  rw [energy_at t μ ν]
  exact le_of_eq (by ring)

theorem strict_density (ht : 0 ≤ t) (hT : 0 < T) (h : Equilibrium t T μ ω)
    (k : Equilibrium t T ν η) (hlt : μ < ν) : rho ω < rho η := by
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hlt).le
  linarith [pressure_gap ht hT hlt.ne,h.support hT ((μ+ν)/2),k.support hT ((μ+ν)/2)]

end CubicXY.Heat
