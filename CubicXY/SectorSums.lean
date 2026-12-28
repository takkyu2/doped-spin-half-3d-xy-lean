module

public import CubicXY.Ratios

/-! Grand-canonical partition function as the sum of individual sectors. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {n : ℕ}

def counts (X : Type) [Fintype X] := Finset.range (Fintype.card X + 1)

theorem counts_iff : n ∈ counts X ↔ n ≤ Fintype.card X := by simp [counts]

theorem mask_sum (X : Type) [Fintype X] : ∑ n ∈ counts X, mask X (some n) = 1 := by
  ext i j : 1
  rw [Matrix.sum_apply,Matrix.one_apply]
  by_cases h : i = j
  · subst j
    have he : (occupied i).card ∈ counts X := counts_iff.mpr (card_le_univ _)
    simp [mask,count_card,he]
  · simp [mask,h]

theorem Z_sum (H : Op X) : ∑ n ∈ counts X, Z H (some n) = part H := by
  simp only [Z,restricted,← Complex.re_sum,← Matrix.trace_sum,← Finset.sum_mul,mask_sum,
    Matrix.one_mul,part]

theorem mask_exp (a : ℝ) (n : ℕ) :
    mask X (some n) * NormedSpace.exp ((a:ℂ) • numOp X) =
      (exp (a*n):ℂ) • mask X (some n) := by
  rw [num_diag,← diagonal_smul,Matrix.exp_diagonal,mask,diagonal_mul_diagonal,
    ← diagonal_smul]
  congr 1
  funext i
  rw [Pi.coe_exp,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  split
  · rename_i h
    simp [h,Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]
  · simp

theorem restricted_bias (hc : Commute (numOp X) H) (a : ℝ) (n : ℕ) :
    restricted (bias H a) (some n) = (exp (a*n):ℂ) • restricted H (some n) := by
  rw [restricted,bias,add_comm,Matrix.exp_add_of_commute _ _ (hc.smul_left _),
    ← mul_assoc,mask_exp,Matrix.smul_mul,restricted]

theorem Z_bias (hc : Commute (numOp X) H) (a : ℝ) (n : ℕ) :
    Z (bias H a) (some n) = exp (a*n) * Z H (some n) := by
  rw [Z,Z,restricted_bias hc,trace_smul,smul_eq_mul,real_mul_re]

theorem state_bias (hc : Commute (numOp X) H) (a : ℝ) (n : ℕ) :
    state (bias H a) (some n) = state H (some n) := by
  funext w
  rw [state,state,restricted_bias hc,Matrix.smul_mul,trace_smul,trace_smul,smul_eq_mul,
    smul_eq_mul,mul_div_mul_left _ _ (by exact_mod_cast (exp_pos _).ne')]

variable {t T μ : ℝ} {L : ℕ}

theorem fixed_field (t T μ : ℝ) (L n : ℕ) :
    torusState t T μ L (some n) = torusState t T 0 L (some n) := by
  rw [torusState,gen_bias,state_bias (gen_comm _ _ _ _)]
  rfl

def sectorValue (t T μ : ℝ) (L n : ℕ) := T * sectorLog t T L n / volume L + μ * countAt L n

theorem sectorValue_eq (hT : 0 < T) (t μ : ℝ) (hn : n ≤ Fintype.card (Site L)) :
    sectorValue t T μ L n = T * log (Z (gen t T μ L) (some n)) / volume L := by
  rw [sectorValue,sectorLog,countAt,gen_bias t T μ,Z_bias (gen_comm _ _ _ _),
    log_mul (exp_pos _).ne' ((levels _ _ _ _).positive _ (admissible_num hn)).ne',log_exp]
  have hv := volume_pos L
  field_simp
  ring

theorem Z_pos (t T μ : ℝ) (hn : n ≤ Fintype.card (Site L)) :
    0 < Z (gen t T μ L) (some n) := (levels _ _ _ _).positive _ (admissible_num hn)

theorem sectorValue_le (hT : 0 < T) (t μ : ℝ) (hn : n ≤ Fintype.card (Site L)) :
    sectorValue t T μ L n ≤ hotBox t T μ L := by
  rw [sectorValue_eq hT _ _ hn]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (log_le_log (Z_pos _ _ _ hn) ?_) hT.le) (volume_pos _).le
  change _ ≤ part (gen t T μ L)
  rw [← Z_sum]
  exact single_le_sum (f := fun j => Z (gen t T μ L) (some j))
    (fun j hj => (Z_pos _ _ _ (counts_iff.mp hj)).le) (counts_iff.mpr hn)

theorem value_fixed (hT : 0 < T) (t μ : ℝ) (hn : n ≤ Fintype.card (Site L)) :
    sectorValue t T μ L n ≤ value t T μ (torusState t T 0 L (some n)) := by
  rw [sectorValue_eq hT _ _ hn,← fixed_field t T μ]
  have hp := hom (admissible_num hn) t T μ
  have hv := gen_value (ensemble_family hp.1) hT t μ
  rw [hp.total_eq] at hv
  have hh := mul_le_mul_of_nonneg_left ((levels t T μ L).trial (admissible_num hn)) hT.le
  apply (div_le_iff₀ (volume_pos _)).mpr
  rw [value,sub_mul,mul_assoc T (_ / _),div_mul_cancel₀ _ (volume_pos _).ne']
  unfold torusState at *
  linarith

end CubicXY.Heat
