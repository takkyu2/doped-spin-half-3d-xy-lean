module

public import CubicXY.Condensation

/-! Separating zero momentum from other exact singular modes on all boxes. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Grid

open Real Finset
variable {L : ℕ} {ψ : Wave (Site L)}

theorem corner_coord {z : Coord L} (h : indexDist z = 0) : z+z = 0 := by
  have hl := z.val_lt
  have hh : 2*z.val = 0 ∨ 2*z.val = L+4 := by
    unfold indexDist at h
    split_ifs at h <;> omega
  rw [← ZMod.natCast_zmod_val z,← Nat.cast_add,← two_mul]
  rcases hh with e|e
  · rw [e,Nat.cast_zero]
  rw [e]
  exact ZMod.natCast_self _

theorem tone_double {p : Site L} (hw : weightP p = 0) (x : Site L) :
    tone p (x+x) = 1 := by
  obtain ⟨hx,hy,hz⟩ := (weightP_zero p).mp hw
  have h : p+p = 0 := Prod.ext (corner_coord hx) (Prod.ext (corner_coord hy) (corner_coord hz))
  rw [tone_add,← add_tone,h,zero_tone]

theorem gamma_corner {p : Site L} (hw : weightP p = 0) (hp : p ≠ 0) : gamma p ≤ 1/3 := by
  rcases Nat.even_or_odd (L+4) with he|ho
  · rcases corners he hw with h|h|h
    · exact (hp h.1).elim
    · exact h.2.le
    · linarith
  exact ((weightP_pos ho hp).ne hw.symm).elim

def singular (ψ : Wave (Site L)) (p : Site L) := if weightP p=0 then occP ψ p else 0

def cornerCorr (ψ : Wave (Site L)) (d : Cell) := seriesBox (singular ψ) (project L d)

theorem singular_nonneg (ψ : Wave (Site L)) (p : Site L) : 0 ≤ singular ψ p := by
  unfold singular
  split
  · exact occ_nonneg _ _
  exact le_rfl

theorem origin_singular (ψ : Wave (Site L)) : singular ψ 0 = occP ψ 0 := by
  simp [singular,weightP,sinP]

theorem corner_split (hi : UniformWave ψ) (x d : Cell) :
    corr (inBox L ψ) 0 (d+(x+x)) - cornerCorr ψ d =
      seriesBox (background ψ) (project L (d+(x+x))) := by
  rw [← cBox_project,hi.occ_inv,cornerCorr,seriesBox,seriesBox,← mul_sub,
    ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  by_cases h : weightP p = 0
  · simp only [background,singular,ite_eq_left h,project_add,tone_add p (project L d),
      tone_double h, mul_one,Complex.ofReal_zero,mul_zero,sub_self]
  simp [singular,background,h]

theorem corner_zero (ψ : Wave (Site L)) :
    (cornerCorr ψ 0).re = (volume L)⁻¹ * ∑ p, singular ψ p := by
  simp [cornerCorr,seriesBox,Complex.re_sum]

theorem corner_step (ψ : Wave (Site L)) (k : Axis) :
    (cornerCorr ψ (step k)).re = (volume L)⁻¹ * ∑ p, cosP p k*singular ψ p := by
  simp [cornerCorr,seriesBox,cosP,Complex.re_sum]

theorem atom_upper (ψ : Wave (Site L)) : peakMass ψ ≤ (cornerCorr ψ 0).re := by
  rw [corner_zero,peakMass,div_eq_inv_mul,← origin_singular]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f:=singular ψ)
    (fun _ _ => singular_nonneg _ _) (mem_univ 0)) (inv_nonneg.mpr (volume_pos L).le)

theorem atom_lower (ψ : Wave (Site L)) :
    (cornerCorr ψ (step 0)).re + (cornerCorr ψ (step 1)).re +
      (cornerCorr ψ (step 2)).re - (cornerCorr ψ 0).re ≤ 2*peakMass ψ := by
  have hv (p : Site L) :
      cosP p 0*singular ψ p + cosP p 1*singular ψ p + cosP p 2*singular ψ p -
      singular ψ p ≤ if p=0 then 2*occP ψ 0 else 0 := by
    by_cases hp : p=0
    · subst p
      simp [origin_singular,cosP]
      linarith
    rw [ite_eq_right hp]
    by_cases h : weightP p = 0
    · have he := gamma_corner h hp
      unfold gamma at he
      linarith [mul_le_mul_of_nonneg_right he (singular_nonneg ψ p)]
    simp [singular,h]
  have hh := sum_le_sum (s:=univ) fun p _ => hv p
  rw [sum_ite_eq',ite_eq_left (mem_univ _),sum_sub_distrib,sum_add_distrib,sum_add_distrib] at hh
  rw [corner_step,corner_step,corner_step,corner_zero,peakMass,div_eq_inv_mul]
  linarith only [mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (volume_pos L).le)]

theorem modulus_peak (ψ : Wave (Site L)) (p : Site L) :
    occP (modulus ψ) p ≤ occP (modulus ψ) 0 := by
  unfold occP
  simp only [remove_quanta,quanta_sum,mass,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine sum_le_sum fun σ _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  refine sum_le_sum fun x _ => ?_
  rw [norm_mul,coeffP,coeffP,norm_mul,norm_tone,zero_tone,mul_one,mul_one,
    ladder_action_dec]
  split <;> simp [modulus,Complex.norm_real,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem ground_for_peak {t μ : ℝ} (ht : 0 < t) (hm : μ ≤ 0) (L : ℕ) :
    ∃ ψ m, Ground t μ L ψ ∧ HasCount m ψ ∧ rho (inBox L ψ) ≤ 1/2 ∧
      ∀ p, occP ψ p ≤ occP ψ 0 := by
  obtain ⟨ψ,m,hg,hn,hr⟩ := sector_ground_low ht hm L
  refine ⟨modulus ψ,m,hg.modulus ht,hn.modulus,?_,modulus_peak ψ⟩
  have he : rho (inBox L (modulus ψ)) = rho (inBox L ψ) :=
    number_modulus ψ (project L 0)
  exact he.trans_le hr

end CubicXY.Grid
