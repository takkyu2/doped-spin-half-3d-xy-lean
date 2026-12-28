module

public import CubicXY.PairFace
public import CubicXY.SectorSigns

/-! A mobile letter at low positive temperature from a half-filled trial. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {t T μ : ℝ} {L k : ℕ} {ω η : State} {m : Table (Site L)}

variable {r p q : Table Layers}

theorem pressure_product (hT : 0 < T) (t μ : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    6*t*u*(1-u) + μ*u ≤ hotPressure t T μ := by
  obtain ⟨ω,hw⟩ := ti_exists t μ
  have he := variational hT t μ hw.1
  unfold score at he
  linarith [pressure_trial t μ hu,hw.pressure,mul_nonneg hT.le (s_nonneg hw.1)]

theorem filled_once (h : Stationary layers r) (he : ∀ i, Blank i → chance r i ≤ 0) :
    (∑ b, rho (marginal r b)) = 1 := by
  let f := CubicXY.single (0 : Cell)
  have hg := face_ensemble h.1 f
  have hm : Rep (face r f) := ensemble_family hg
  have hn : valN (CubicXY.law (face r f)) = 1 := by
    rw [← law_sum hg,valN]
    refine sum_congr rfl fun a _ => ?_
    by_cases hb : Blank (a ())
    · have hz : CubicXY.law (face r f) a = 0 := le_antisymm
        ((pattern_le h f a ()).trans (he _ hb)) (law_nonneg hm a)
      rw [hz,mul_zero]
    · have ha : totalN a = 1 := by
        simp only [totalN,Fintype.sum_unique]
        change tileN (a ()) = 1
        cases hx : a () <;> simp [hx,Blank,tileN] at hb ⊢
      rw [ha,Int.cast_one,one_mul]
  rw [← number_value hm,Fintype.sum_unique,← layer_conduct] at hn
  have hp : physical (face r f) = pull (both f) r := physical_folded (h.1.rep _)
  rw [hp] at hn
  exact hn

theorem Paired.blank (h : Paired t T μ r) (hT : 0 < T) (ht : T ≤ t) :
    ∃ i, Blank i ∧ 0 < chance r i := by
  by_contra! he
  have hz {a : Row Bool} (f : Bool ↪ Cell) (ha : Mobile a) : CubicXY.law (face r f) a = 0 := by
    obtain ⟨x,hx⟩ := ha
    exact le_antisymm ((pattern_le h.1 f a x).trans (he (a x) hx))
      (law_nonneg (ensemble_family (face_ensemble h.1.1 f)) a)
  have hs (f : Bool ↪ Cell) (v : Move) :
      (localAmp r f (headPair v) (tailPair v)).re = 0 := by
    have hb := panel_bound (ensemble_family (face_ensemble h.1.1 f)) (headPair v) (tailPair v)
    rcases move_mobile v with hh | hh <;> simp [hz f hh] at hb <;> simp [localAmp,hb]
  have hh (a : Axis) : ∑ b, (corr (marginal r b) 0 (step a)).re = 0 :=
    (kinetic_moves h.1.1 (pairEmb (step_ne a))).trans (Finset.sum_eq_zero fun v _ => hs _ v)
  have hn := filled_once h.1 he
  have hk : (∑ a, (corr (marginal r false) 0 (step a)).re) +
      (∑ a, (corr (marginal r true) 0 (step a)).re) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine sum_eq_zero fun a _ => ?_
    simpa [Fintype.sum_bool,add_comm] using hh a
  have en : pairEnergy t μ r = -μ := by
    rw [pairEnergy,densityEnergy,densityEnergy]
    rw [Fintype.sum_bool] at hn
    linear_combination -2*t * hk - μ * hn
  have hs : twoS r ≤ 2 := by
    have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [two_upper h.1,s_bound (h.1.marginal false),s_bound (h.1.marginal true)]
  have hp := pressure_product hT t μ (u := 1/2) (by constructor <;> norm_num)
  linarith [h.2,mul_le_mul_of_nonneg_left hs hT.le]

end CubicXY.Heat
