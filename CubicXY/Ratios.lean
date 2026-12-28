module

public import CubicXY.JumpCost

/-! Adjacent projected traces, uniformly in the volume at interior filling. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {t T μ : ℝ} {L k : ℕ} {ω η : State} {m : Table (Site L)}

open Real

variable {δ : ℝ} {p q n : ℕ}

def countAt (L n : ℕ) : ℝ := n / volume L
def sectorLog (t T : ℝ) (L n : ℕ) := log (Z (gen t T 0 L) (some n))

def ratioCost (t T δ : ℝ) := (1+32*(t/T))/δ

theorem flip_mass (h : Homogeneous m) (x : Site L) (k : Bool) :
    (moment m ((ladder x k)ᴴ * ladder x k)).re =
      if k then 1 - rho (periodic m) else rho (periodic m) := by
  cases k
  · rw [ladder_adj,Bool.not_false,← hop,h.number]; rfl
  · have hr : Rep m := ensemble_family h.1
    have he : moment m 1 = 1 := by rw [← wordOp_nil,hr.word,ensemble_empty h.1]
    rw [ladder_adj,Bool.not_true,eq_sub_of_add_eq (anti_commute x),moment_sub,he,
      Complex.sub_re,Complex.one_re,h.number]
    rfl

theorem send_adjacent (ha : 0 ≤ t/T) (hd : 0 < δ)
    (hp : p ≤ Fintype.card (Site L)) (hq : q ≤ Fintype.card (Site L)) (k : Bool)
    (hn : (q:ℤ)-p = if k then 1 else -1)
    (hl : δ ≤ if k then 1-countAt L p else countAt L p) :
    sectorLog t T L p ≤ ratioCost t T δ + sectorLog t T L q := by
  let s := levels t T 0 L
  let x : Site L := 0
  have hs : s.sends (ladder x k) (some p) (some q) := by
    intro i j hi hij
    have he := s.entry_charge x k j i hij
    simp [accepts] at hi ⊢
    omega
  refine s.send_log hs (admissible_num hp) (admissible_num hq) (fun v => ?_) ?_
  · rw [ladder_adj]; exact ladder_contracts _ _ _
  have hm := hom (admissible_num hp) t T 0
  have hj := jump_cost ha hm.1 x k
  change 1 ≤ (1+ratioCost t T δ) * (moment (torusState t T 0 L (some p))
    ((ladder x k)ᴴ * ladder x k)).re + _
  rw [flip_mass hm,density_fixed t T 0 hp]
  have he : ratioCost t T δ * δ = 1+32*(t/T) := div_mul_cancel₀ _ hd.ne'
  have hb := mul_le_mul_of_nonneg_left hl (by unfold ratioCost; positivity : 0 ≤ 1+ratioCost t T δ)
  unfold countAt at hb
  unfold torusState at hj
  linarith

theorem adjacent (ha : 0 ≤ t/T) (hd : 0 < δ)
    (hu : n+1 ≤ Fintype.card (Site L)) (hl : δ ≤ countAt L n)
    (hh : countAt L (n+1) ≤ 1-δ) :
    |sectorLog t T L (n+1) - sectorLog t T L n| ≤ ratioCost t T δ := by
  have hv : countAt L n ≤ countAt L (n+1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (volume_pos _).le
  have he := send_adjacent ha hd (Nat.le_of_succ_le hu) hu true (by simp)
    (by simp; linarith)
  have hf := send_adjacent ha hd hu (Nat.le_of_succ_le hu) false (by simp)
    (by simp; linarith)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem ratios_ordered (ha : 0 ≤ t/T) (hd : 0 < δ) (hpq : p ≤ q)
    (hu : q ≤ Fintype.card (Site L)) (hl : δ ≤ countAt L p) (hh : countAt L q ≤ 1-δ) :
    |sectorLog t T L q - sectorLog t T L p| ≤ ratioCost t T δ * ((q:ℝ)-p) := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q he ih =>
    have hv : countAt L p ≤ countAt L q :=
      div_le_div_of_nonneg_right (by exact_mod_cast he) (volume_pos _).le
    have hw : countAt L q ≤ countAt L (q+1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ q) (volume_pos _).le
    have h₁ := ih (Nat.le_of_succ_le hu) (hw.trans hh)
    have h₂ := adjacent ha hd hu (hl.trans hv) hh
    refine (abs_sub_le _ (sectorLog t T L q) _).trans ((add_le_add h₂ h₁).trans ?_)
    simp only [Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

theorem ratios (ha : 0 ≤ t/T) (hd : 0 < δ) (hp : p ≤ Fintype.card (Site L))
    (hq : q ≤ Fintype.card (Site L)) (hl : countAt L p ∈ Set.Icc δ (1-δ))
    (hh : countAt L q ∈ Set.Icc δ (1-δ)) :
    |sectorLog t T L q - sectorLog t T L p| ≤ ratioCost t T δ * |(q:ℝ)-p| := by
  rcases le_total p q with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h) : (0:ℝ) ≤ q - (p:ℝ))]
    exact ratios_ordered ha hd h hq hl.1 hh.2
  rw [abs_sub_comm,abs_sub_comm (q:ℝ),abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)
    : (0:ℝ) ≤ p - (q:ℝ))]
  exact ratios_ordered ha hd h hp hh.1 hl.2

end CubicXY.Heat
