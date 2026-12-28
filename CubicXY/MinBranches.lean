module

public import CubicXY.EvenTwist
public import CubicXY.EvenMin

/-! Minimizing over all sectors before differentiating. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

open Finset

variable {t μ : ℝ} {L n : ℕ} {k : Axis} {s : ℝ}

theorem sector_bottom (ht : 0 < t) (μ : ℝ) (k : Axis) (hn : n ≤ Fintype.card (Site L)) (s : ℝ) :
    (∃ v, Fixed n v ∧ mass v = 1 ∧ (ev v (phaseH t μ L k s)).re =
      groundFree t μ L (some n) k s) ∧
    ∀ w, Fixed n w → mass w = 1 → groundFree t μ L (some n) k s ≤ (ev w (phaseH t μ L k s)).re := by
  obtain ⟨v,hv⟩ := canonical_exists ht L n hn
  have hc := (unit_compact (Site L)).inter_right (count_closed (X:=Site L) n)
  obtain ⟨u,hu,hl⟩ := hc.exists_isMinOn ⟨v,hv.2.1,hv.1⟩
    (Complex.continuous_re.comp (continuous_ev (phaseH t μ L k s))).continuousOn
  have hh (w) (hw : Fixed n w) (hm : mass w = 1) :
      (ev u (phaseH t μ L k s)).re ≤ (ev w (phaseH t μ L k s)).re := hl ⟨hm,hw⟩
  rw [phase_value (n:=n) (t:=t) (μ:=μ) (k:=k) (a:=s) hu.2 hu.1 rfl hh]
  exact ⟨⟨u,hu.2,hu.1,rfl⟩,hh⟩

theorem sector_smooth (ht : 0 < t) (μ : ℝ) (k : Axis) (hn : n ≤ Fintype.card (Site L)) :
    ContDiffAt ℝ ⊤ (groundFree t μ L (some n) k) 0 := by
  obtain ⟨η,v,hg,hp⟩ := field_for_count ht L n (by positivity) (by exact_mod_cast hn)
  obtain ⟨u,e,h⟩ := hg.branch ht (n:=n) hp k
  exact (contDiffAt_const.add h.analytic).congr_of_eventuallyEq (h.value hp hg.1 μ)

theorem sector_decompose {X : Type} [Fintype X] {A : Op X} (hc : Commute (numOp X) A)
    (hh : A.IsHermitian) (v : Wave X) :
    ∑ m ∈ allCounts X, (ev (sector m v) A).re = (ev v A).re := by
  simp only [ev,Complex.re_sum,← sector_mulVec hc hh]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_eq_single_of_mem (countBits σ) (count_mem σ)]
  · simp [sector]
  intro m _ he
  simp [sector,Ne.symm he]

theorem sector_floor (ht : 0 < t) (μ : ℝ) (k : Axis) (s : ℝ) (v : Wave (Site L)) {x : ℝ}
    (hl : ∀ n, n ≤ Fintype.card (Site L) → x ≤ groundFree t μ L (some n) k s) :
    x * mass v ≤ (ev v (phaseH t μ L k s)).re := by
  rw [← sector_decompose (number_phaseH _ _ _ _ _) (phaseH_hermitian _ _ _ _ _),
    ← sector_mass v,Finset.mul_sum]
  refine sum_le_sum fun m _ => ?_
  let u := sector m v
  change x * mass u ≤ (ev u _).re
  rcases (mass_nonneg u).eq_or_lt with h|h
  · simp [wave_null h.symm,mass,ev]
  obtain ⟨z,hz⟩ := normalize_wave u h
  have hn : HasCount m (z • u) := (sector_count m v).smul _
  have hm := hn.bounds hz
  have ha : m.toNat ≤ Fintype.card (Site L) := by omega
  have hb : Fixed m.toNat (z • u) := by
    change HasCount m.toNat _
    rwa [Int.toNat_of_nonneg hm.1]
  have hh := (hl _ ha).trans ((sector_bottom ht μ k ha s).2 _ hb hz)
  rw [ev_scale,Complex.smul_re,smul_eq_mul] at hh
  rw [mass_smul] at hz
  apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero
    (norm_ne_zero_iff.mpr (show z ≠ 0 by intro he; simp [he] at hz)))).mp
  rw [mul_left_comm,hz,mul_one]
  exact hh

theorem winning_sector (ht : 0 < t) (μ : ℝ) (L : ℕ) (k : Axis) :
    ∃ n, n ≤ Fintype.card (Site L) ∧
      groundFree t μ L none k =ᶠ[𝓝 0] groundFree t μ L (some n) k := by
  let F (n : ℕ) := groundFree t μ L (some n) k
  let S := range (Fintype.card (Site L)+1)
  have he (n) : n ∈ S ↔ n ≤ Fintype.card (Site L) := mem_range.trans Nat.lt_succ_iff
  obtain ⟨n,hn,hmin⟩ := least_analytic S ⟨0,(he 0).mpr (Nat.zero_le _)⟩ F
    (fun n hn => (sector_smooth ht μ k ((he n).mp hn)).analyticAt)
    (fun n => even_free t μ L (some n) k)
  refine ⟨n,(he n).mp hn,?_⟩
  filter_upwards [hmin] with s hs
  obtain ⟨v,_,hv,hv'⟩ := (sector_bottom ht μ k ((he n).mp hn) s).1
  apply IsLeast.csInf_eq
  refine ⟨⟨v,by simp [allowed],hv,hv'.symm⟩,?_⟩
  rintro _ ⟨w,_,hw,rfl⟩
  have hl := sector_floor ht μ k s w (x:=F n s) (fun i hi => hs _ ((he i).mpr hi))
  rwa [hw,mul_one] at hl

theorem full_smooth (ht : 0 < t) (μ : ℝ) (L : ℕ) (k : Axis) :
    ContDiffAt ℝ ⊤ (groundFree t μ L none k) 0 := by
  obtain ⟨n,hn,he⟩ := winning_sector ht μ L k
  exact (sector_smooth ht μ k hn).congr_of_eventuallyEq he

end CubicXY
