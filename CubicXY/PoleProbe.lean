module

public import CubicXY.RibbonTail

/-! A signed test on momenta with vanishing axial sine. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {H U : Op (Site L)} {x z s m : ℝ}

def poleSign (k : Axis) (p : Site L) := if sinP p k = 0 then cosP p k else 0

@[simp] theorem pole_origin (k : Axis) : poleSign k (0 : Site L) = 1 := by
  simp [poleSign,sinP,cosP]

theorem pole_sign_sq (k : Axis) (p : Site L) : poleSign k p ^ 2 ≤ 1 := by
  unfold poleSign
  split
  · rw [cosP_eq]
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_cos_le_one _) 2
  norm_num

theorem pole_one (H U : Op (Site L)) (k : Axis) (p : Site L) (s z : ℝ) :
    -(2*z) * (poleSign k p * overlapAt H U p s) ≤
      z^2 * hsSq (ribbon U p) + hsSq (rising H U p s) := by
  have h := wave_test (asWave (ribbon U p)) (asWave (rising H U p s)) (-z*poleSign k p)
  rw [asWave_br,← hs_wave,← hs_wave,mul_pow,neg_sq] at h
  rw [overlapAt,rising_zero,hsPair]
  linarith only [h,mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (sq_nonneg z) (pole_sign_sq k p)) (hs_nn (ribbon U p))]

def poleSum (H U : Op (Site L)) (k : Axis) (s : ℝ) :=
  ∑ p, poleSign k p * overlapEven H U p s

theorem pole_tail (H U : Op (Site L)) (k : Axis) (s z : ℝ) :
    2*z * (overlapEven H U 0 s - poleSum H U k s) ≤
      2*z^2 * tailSq U + (∑ p, hsSq (rising H U p s)) + ∑ p, hsSq (rising H U p (-s)) := by
  have hi (d : ℝ) : ∑ p ∈ univ.erase 0, hsSq (rising H U p d) ≤ ∑ p, hsSq (rising H U p d) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hs_nn _)
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (hi s)) (hi (-s)))
  have he := sum_erase_add univ (fun p => poleSign k p * overlapEven H U p s) (mem_univ 0)
  rw [pole_origin,one_mul] at he
  rw [poleSum,← he,show ∀ a b : ℝ, a - (b+a) = -b by intros; ring,mul_neg,← neg_mul,Finset.mul_sum,
    tailSq,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [overlapEven]
  linarith only [pole_one H U k p s z,pole_one H U k p (-s) z]

theorem pole_budget (h : 0 ≤ t/T) (μ : ℝ) (hq : admissible (Site L) q)
    (k : Axis) (a : ℝ) (hs : |s| ≤ spanTime (sizeRate t T μ)) (hz : 0 < z) :
    let K := sizeRate t T μ
    let H := twisted t T μ L k a
    let U := plate t T μ L q k a
    z * matter U 0 ^ 2 ≤ z * (poleSum H U k s + remainderPrice K * volume L) +
      z^2 * tailSq U + chargeScale K ^ 4 * volume L ^ 2 := by
  intro K H U
  obtain ⟨hf,hr⟩ := twist_remainder h μ hq k a hs
  have hh : matter U 0 ^ 2 ≤ overlapEven H U 0 s + remainderPrice K * volume L :=
    (le_add_of_nonneg_left (hs_nn _)).trans ((hf 0).trans
      (add_le_add le_rfl ((single_le_sum (f:=fun p => remainderAt H U p s)
        (fun _ _ => remainder_nn _ _ _ _) (mem_univ 0)).trans hr)))
  have hi (d : ℝ) (hd : |d| ≤ spanTime K) :
      ∑ p, hsSq (rising H U p d) ≤ chargeScale K ^ 4 * volume L ^ 2 :=
    rising_sum h μ hq k a hd
  linarith only [pole_tail H U k s z,hi s hs,hi (-s) (by rwa [abs_neg]),
    mul_le_mul_of_nonneg_left hh hz.le]

theorem pole_lower (h : 0 ≤ t/T) (μ : ℝ) (hq : admissible (Site L) q)
    (k : Axis) (a : ℝ) (hs : |s| ≤ spanTime (sizeRate t T μ))
    (hm : 0 < m) (hz : 0 < z) (hr : 4*chargeScale (sizeRate t T μ)^4 ≤ z*m^2)
    (hc : remainderPrice (sizeRate t T μ) ≤ m^2/8*volume L)
    (hp : m ≤ peak (plate t T μ L q k a))
    (ht : tailSq (plate t T μ L q k a) ≤ m^2/(8*z)*volume L^2) :
    m^2/2 * volume L^2 ≤
      poleSum (twisted t T μ L k a) (plate t T μ L q k a) k s := by
  have hv := volume_pos L
  rw [peak,le_div_iff₀ hv] at hp
  have hi := pow_le_pow_left₀ (by positivity) hp 2
  rw [mul_pow] at hi
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at ht
  have he := pole_budget h μ hq k a hs hz
  dsimp only at he
  apply le_of_mul_le_mul_left _ hz
  linarith only [he,mul_le_mul_of_nonneg_left hi hz.le,mul_le_mul_of_nonneg_left ht hz.le,
    mul_le_mul_of_nonneg_right hr (sq_nonneg (volume L)),
    mul_le_mul_of_nonneg_right hc (show 0 ≤ z*volume L by positivity)]


theorem small_phase {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ C*x^2 ≤ δ := by
  refine ⟨min 1 (√(δ/C)),by positivity,min_le_left _ _,?_⟩
  rw [mul_comm,← le_div_iff₀ hC]
  exact (pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2).trans_eq
    (Real.sq_sqrt (by positivity))

theorem ThermalSeq.pole {Q : ℕ → Option ℕ} (hs : ThermalSeq t T μ Q (hotState t T ν))
    (hT : 0 < T) (ht : T ≤ t) (hm : 0 < m) (hm' : 4*m < condensate (hotState t T ν)) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ ∀ᶠ L : ℕ in atTop, ∀ (k : Axis) (s : ℝ),
      |s| ≤ spanTime (sizeRate t T μ) →
      m^2/2 * volume L^2 ≤ poleSum (twisted t T μ L k (phaseStep x L))
        (plate t T μ L (Q L) k (phaseStep x L)) k s := by
  let K := sizeRate t T μ
  have hp := div_pos (hT.trans_le ht) hT
  obtain ⟨z,hz'⟩ := exists_gt (4*chargeScale K^4/m^2)
  have hz : 0 < z := lt_of_le_of_lt (by positivity) hz'
  have hr := (div_lt_iff₀ (by positivity)).mp hz'
  let δ := m^2/(8*z)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨x,hx,hx',he⟩ := small_phase (show 0 < 2*(t/T) by positivity)
    (show 0 < min m (δ/4) by positivity)
  refine ⟨x,hx,hx',?_⟩
  filter_upwards [(hs.peak_limit hT ht).eventually (lt_mem_nhds hm'),
    hs.anchored_tail hT ht (show 0 < δ/4 by positivity),
    volume_atTop.eventually (eventually_ge_atTop (remainderPrice K / (m^2/8)))] with L hv hh hc
  intro k s hd
  obtain ⟨h₁,h₂⟩ := phase_bounds (hT.trans_le ht) hT μ (hs.1 L) k x
  have hv' : 4*m < peak (anchor t T μ L (Q L)) := hv
  refine pole_lower hp.le μ (hs.1 L) k _ hd hm hz hr.le
    ((div_le_iff₀ (by positivity)).mp hc |>.trans_eq (mul_comm _ _)) ?_ ?_
  · linarith only [hv',h₁,le_min_iff.mp he |>.1]
  change _ ≤ δ * volume L^2
  linarith only [h₂,hh,mul_le_mul_of_nonneg_left (le_min_iff.mp he |>.2) (sq_nonneg (volume L))]

end CubicXY.Heat
