module

public import CubicXY.GrandDecay

/-! Controlling all additional corners at even period. -/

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

open Grid

def singular (t T μ : ℝ) (L : ℕ) (p : Site L) := if weightP p=0 then occupation t T μ p else 0

def cornerCorr (t T μ : ℝ) (L : ℕ) (d : Cell) := seriesBox (singular t T μ L) (project L d)

theorem singular_nonneg (t T μ : ℝ) (L : ℕ) (p : Site L) : 0 ≤ singular t T μ L p := by
  unfold singular
  split
  · exact occ_nn _ _ _ _
  exact le_rfl

theorem origin_singular (t T μ : ℝ) (L : ℕ) : singular t T μ L 0 = occupation t T μ (0 : Site L) := by
  simp [singular,weightP,sinP]

theorem corner_split (t T μ : ℝ) (L : ℕ) (x d : Cell) :
    corr (gibbs t μ T⁻¹ L) 0 (d+(x+x)) - cornerCorr t T μ L d =
      seriesBox (regular t T μ) (project L (d+(x+x))) := by
  rw [← grand_periodic,← (homogeneous_grand _ _ _ _).project,inv_occupation,
    cornerCorr,seriesBox,seriesBox,seriesBox,← mul_sub,
    ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  by_cases h : weightP p = 0
  · simp only [regular,singular,ite_eq_left h,project_add,tone_add p (project L d),
      tone_double h, mul_one,Complex.ofReal_zero,mul_zero,sub_self]
  simp [singular,regular,h]

theorem corner_zero (t T μ : ℝ) (L : ℕ) :
    (cornerCorr t T μ L 0).re = (volume L)⁻¹ * ∑ p, singular t T μ L p := by
  simp [cornerCorr,seriesBox,Complex.re_sum]

theorem corner_step (t T μ : ℝ) (L : ℕ) (k : Axis) :
    (cornerCorr t T μ L (step k)).re = (volume L)⁻¹ * ∑ p, cosP p k*singular t T μ L p := by
  simp [cornerCorr,seriesBox,cosP,Complex.re_sum]

theorem atom_upper (t T μ : ℝ) (L : ℕ) : totalAtom t T μ L ≤ (cornerCorr t T μ L 0).re := by
  rw [corner_zero,totalAtom,div_eq_inv_mul,← origin_singular]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f:=singular t T μ L)
    (fun _ _ => singular_nonneg _ _ _ _ _) (mem_univ 0)) (inv_nonneg.mpr (volume_pos L).le)

theorem atom_lower (t T μ : ℝ) (L : ℕ) :
    (cornerCorr t T μ L (step 0)).re + (cornerCorr t T μ L (step 1)).re +
      (cornerCorr t T μ L (step 2)).re - (cornerCorr t T μ L 0).re ≤ 2*totalAtom t T μ L := by
  have hv (p : Site L) :
      cosP p 0*singular t T μ L p + cosP p 1*singular t T μ L p + cosP p 2*singular t T μ L p -
      singular t T μ L p ≤ if p=0 then 2*occupation t T μ (0 : Site L) else 0 := by
    by_cases hp : p=0
    · subst p
      simp [origin_singular,cosP]
      linarith
    rw [ite_eq_right hp]
    by_cases h : weightP p = 0
    · have he := gamma_corner h hp
      unfold gamma at he
      linarith [mul_le_mul_of_nonneg_right he (singular_nonneg t T μ L p)]
    simp [singular,h]
  have hh := sum_le_sum (s:=univ) fun p _ => hv p
  rw [sum_ite_eq',ite_eq_left (mem_univ _),sum_sub_distrib,sum_add_distrib,sum_add_distrib] at hh
  rw [corner_step,corner_step,corner_step,corner_zero,totalAtom,div_eq_inv_mul]
  linarith only [mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (volume_pos L).le)]

theorem corner_limit (hT : 0 < T) (ht : T ≤ t) (μ : ℝ) (d : Cell) :
    Tendsto (cornerCorr t T μ · d) atTop (𝓝 (condensate (hotState t T μ):ℂ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C,_,hC⟩ := approximation (hT.trans_le ht) hT μ (by positivity : 0 < ε/4)
  obtain ⟨N,hN⟩ := exists_nat_gt (C^2/(ε/4)^2)
  have hf : {x : Cell | ¬ dist (corr (hotState t T μ) 0 x) (condensate (hotState t T μ):ℂ) < ε/4}.Finite :=
    Metric.tendsto_nhds.mp (long_range hT ht μ) _ (by positivity : 0 < ε/4)
  have hi := (Set.infinite_range_of_injective (double_inj d)).sdiff hf
  obtain ⟨F,hF,hcard⟩ := hi.exists_subset_card_eq N
  have hl : ∀ᶠ L : ℕ in atTop, ∀ x : F,
      dist (corr (gibbs t μ T⁻¹ L) 0 x.val) (corr (hotState t T μ) 0 x.val) < ε/4 :=
    eventually_all.mpr fun x => Metric.tendsto_nhds.mp
      (tendsto_pi_nhds.mp (periodic_limit hT ht μ) [(0,true),(x.val,false)]) _ (by positivity)
  filter_upwards [hl,project_eventually_injective (inPatch F)] with L hL hj
  by_contra! hk
  rw [dist_eq_norm] at hk
  obtain ⟨f,hf',hv⟩ := hC L
  let j : F ↪ Site L := ⟨_,hj⟩
  have hb (x : F) : (ε/4)^2 ≤ ‖f (j x)‖^2 := by
    have hl' := hL x
    have hy : dist (corr (hotState t T μ) 0 x.val) (condensate (hotState t T μ):ℂ) < ε/4 :=
      not_not.mp (hF x.property).2
    obtain ⟨v,hv'⟩ := (hF x.property).1
    have he : corr (gibbs t μ T⁻¹ L) 0 x.val - cornerCorr t T μ L d =
        seriesBox (regular t T μ) (j x) := by
      change _ = seriesBox _ (project L x.val)
      rw [← hv']
      exact corner_split t T μ L v d
    have hh := dist_triangle (cornerCorr t T μ L d) (corr (gibbs t μ T⁻¹ L) 0 x.val) (condensate (hotState t T μ):ℂ)
    have hh' := dist_triangle (corr (gibbs t μ T⁻¹ L) 0 x.val) (corr (hotState t T μ) 0 x.val) (condensate (hotState t T μ):ℂ)
    rw [dist_comm (cornerCorr t T μ L d) (corr (gibbs t μ T⁻¹ L) 0 x.val),
      dist_eq_norm (cornerCorr t T μ L d),dist_eq_norm (corr (gibbs t μ T⁻¹ L) 0 x.val) (cornerCorr t T μ L d),he] at hh
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hl',hy,hh,hh',hk,hv (j x),
      norm_sub_norm_le (seriesBox (regular t T μ) (j x)) (f (j x))]
  have hs : ∑ x ∈ univ.map j, ‖f x‖^2 ≤ C^2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hf'
  rw [sum_map] at hs
  have ht' := (sum_le_sum (fun x _ => hb x)).trans hs
  rw [sum_const,card_univ,Fintype.card_coe,hcard,nsmul_eq_mul] at ht'
  exact (not_lt.mpr ht') ((div_lt_iff₀ (by positivity)).mp hN)


theorem total_limit (hT : 0 < T) (ht : T ≤ t) (μ : ℝ) :
    Tendsto (totalAtom t T μ) atTop (𝓝 (condensate (hotState t T μ))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he (d : Cell) : ∀ᶠ L : ℕ in atTop,
      |(cornerCorr t T μ L d).re - condensate (hotState t T μ)| < ε/3 := by
    have hf := re_limit (corner_limit hT ht μ d)
    simp only [Complex.ofReal_re] at hf
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hf _ (by positivity : 0 < ε/3)
  filter_upwards [he 0,he (step 0),he (step 1),he (step 2)] with L h₀ h₁ h₂ h₃
  rw [Real.dist_eq,abs_lt]
  have ha := (abs_lt.mp h₀).2
  constructor
  · linarith [(abs_lt.mp h₁).1,(abs_lt.mp h₂).1,(abs_lt.mp h₃).1,atom_lower t T μ L]
  linarith [atom_upper t T μ L]

theorem grand_atom (hT : 0 < T) (ht : T ≤ t) (μ : ℝ) :
    Tendsto (fun L => (∑ x : Site L, corr (gibbs t μ T⁻¹ L) 0 (liftSite L x)) / (volume L:ℂ))
      atTop (𝓝 (condensate (hotState t T μ):ℂ)) := by
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp (total_limit hT ht μ)).congr ?_
  intro L
  rw [Function.comp_apply,← physical_atom]
  congr 1
  exact sum_congr rfl fun x _ => by
    rw [← grand_periodic,← (homogeneous_grand _ _ _ _).project,lift_project]

end CubicXY.Heat
