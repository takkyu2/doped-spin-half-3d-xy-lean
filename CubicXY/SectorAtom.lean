module

public import CubicXY.SectorClip

/-! Separating the origin from the remaining corners for a sequence of number projections. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

open Grid

variable {Q : ℕ → Option ℕ} {N : ℕ → ℕ}

def residue (U : Op (Site L)) (d : Cell) := seriesBox (pointPart U) (project L d)

theorem point_origin (U : Op (Site L)) : pointPart U 0 = matter U 0 := by
  simp [pointPart,weightP,sinP]

theorem residue_split (t T μ : ℝ) (hq : admissible (Site L) q) (x d : Cell) :
    corr (periodic (torusState t T μ L q)) 0 (d+(x+x)) - residue (anchor t T μ L q) d =
      seriesBox (smoothPart (anchor t T μ L q)) (project L (d+(x+x))) := by
  rw [← (hom hq t T μ).project,sector_inverse _ _ _ hq,
    residue,seriesBox,seriesBox,seriesBox,← mul_sub,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  by_cases h : weightP p = 0
  · simp only [smoothPart,pointPart,ite_eq_left h,project_add,tone_add p (project L d),
      tone_double h, mul_one,Complex.ofReal_zero,mul_zero,sub_self]
  simp [pointPart,smoothPart,h]

theorem residue_zero (U : Op (Site L)) :
    (residue U 0).re = (volume L)⁻¹ * ∑ p, pointPart U p := by
  simp [residue,seriesBox,Complex.re_sum]

theorem residue_step (U : Op (Site L)) (k : Axis) :
    (residue U (step k)).re = (volume L)⁻¹ * ∑ p, cosP p k*pointPart U p := by
  simp [residue,seriesBox,cosP,Complex.re_sum]

theorem peak_upper (U : Op (Site L)) : peak U ≤ (residue U 0).re := by
  rw [residue_zero,peak,div_eq_inv_mul,← point_origin]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f:=pointPart U)
    (fun _ _ => point_nn _ _) (mem_univ 0)) (inv_nonneg.mpr (volume_pos L).le)

theorem peak_lower (U : Op (Site L)) :
    (residue U (step 0)).re + (residue U (step 1)).re +
      (residue U (step 2)).re - (residue U 0).re ≤ 2*peak U := by
  have hv (p : Site L) :
      cosP p 0*pointPart U p + cosP p 1*pointPart U p + cosP p 2*pointPart U p -
      pointPart U p ≤ if p=0 then 2*matter U 0 else 0 := by
    by_cases hp : p=0
    · subst p
      simp [point_origin,cosP]
      linarith
    rw [ite_eq_right hp]
    by_cases h : weightP p = 0
    · have he := gamma_corner h hp
      unfold gamma at he
      linarith [mul_le_mul_of_nonneg_right he (point_nn U p)]
    simp [pointPart,h]
  have hh := sum_le_sum (s:=univ) fun p _ => hv p
  rw [sum_ite_eq',ite_eq_left (mem_univ _),sum_sub_distrib,sum_add_distrib,sum_add_distrib] at hh
  rw [residue_step,residue_step,residue_step,residue_zero,peak,div_eq_inv_mul]
  linarith only [mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (volume_pos L).le)]

theorem ThermalSeq.residue_limit (hs : ThermalSeq t T μ Q (hotState t T ν))
    (hT : 0 < T) (ht : T ≤ t) (d : Cell) :
    Tendsto (fun L => residue (anchor t T μ L (Q L)) d) atTop (𝓝 (condensate (hotState t T ν):ℂ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C,_,hC⟩ := sector_approx (hT.trans_le ht) hT μ (by positivity : 0 < ε/4)
  obtain ⟨N,hN⟩ := exists_nat_gt (C^2/(ε/4)^2)
  have hf : {x : Cell | ¬ dist (corr (hotState t T ν) 0 x) (condensate (hotState t T ν):ℂ) < ε/4}.Finite :=
    Metric.tendsto_nhds.mp (long_range hT ht ν) _ (by positivity : 0 < ε/4)
  have hi := (Set.infinite_range_of_injective (double_inj d)).sdiff hf
  obtain ⟨F,hF,hcard⟩ := hi.exists_subset_card_eq N
  have hl : ∀ᶠ L : ℕ in atTop, ∀ x : F,
      dist (corr (sequence t T μ Q L) 0 x.val) (corr (hotState t T ν) 0 x.val) < ε/4 :=
    eventually_all.mpr fun x => Metric.tendsto_nhds.mp
      (tendsto_pi_nhds.mp hs.2 [(0,true),(x.val,false)]) _ (by positivity)
  filter_upwards [hl,project_eventually_injective (inPatch F)] with L hL hj
  by_contra! hk
  rw [dist_eq_norm] at hk
  obtain ⟨f,hf',hv⟩ := hC L _ (hs.1 L)
  let j : F ↪ Site L := ⟨_,hj⟩
  have hb (x : F) : (ε/4)^2 ≤ ‖f (j x)‖^2 := by
    have hl' := hL x
    have hy : dist (corr (hotState t T ν) 0 x.val) (condensate (hotState t T ν):ℂ) < ε/4 :=
      not_not.mp (hF x.property).2
    obtain ⟨v,hv'⟩ := (hF x.property).1
    have he : corr (sequence t T μ Q L) 0 x.val - residue (anchor t T μ L (Q L)) d =
        seriesBox (smoothPart (anchor t T μ L (Q L))) (j x) := by
      change _ = seriesBox _ (project L x.val)
      rw [← hv']
      exact residue_split t T μ (hs.1 L) v d
    have hh := dist_triangle (residue (anchor t T μ L (Q L)) d) (corr (sequence t T μ Q L) 0 x.val) (condensate (hotState t T ν):ℂ)
    have hh' := dist_triangle (corr (sequence t T μ Q L) 0 x.val) (corr (hotState t T ν) 0 x.val) (condensate (hotState t T ν):ℂ)
    rw [dist_comm (residue (anchor t T μ L (Q L)) d) (corr (sequence t T μ Q L) 0 x.val),
      dist_eq_norm (residue (anchor t T μ L (Q L)) d),dist_eq_norm (corr (sequence t T μ Q L) 0 x.val) (residue (anchor t T μ L (Q L)) d),he] at hh
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hl',hy,hh,hh',hk,hv (j x),
      norm_sub_norm_le (seriesBox (smoothPart (anchor t T μ L (Q L))) (j x)) (f (j x))]
  have hs : ∑ x ∈ univ.map j, ‖f x‖^2 ≤ C^2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hf'
  rw [sum_map] at hs
  have ht' := (sum_le_sum (fun x _ => hb x)).trans hs
  rw [sum_const,card_univ,Fintype.card_coe,hcard,nsmul_eq_mul] at ht'
  exact (not_lt.mpr ht') ((div_lt_iff₀ (by positivity)).mp hN)


theorem ThermalSeq.peak_limit (hs : ThermalSeq t T μ Q (hotState t T ν))
    (hT : 0 < T) (ht : T ≤ t) :
    Tendsto (fun L => peak (anchor t T μ L (Q L))) atTop (𝓝 (condensate (hotState t T ν))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he (d : Cell) : ∀ᶠ L : ℕ in atTop,
      |(residue (anchor t T μ L (Q L)) d).re - condensate (hotState t T ν)| < ε/3 := by
    have hf := re_limit (hs.residue_limit hT ht d)
    simp only [Complex.ofReal_re] at hf
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hf _ (by positivity : 0 < ε/3)
  filter_upwards [he 0,he (step 0),he (step 1),he (step 2)] with L h₀ h₁ h₂ h₃
  rw [Real.dist_eq,abs_lt]
  have ha := (abs_lt.mp h₀).2
  constructor
  · linarith [(abs_lt.mp h₁).1,(abs_lt.mp h₂).1,(abs_lt.mp h₃).1,peak_lower (anchor t T μ L (Q L))]
  linarith [peak_upper (anchor t T μ L (Q L))]

theorem ThermalSeq.row_limit (hs : ThermalSeq t T μ Q (hotState t T ν))
    (hT : 0 < T) (ht : T ≤ t) :
    Tendsto (fun L => hotRowMean L (sequence t T μ Q L))
      atTop (𝓝 (condensate (hotState t T ν):ℂ)) := by
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp (hs.peak_limit hT ht)).congr ?_
  intro L
  rw [Function.comp_apply,sequence,sector_peak _ _ _ (hs.1 L)]

theorem fixed_atom (hT : 0 < T) (ht : T ≤ t) (hn : DensitySeq N (hotFilling t T ν)) :
    Tendsto (fun L => hotRowMean L (fixedHeat t T L (N L)))
      atTop (𝓝 (condensate (hotState t T ν):ℂ)) := by
  simpa only [sequence,torus_fixed] using! (fixed_seq hT ht hn).row_limit hT ht

end CubicXY.Heat
