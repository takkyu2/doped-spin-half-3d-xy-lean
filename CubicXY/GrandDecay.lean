module

public import CubicXY.HeatIdentify

/-! Odd-volume approximation and cofinite decay for the full thermal state. -/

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

def totalAtom (t T μ : ℝ) (L : ℕ) := occupation t T μ (0 : Site L) / volume L

theorem total_range (t T μ : ℝ) (L : ℕ) : totalAtom t T μ L ∈ Set.Icc (0:ℝ) 1 := by
  have hh := single_le_sum (f := occupation t T μ) (fun _ _ => occ_nn _ _ _ _) (mem_univ (0 : Site L))
  rw [sum_occupation] at hh
  refine ⟨div_nonneg (occ_nn _ _ _ _) (volume_pos _).le,?_⟩
  exact (div_le_one (volume_pos L)).mpr (hh.trans
    (mul_le_of_le_one_right (volume_pos _).le (grand_rho t T μ L).2))

theorem physical_atom (t T μ : ℝ) (L : ℕ) :
    (∑ x, boxPair (grand t T μ L) x) / (volume L:ℂ) = (totalAtom t T μ L:ℂ) := by
  have he := sum_series (occupation t T μ) (0 : Site L)
  simp only [zero_tone,one_mul,← inv_occupation] at he
  rw [he,totalAtom,Complex.ofReal_div]

theorem odd_split (t T μ : ℝ) (ho : Odd (L+4)) (x : Site L) :
    boxPair (grand t T μ L) x - (totalAtom t T μ L:ℂ) = seriesBox (regular t T μ) x := by
  have he (p : Site L) :
      conj (tone p x) * (regular t T μ p : ℂ) =
      conj (tone p x) * (occupation t T μ p:ℂ) - if p=0 then (occupation t T μ (0 : Site L):ℂ) else 0 := by
    by_cases hp : p=0
    · simp [regular,hp,weightP,sinP]
    simp [regular,hp,(weightP_pos ho hp).ne']
  rw [inv_occupation,seriesBox,seriesBox]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,totalAtom,Complex.ofReal_inv,Complex.ofReal_mul,mul_sub,div_eq_inv_mul]

theorem truncation_bessel (t T μ : ℝ) (L : ℕ) {C : ℝ} (hc : 0 ≤ C) :
    ∑ x : Site L, ‖seriesBox (truncation t T μ C) x‖^2 ≤ C^2 := by
  rw [seriesBox_sum]
  have he (p : Site L) : truncation t T μ C p ^ 2 ≤ C^2 :=
    pow_le_pow_left₀ (le_min hc (regular_nn _ _ _ _)) (min_le_left _ _) _
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => he p)
    (inv_nonneg.mpr (volume_pos L).le)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (volume_pos _).ne' _

theorem approximation (ht : 0 < t) (hT : 0 < T) (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L, ∃ f : Site L → ℂ, (∑ x, ‖f x‖^2 ≤ C^2) ∧
      ∀ u, ‖seriesBox (regular t T μ) u - f u‖ ≤ ε := by
  obtain ⟨C,hc,he⟩ := grand_clip ht hT μ hε
  refine ⟨C,hc,fun L => ⟨_,truncation_bessel t T μ L hc.le,?_⟩⟩
  intro x
  refine (seriesBox_error _ _ (fun p => min_le_right C (regular t T μ p)) _).trans ?_
  have hv := volume_pos L
  exact (mul_le_mul_of_nonneg_left (he L) (inv_nonneg.mpr hv.le)).trans_eq
    (by rw [mul_comm ε,inv_mul_cancel_left₀ hv.ne'])

theorem odd_decay (hT : 0 < T) (ht : T ≤ t) (μ : ℝ)
    {l : ℕ → ℕ} (hlg : Tendsto l atTop atTop) (ho : ∀ i, Odd (l i + 4))
    {z : ℝ} (ha : Tendsto (fun i => totalAtom t T μ (l i)) atTop (𝓝 z)) :
    Tendsto (corr (hotState t T μ) 0) cofinite (𝓝 (z:ℂ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  change {x : Cell | ¬dist (corr (hotState t T μ) 0 x) (z:ℂ) < ε}.Finite
  by_contra hf
  obtain ⟨C,_,hC⟩ := approximation (hT.trans_le ht) hT μ (by positivity : 0 < ε/4)
  obtain ⟨N,hN⟩ := exists_nat_gt (C^2 / (ε/4)^2)
  obtain ⟨F,hF,hcard⟩ := Set.Infinite.exists_subset_card_eq hf N
  have hl : ∀ᶠ n in atTop, ∀ x : F,
      ε/2 < ‖corr (gibbs t μ T⁻¹ (l n)) 0 x.val - (totalAtom t T μ (l n):ℂ)‖ := by
    apply eventually_all.mpr
    intro x
    have hs : ε ≤ ‖corr (hotState t T μ) 0 x.val - (z:ℂ)‖ := by
      rw [← dist_eq_norm]
      exact le_of_not_gt (hF x.property)
    have hlim := ((tendsto_pi_nhds.mp ((periodic_limit hT ht μ).comp hlg) [(0,true),(x.val,false)]).sub
      (Complex.continuous_ofReal.continuousAt.tendsto.comp ha)).norm
    exact hlim.eventually (lt_mem_nhds ((half_lt_self hε).trans_le hs))
  obtain ⟨n,hn,hj⟩ := (hl.and (hlg.eventually
    (project_eventually_injective (inPatch F)))).exists
  obtain ⟨f,hf',he⟩ := hC (l n)
  let j : F ↪ Site (l n) := ⟨_,hj⟩
  have hb (x : F) : (ε/4)^2 ≤ ‖f (j x)‖^2 := by
    apply pow_le_pow_left₀ (by positivity)
    have hs := norm_sub_norm_le (corr (gibbs t μ T⁻¹ (l n)) 0 x.val - (totalAtom t T μ (l n):ℂ)) (f (j x))
    change _ ≤ ‖corr (gibbs t μ T⁻¹ (l n)) 0 x.val - (totalAtom t T μ (l n):ℂ) - f (j x)‖ at hs
    have hv : ‖corr (gibbs t μ T⁻¹ (l n)) 0 x.val - (totalAtom t T μ (l n):ℂ) - f (j x)‖ ≤ ε/4 := by
      rw [← grand_periodic,← (homogeneous_grand _ _ _ _).project,odd_split _ _ _ (ho n)]
      exact he _
    linarith only [hs,hv,hn x]
  have hs : ∑ x ∈ Finset.univ.map j, ‖f x‖^2 ≤ C^2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)).trans hf'
  rw [Finset.sum_map] at hs
  have ht' := (Finset.sum_le_sum (fun x _ => hb x)).trans hs
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,hcard,nsmul_eq_mul] at ht'
  exact (not_lt.mpr ht') ((div_lt_iff₀ (by positivity)).mp hN)

theorem long_range (hT : 0 < T) (ht : T ≤ t) (μ : ℝ) :
    Tendsto (corr (hotState t T μ) 0) cofinite (𝓝 (condensate (hotState t T μ):ℂ)) := by
  let l (n : ℕ) := 2*n+1
  have hl : Tendsto l atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => by change n ≤ 2*n+1; omega) tendsto_id
  obtain ⟨z,_,u,hu,hz⟩ := isCompact_Icc.tendsto_subseq
    (x := totalAtom t T μ ∘ l) (fun n => total_range _ _ _ _)
  have hv := odd_decay hT ht μ (hl.comp hu.tendsto_atTop)
    (fun i => ⟨u i+2,by simp only [Function.comp_apply,l]; omega⟩) hz
  rw [← identify hT ht (hot_eqm hT ht μ) hv]
  exact hv

end CubicXY.Heat
