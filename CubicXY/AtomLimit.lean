module

public import CubicXY.Atom
public import CubicXY.Moving

/-! Uniform zero-mode convergence on both parities via the eight residue classes. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Grid

open Finset

variable {t μ : ℝ} {u : ℕ → ℝ} {ω : State}

theorem double_inj (d : Cell) : Function.Injective (fun x : Cell => d+(x+x)) := by
  intro x y he
  have h : x+x = y+y := add_left_cancel he
  apply Prod.ext
  · have h' : x.1+x.1 = y.1+y.1 := congrArg Prod.fst h
    omega
  apply Prod.ext
  · have h' : x.2.1+x.2.1 = y.2.1+y.2.1 := congrArg (fun a => a.2.1) h
    omega
  have h' : x.2.2+x.2.2 = y.2.2+y.2.2 := congrArg (fun a => a.2.2) h
  omega

theorem corner_limit (ht : 0 < t) (hμ : μ ∈ band t) (h : Minimizes t μ ω)
    (hu : Tendsto u atTop (𝓝 μ))
    (d : Cell) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ ψ, Ground t (u L) L ψ → (∃ m, HasCount m ψ) →
    rho (inBox L ψ) ≤ 1/2 → ‖cornerCorr ψ d - (condensate ω:ℂ)‖ < ε := by
  obtain ⟨C,hc,hC⟩ := clip_fields ht (by positivity : 0 < ε/4)
  obtain ⟨N,hN⟩ := exists_nat_gt (C^2/(ε/4)^2)
  have hf : {x : Cell | ¬ dist (corr ω 0 x) (condensate ω:ℂ) < ε/4}.Finite :=
    Metric.tendsto_nhds.mp (h.long_range ht hμ) _ (by positivity : 0 < ε/4)
  have hi := (Set.infinite_range_of_injective (double_inj d)).sdiff hf
  obtain ⟨F,hF,hcard⟩ := hi.exists_subset_card_eq N
  have hl : ∀ᶠ L : ℕ in atTop, ∀ x : F, ∀ ψ, Ground t (u L) L ψ →
      dist (corr (inBox L ψ) 0 x.val) (corr ω 0 x.val) < ε/4 :=
    eventually_all.mpr fun x => moving_neutral ht hμ h hu
      [(0,true),(x.val,false)] rfl _ (by positivity)
  filter_upwards [hl,project_eventually_injective (inPatch F),
    hu.eventually (isOpen_Ioo.mem_nhds hμ)] with L hL hj hband ψ hg hn hr
  by_contra! hk
  let f := seriesBox (clipped ψ C)
  let j : F ↪ Site L := ⟨_,hj⟩
  have hv : ∀ x : Site L, ‖seriesBox (background ψ) x - f x‖ ≤ ε/4 := by
    intro x
    refine (seriesBox_error _ _ (fun p => min_le_right C (background ψ p)) _).trans ?_
    exact (mul_le_mul_of_nonneg_left (hC _ hband L ψ hg hn hr)
      (inv_nonneg.mpr (volume_pos L).le)).trans_eq
        (by rw [mul_comm (ε/4), inv_mul_cancel_left₀ (volume_pos L).ne'])
  have hb (x : F) : (ε/4)^2 ≤ ‖f (j x)‖^2 := by
    have hl' := hL x ψ hg
    have hy : dist (corr ω 0 x.val) (condensate ω:ℂ) < ε/4 :=
      not_not.mp (hF x.property).2
    obtain ⟨v,hv'⟩ := (hF x.property).1
    have hu : UniformWave ψ := hg.invariant ht
    have he : corr (inBox L ψ) 0 x.val - cornerCorr ψ d =
        seriesBox (background ψ) (j x) := by
      change _ = seriesBox _ (project L x.val)
      rw [← hv']
      exact corner_split hu v d
    have hh := dist_triangle (cornerCorr ψ d) (corr (inBox L ψ) 0 x.val) (condensate ω:ℂ)
    have hh' := dist_triangle (corr (inBox L ψ) 0 x.val) (corr ω 0 x.val) (condensate ω:ℂ)
    rw [dist_comm (cornerCorr ψ d) (corr (inBox L ψ) 0 x.val),
      dist_eq_norm (cornerCorr ψ d),dist_eq_norm (corr (inBox L ψ) 0 x.val) (cornerCorr ψ d),he] at hh
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hl',hy,hh,hh',hk,hv (j x),
      norm_sub_norm_le (seriesBox (background ψ) (j x)) (f (j x))]
  have hs : ∑ x ∈ univ.map j, ‖f x‖^2 ≤ C^2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      (clipped_bessel ψ hc.le)
  rw [sum_map] at hs
  have ht' := (sum_le_sum (fun x _ => hb x)).trans hs
  rw [sum_const,card_univ,Fintype.card_coe,hcard,nsmul_eq_mul] at ht'
  exact (not_lt.mpr ht') ((div_lt_iff₀ (by positivity)).mp hN)

theorem low_atom_limit (ht : 0 < t) (hμ : μ ∈ band t) (h : Minimizes t μ ω)
    (hu : Tendsto u atTop (𝓝 μ))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ L : ℕ in atTop, ∀ ψ, Ground t (u L) L ψ →
      (∃ m, HasCount m ψ) → rho (inBox L ψ) ≤ 1/2 →
      |peakMass ψ - condensate ω| < ε := by
  have he (d : Cell) : ∀ᶠ L : ℕ in atTop, ∀ ψ, Ground t (u L) L ψ →
      (∃ m, HasCount m ψ) → rho (inBox L ψ) ≤ 1/2 →
      |(cornerCorr ψ d).re - condensate ω| < ε/3 := by
    filter_upwards [corner_limit ht hμ h hu d (by positivity : 0 < ε/3)] with L hL ψ hg hn hr
    simpa using (Complex.abs_re_le_norm _).trans_lt (hL ψ hg hn hr)
  filter_upwards [he 0,he (step 0),he (step 1),he (step 2)] with L h₀ h₁ h₂ h₃ ψ hg hn hr
  rw [abs_lt]
  have ha := (abs_lt.mp (h₀ ψ hg hn hr)).2
  constructor
  · linarith [(abs_lt.mp (h₁ ψ hg hn hr)).1,(abs_lt.mp (h₂ ψ hg hn hr)).1,
      (abs_lt.mp (h₃ ψ hg hn hr)).1,atom_lower ψ]
  linarith [atom_upper ψ]

end CubicXY.Grid
