module

public import CubicXY.GrandMajor

/-! Positive condensation from the thermal dual at arbitrary filling. -/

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

theorem scale_exists {r θ g : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) (hθ : 0 ≤ θ)
    (hg : Test.base r-θ/6 ≤ g) :
    ∃ A, 1 ≤ A ∧ g ≤ A*Test.base r ∧ A*Test.base r-θ/6 ≤ g := by
  rcases le_total g (Test.base r) with h|h
  · exact ⟨1,le_rfl,by linarith,by linarith⟩
  have hb : 0 < Test.base r := mul_pos hr (by linarith)
  refine ⟨g/Test.base r,(one_le_div hb).mpr h,?_⟩
  rw [div_mul_cancel₀ _ hb.ne']
  exact ⟨le_rfl,by linarith⟩

set_option maxHeartbeats 750000 in
theorem bec (hT : 0 < T) (ht : T ≤ t)
    (hw : T/t ≤ minority (hotState t T μ)^2/1000) :
    minority (hotState t T μ) / 240 < condensate (hotState t T μ) := by
  let ω := hotState t T μ
  let r := minority ω
  have h := hot_eqm hT ht μ
  have hs := hot_sym hT ht μ
  have ht' := hT.trans_le ht
  have hθ := (div_pos hT ht').le
  have hr : 0 < r := minority_pos hT ht μ
  have hr' : r ≤ 1/2 := half ω
  obtain ⟨A,hA,hg,hg'⟩ := scale_exists hr hr' hθ (trial_kinetic h hT ht)
  obtain ⟨n,a,hi⟩ := Test.choose hr
  apply Test.close_strong hr hr' hi hA hg hg' hθ hw ((sq_nonneg _).trans (amplitude_le h.1))
  let η := gibbs t μ T⁻¹
  have h₀ : Tendsto (fun L => minority (η L)) atTop (𝓝 r) :=
    continuous_minority.continuousAt.tendsto.comp (periodic_limit hT ht μ)
  have h₁ : Tendsto (fun L => G (η L)) atTop (𝓝 (G ω)) :=
    re_limit (tendsto_pi_nhds.mp (periodic_limit hT ht μ) [(0,true),(step 0,false)])
  have h₂ := total_limit hT ht μ
  have hstep {x : ℝ} (hxl : 0 ≤ x) (hxu : x ≤ 1) :
      ∀ᶠ L in atTop, bandMoment t μ (η L) x + T/t ≤ Test.shape r A x := by
    exact (band_converges hT ht μ x).eventually
      (ge_mem_nhds (thermal_major h hT ht hs hr hw hA hg hxl hxu))
  have even : Tendsto (fun i : ℕ => 2*i) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun i => by change i ≤ 2*i; omega) tendsto_id
  have hl := h₀.add ((h₁.sub (h₀.mul_const (1-r))).const_mul (Test.slope r n))
  have hu := (((h₂.const_mul (Test.test r n 1+3*Test.test r n (1/3))).add
    (((h₁.const_mul 3).div_const 4).const_mul (Test.price r))).add_const
      (Test.cost r A a*a)).add_const (T/t/(2*Test.price r)*(9/8))
  refine le_of_tendsto_of_tendsto (hl.comp even) (hu.comp even) ?_
  filter_upwards [even.eventually (Test.total_budget hr hr' hi hA hθ),
    even.eventually (hstep le_rfl zero_le_one),even.eventually (hstep zero_le_one le_rfl)]
    with i hi' hj hk
  let L := 2*i
  obtain ⟨hρ,hgL,hc⟩ := momentum ht' hT μ L
  have hv := hi' (show Even (L+4) from ⟨i+2,by unfold L; omega⟩) _ _ _ _
    (small_nn t T μ) (small_max (div_pos ht' hT).le μ) (chargeCost_nn ht' hT μ)
    hρ hgL hc (fun p _ hp => mode_fourth ht' hT μ p
      (band_line hj hk hp.le ((le_abs_self _).trans (abs_gamma _))))
  have hb := div_le_div_of_nonneg_right
    (show smallMode t T μ (0:Site L) ≤ occupation t T μ 0 from min_le_left _ _)
    (volume_pos L).le
  have hf := mul_le_mul_of_nonneg_left hb
    (add_nonneg (Grid.test_nn r n 1) (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (Grid.test_nn r n (1/3))))
  exact hv.trans (add_le_add_left (add_le_add_left (add_le_add_left hf _) _) _)

end CubicXY.Heat
