module

public import CubicXY.Corners

/-! The dual budget summed on actual tori. The finite hypotheses are stated explicitly. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Test

open Grid Real
variable {L n : ℕ} {r a A θ x b z : ℝ}

theorem cost_nn (hr : 0 < r) (hA : 1 ≤ A) (ha : 0 < a) : 0 ≤ cost r A a := by
  have : 0 < A := by linarith
  unfold cost unitCost
  positivity

theorem mode_budget (hr : 0 < r) (hr' : r ≤ 1/2) (h : regime r n a)
    (hA : 1 ≤ A) (ht : 0 ≤ θ) (he : Even (L+4)) (p : Site L) (hx : 0 ≤ x)
    (hz : x ≤ z) (hb : 0 ≤ b)
    (hd : 0 < weightP p → 0 < gamma p →
      (weightP p*x^2)^2 ≤ shape r A (gamma p)*x*weightP p*b+4*θ^2*b^2) :
    (1+slope r n*(gamma p-(1-r)))*x ≤
      cornersPay r n p*z + price r*b + cost r A a*restricted r n p +
        θ/(2*price r)*(9*(max (gamma p) 0^2/weightP p)) := by
  obtain ⟨hn,hnr,_⟩ := h.params hr'
  have hp := price_pos hr'
  have hk := cost_nn hr hA h.pos
  have hg := (le_abs_self _).trans (abs_gamma p)
  have hc := mul_nonneg (cornersPay_nn r n p) (hx.trans hz)
  have ha := mul_nonneg hk (restricted_nn r n p)
  have hw := weightP_nonneg p
  have hq : 0 ≤ θ/(2*price r)*(9*(max (gamma p) 0^2/weightP p)) := by positivity
  apply le_trans (mul_le_mul_of_nonneg_right
    (le_max_left (1+slope r n*(gamma p-(1-r))) 0) hx)
  change test r n (gamma p)*x ≤ _
  rcases hw.eq_or_lt with hw₀|hw₀
  · have h₁ := mul_le_mul (cornersPay_le hr hr' hn he hw₀.symm) hz hx (cornersPay_nn _ _ _)
    linarith only [h₁,hq,ha,mul_nonneg hp.le hb]
  rcases (test_nn r n (gamma p)).eq_or_lt with hh|hh
  · rw [← hh,zero_mul]
    exact add_nonneg (add_nonneg (add_nonneg hc (mul_nonneg hp.le hb)) ha) hq
  have hg' : 0 < gamma p :=
    lt_of_not_ge fun e => hh.ne (test_cut hr hr' hn e).symm
  have hm := major_pos hr hr' hg'.le hg
  have hp' : 0 < A := by linarith
  have hj : 0 < shape r A (gamma p) := by unfold shape; positivity
  have hu := dual hx hb hp hw₀ hj ht hh.le (mul_nonneg hk (even_pow_nn _ _))
    (hd hw₀ hg') (mode_cost hr hr' h hg'.le hg A)
  rw [restricted,ite_eq_left hh,max_eq_left hg'.le]
  have h₂ : θ*test r n (gamma p)^2/(2*price r*weightP p) ≤
      θ/(2*price r)*(9*(gamma p^2/weightP p)) := by
    have h₃ := test_linear hr hr' hn hnr hg
    rw [max_eq_left hg'.le] at h₃
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le h₃ 2) ht]
  rw [← mul_div_assoc]
  linarith only [hu,h₂,hc]

theorem total_budget (hr : 0 < r) (hr' : r ≤ 1/2) (h : regime r n a)
    (hA : 1 ≤ A) (ht : 0 ≤ θ) :
    ∀ᶠ L : ℕ in atTop, Even (L+4) →
    ∀ (u v : Site L → ℝ) (ρ g : ℝ),
    (∀ p, 0 ≤ u p) → (∀ p, u p ≤ u 0) → (∀ p, 0 ≤ v p) →
    block L u = ρ → block L (fun p => gamma p*u p) = g → block L v ≤ 3*g/4 →
    (∀ p, 0 < weightP p → 0 < gamma p →
      (weightP p*u p^2)^2 ≤ shape r A (gamma p)*u p*weightP p*v p+4*θ^2*v p^2) →
    ρ+slope r n*(g-ρ*(1-r)) ≤
      (test r n 1+3*test r n (1/3))*(u 0/volume L) +
      price r*(3*g/4)+cost r A a*a+θ/(2*price r)*(9/8) := by
  filter_upwards [selected_integral hr h,three_estimates] with L hi hq he u v ρ g
    hu hz hv hρ hg hb hd
  have ht' := block_le L fun p => mode_budget hr hr' h hA ht he p (hu p) (hz p) (hv p) (hd p)
  have h₀ : block L (fun p => (1+slope r n*(gamma p-(1-r)))*u p) =
      ρ+slope r n*(g-ρ*(1-r)) := by
    rw [← hg,← hρ,← avg_mul' u,← avg_sub,← avg_mul,← avg_add]
    exact avg_congr fun _ => by ring
  have h₁ : block L (fun p => cornersPay r n p*u 0) =
      (test r n 1+3*test r n (1/3))*(u 0/volume L) := by
    rw [block_formula,← Finset.sum_mul,cornersPay_sum,mul_div_assoc]
  rw [h₀,avg_add,avg_add,avg_add,h₁,avg_mul,avg_mul,avg_mul,avg_mul] at ht'
  have hp := price_pos hr'
  have ha := cost_nn hr hA h.pos
  have h₃ : 9*block L (fun p => max (gamma p) 0^2/weightP p) ≤ 9/8 :=
    by linarith [(hq he).2.2]
  exact ht'.trans (add_le_add (add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_left hb hp.le) _) (mul_le_mul_of_nonneg_left (hi he) ha))
    (mul_le_mul_of_nonneg_left h₃ (by positivity)))

end CubicXY.Test
