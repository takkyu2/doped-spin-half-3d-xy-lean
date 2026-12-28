module

public import CubicXY.SwitchLimit
public import CubicXY.Escape

/-! A distant correlation varies by a vanishing amount under any two lattice steps along one axis. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

theorem rate_difference {a b c e : ℝ} {p q : ℂ} (ha : 1/2 ≤ a)
    (hb : |b-a| ≤ e) (hc : |c-a| ≤ e) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    ‖p-q‖ ≤ 2*(‖(b:ℂ)*p - (c:ℂ)*q‖ + 2*e) := by
  have hs := norm_add_le ((b:ℂ)*p - (c:ℂ)*q) (((c:ℂ)-a)*q + ((a:ℂ)-b)*p)
  rw [show (b:ℂ)*p - (c:ℂ)*q + (((c:ℂ)-a)*q + ((a:ℂ)-b)*p) = (a:ℂ)*(p-q) by ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < a)] at hs
  have ht := norm_add_le (((c:ℂ)-a)*q) (((a:ℂ)-b)*p)
  rw [norm_mul,norm_mul,← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm a b] at ht
  simp only [Complex.ofReal_sub] at ht
  linarith only [hs,ht,mul_le_mul_of_nonneg_right ha (norm_nonneg (p-q)),
    (mul_le_of_le_one_right (abs_nonneg _) hp).trans hb,
    (mul_le_of_le_one_right (abs_nonneg _) hq).trans hc]

theorem distant_bound {m : Table (Site L)} (h : Homogeneous m) (h₀ : NoSingle m)
    (z : Site L) (a : Axis) (hd : 0 < spanCoord (component z a)) (j : Axis) :
    let v := step j
    let d := spanCoord (component z a)
    let r := periodicPair (switched m z a d)
    ‖boxPair m (z + project L v) - boxPair m (z - project L v)‖ ≤
      2*(‖mixedHop r false true v - conj (mixedHop r true false v)‖ +
        2*cutRate d (component (project L v) a)) := by
  intro v d r
  unfold r
  rw [switched_forward h h₀,switched_backward h h₀]
  refine rate_difference (cutRate_span _ hd) ?_ ?_ (boxPair_bound h _) (boxPair_bound h _)
  · rw [axis_add]
    exact cutRate_diff _ _ _
  rw [sub_eq_add_neg z,axis_add,axis_neg,← cutRate_neg d (component (project L v) a)]
  exact cutRate_diff _ _ _

variable {l d : ℕ → ℕ} {m : ∀ i, Table (Site (l i))} {z : ∀ i, Site (l i)}
  {a : ℕ → Axis} {ω : State} {r : Table Layers}

theorem OptimalBoxes.cross_limit (h : OptimalBoxes l m ω) (hd : Tendsto d atTop atTop)
    (he : ∀ i, d i ≤ l i + 4) (z : ∀ i, Site (l i)) (a : ℕ → Axis) (j : Axis) :
    Tendsto (fun i => mixedHop (exchangeTable m z a d i) false true (step j) -
      conj (mixedHop (exchangeTable m z a d i) true false (step j))) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro v hv
  obtain ⟨p,u,hu,hr⟩ := PairInvariant.subseq (fun i => switched_ok (h.uniform (v i))
    (z (v i)) (a (v i)) (d (v i)))
  have hvu := hv.comp hu.tendsto_atTop
  have hp := (h.comp hvu).reflect (z:=fun i => z (v (u i))) (a:=a ∘ v ∘ u)
    (hd.comp hvu) (fun i => he _) hr
  have hf (b c : Bool) := tendsto_pi_nhds.mp hr [((0,b),true),((step j,c),false)]
  have hh := (hf false true).sub (continuous_star.continuousAt.tendsto.comp (hf true false))
  change Tendsto _ _ (𝓝 (mixedHop p false true (step j) - conj (mixedHop p true false (step j)))) at hh
  rw [hp _ (step_ne _),sub_self] at hh
  exact ⟨u,hh⟩

theorem OptimalBoxes.two_step (h : OptimalBoxes l m ω) (hz : Escapes l z) (j : Axis) :
    Tendsto (fun i => boxPair (m i) (z i + project (l i) (step j)) -
      boxPair (m i) (z i - project (l i) (step j))) atTop (𝓝 0) := by
  obtain ⟨a,hd⟩ := hz.axis
  have he (i : ℕ) := spanCoord_le (component (z i) (a i))
  have hv := ((h.cross_limit hd he z a j).norm.add ((cutRate_vanish hd he a j).const_mul 2)).const_mul 2
  rw [norm_zero,mul_zero,add_zero,mul_zero] at hv
  refine squeeze_zero_norm' ?_ hv
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with i hi
  exact distant_bound (h.uniform i) (h.single i) _ _ hi j

end CubicXY.Heat
