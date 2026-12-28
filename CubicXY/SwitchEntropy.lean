module

public import CubicXY.SwitchTorus

/-! Entropy of a convex average of relabelled tensor copies and its infinite volume bound. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {m : Table (Site L)} {p : Table (Site L × Bool)} {d : ℕ}

theorem pull_trial {r : Table X} (hr : r ∈ ensembles X) (f : X ↪ X) (ha : A.IsHermitian) :
    entropy r + (moment (pull f r) A).re ≤ Real.log (part A) := by
  have hi : ApartBlocks (fun _ : Unit => f) := fun i j h => False.elim (h (Subsingleton.elim i j))
  have he := pack hi hr (fun _ => rfl) ha
  rw [Fintype.card_unit,Nat.cast_one,one_mul,test,gain] at he
  linarith

theorem sum_table_moment {ι : Type} [Fintype ι] (q : ι → Table X) (c : ℝ) (A : Op X) :
    (moment (∑ i, c • q i) A).re = ∑ i, c*(moment (q i) A).re := by
  have he : moment (∑ i, c • q i) A = ∑ i, c • moment (q i) A := by
    simp only [moment,Finset.sum_apply,Pi.smul_apply,Finset.mul_sum,Finset.smul_sum,
      mul_smul_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
  rw [he,Complex.re_sum]
  simp only [Complex.smul_re,smul_eq_mul]

theorem switched_entropy (h : Homogeneous m) (z : Site L) (k : Axis) (d : ℕ) :
    2*entropy m ≤ entropy (switched m z k d) := by
  refine dual (switched_ok h z k d).1 fun A ha => ?_
  have hi (r : Coord L) := (add_le_add (product_lower h.1 h.1) le_rfl).trans
    (pull_trial (product_ensemble h.1 h.1) (switchSites z k d r) ha)
  have he := sum_le_sum (s:=univ) fun r _ => mul_le_mul_of_nonneg_left (hi r)
    (show 0 ≤ (L+4:ℝ)⁻¹ by positivity)
  rw [switched,sum_table_moment,two_mul]
  simp only [mul_add,sum_add_distrib,← Finset.sum_mul,stripe_weights,one_mul] at he
  exact he

variable {l : ℕ → ℕ} {P : ∀ i, Table (Site (l i) × Bool)} {r : Table Layers}

theorem PairInvariant.entropy_bound (hl : Tendsto l atTop atTop) (hp : ∀ i, PairInvariant (P i))
    (hr : Tendsto (fun i => periodicPair (P i)) atTop (𝓝 r)) {b : ℝ} (hb : twoS r < b) :
    ∀ᶠ i in atTop, entropy (P i) / volume (l i) < b := by
  obtain ⟨j,A,ha,hu⟩ := find_two (PairInvariant.stationary hl hp hr).1 hb
  have hv := (tendsto_const_nhds (x:=2*Real.log 2)).sub
    (((tiles_limit j).comp hl).mul ((twoCost_cont A).continuousAt.tendsto.comp hr))
  filter_upwards [hv.eventually (gt_mem_nhds hu)] with i hi
  refine lt_of_le_of_lt ?_ hi
  have ht := pack (pair_tiles (l i) j) (hp i).1 (fun u => (hp i).tile u) ha
  rw [card_pair,Nat.cast_mul,Nat.cast_ofNat] at ht
  change _ ≤ 2*Real.log 2 - _ / volume (l i) * twoCost A (periodicPair (P i))
  rw [div_le_iff₀ (volume_pos _),sub_mul,mul_comm _ (twoCost _ _),
    mul_assoc (twoCost _ _),div_mul_cancel₀ _ (volume_pos _).ne']
  unfold volume twoCost
  linarith

theorem PairInvariant.at_limit (hl : Tendsto l atTop atTop) (hp : ∀ i, PairInvariant (P i))
    (hr : Tendsto (fun i => periodicPair (P i)) atTop (𝓝 r)) (hT : 0 < T)
    {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 (hotPressure t T μ)))
    (he : ∀ᶠ i in atTop, 2*v i ≤ T * (entropy (P i)/volume (l i)) -
      pairEnergy t μ (periodicPair (P i))) : Paired t T μ r := by
  refine ⟨PairInvariant.stationary hl hp hr,?_⟩
  by_contra! hh
  obtain ⟨b,hb,hb'⟩ := exists_between hh
  have h₁ := ((hv.const_mul 2).add
    ((pair_energy_cont t μ).continuousAt.tendsto.comp hr)).div_const T
  have h₂ : (b + pairEnergy t μ r)/T <
      (2 * hotPressure t T μ + pairEnergy t μ r)/T :=
    div_lt_div_of_pos_right (by linarith) hT
  have h₃ : twoS r < (b + pairEnergy t μ r)/T := by
    rw [lt_div_iff₀ hT]; linarith
  obtain ⟨i,hi,hj,hk⟩ := (he.and ((h₁.eventually (lt_mem_nhds h₂)).and
    (PairInvariant.entropy_bound hl hp hr h₃))).exists
  apply (not_le.mpr (hk.trans hj))
  rw [div_le_iff₀ hT,Function.comp_apply]
  linarith

end CubicXY.Heat
