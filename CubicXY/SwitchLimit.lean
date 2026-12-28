module

public import CubicXY.MirrorHop

/-! The strip exchange preserves the variational optimum in the limit. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {l d u : ℕ → ℕ} {m : ∀ i, Table (Site (l i))} {z : ∀ i, Site (l i)}
  {a : ℕ → Axis} {ω : State} {r : Table Layers}

/-- Either a ground limit or a sequence attaining the thermal pressure. -/
structure OptimalBoxes (l : ℕ → ℕ) (m : ∀ i, Table (Site (l i))) (ω : State) : Prop where
  large : Tendsto l atTop atTop
  uniform : ∀ i, Homogeneous (m i)
  single : ∀ i, NoSingle (m i)
  localLimit : Tendsto (fun i => periodic (m i)) atTop (𝓝 ω)
  optimum : (∃ t μ, 0 < t ∧ μ ∈ band t ∧ Minimizes t μ ω) ∨
    (∃ t T μ, 0 < T ∧ T ≤ t ∧
      Tendsto (fun i => value t T μ (m i)) atTop (𝓝 (hotPressure t T μ)))

theorem OptimalBoxes.comp (h : OptimalBoxes l m ω) (hu : Tendsto u atTop atTop) :
    OptimalBoxes (l ∘ u) (fun i => m (u i)) ω := by
  refine ⟨h.large.comp hu,fun i => h.uniform _,fun i => h.single _,h.localLimit.comp hu,?_⟩
  rcases h.optimum with ho | ⟨t,T,μ,hT,ht,he⟩
  · exact Or.inl ho
  exact Or.inr ⟨t,T,μ,hT,ht,he.comp hu⟩

def exchangeTable (m : ∀ i, Table (Site (l i))) (z : ∀ i, Site (l i))
    (a : ℕ → Axis) (d : ℕ → ℕ) (i : ℕ) := periodicPair (switched (m i) (z i) (a i) (d i))

theorem cutRate_vanish (hd : Tendsto d atTop atTop) (he : ∀ i, d i ≤ l i + 4)
    (a : ℕ → Axis) (j : Axis) :
    Tendsto (fun i => cutRate (d i) (component (project (l i) (step j)) (a i))) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => cutRate_nn _ _) ?_
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hd) (a:=(2:ℝ)))
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with i hi
  exact cutRate_step hi (he i) _ _

theorem OptimalBoxes.energy (h : OptimalBoxes l m ω) (hd : Tendsto d atTop atTop)
    (he : ∀ i, d i ≤ l i + 4) (hr : Tendsto (exchangeTable m z a d) atTop (𝓝 r))
    (t μ : ℝ) (b : Bool) :
    densityEnergy t μ (marginal r b) = densityEnergy t μ ω := by
  have hh (x : Cell) (hx : Tendsto
      (fun i => cutRate (d i) (component (project (l i) x) (a i))) atTop (𝓝 0)) :
      corr (marginal r b) 0 x = corr ω 0 x := by
    have hl := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x:=(1:ℝ))).sub hx)).mul
        (tendsto_pi_nhds.mp h.localLimit [(0,true),(x,false)])
    simp only [sub_zero,Complex.ofReal_one,one_mul] at hl
    apply tendsto_nhds_unique (tendsto_pi_nhds.mp hr [((0,b),true),((x,b),false)])
    exact hl.congr' (Eventually.of_forall fun i => (switched_same (h.uniform i)
      (h.single i) (z i) (a i) (d i) b x).symm)
  have hz := hh 0 (by simp [component])
  have hs (j : Axis) := hh (step j) (cutRate_vanish hd he a j)
  change (marginal r b) [(0,true),(0,false)] = ω [(0,true),(0,false)] at hz
  simp only [densityEnergy,rho,hs,hz]

theorem OptimalBoxes.reflect (h : OptimalBoxes l m ω) (hd : Tendsto d atTop atTop)
    (he : ∀ i, d i ≤ l i + 4) (hr : Tendsto (exchangeTable m z a d) atTop (𝓝 r)) :
    Reflected r := by
  have hk (i : ℕ) := switched_ok (h.uniform i) (z i) (a i) (d i)
  rcases h.optimum with ⟨t,μ,ht,hμ,ho⟩ | ⟨t,T,μ,hT,ht,ho⟩
  · have hs := PairInvariant.stationary h.large hk hr
    refine reflect_cold ⟨hs,fun b => ⟨hs.marginal b,?_⟩⟩ ht hμ
    rw [h.energy hd he hr]
    exact ho.2
  refine reflect_hot (μ:=μ) (PairInvariant.at_limit h.large hk hr hT
    (v:=fun i => value t T μ (m i) + densityEnergy t μ (periodic (m i)) -
      pairEnergy t μ (exchangeTable m z a d i) / 2) ?_ ?_) hT ht
  · have hl := (ho.add ((continuous_densityEnergy t μ).continuousAt.tendsto.comp h.localLimit)).sub
      (((pair_energy_cont t μ).continuousAt.tendsto.comp hr).div_const 2)
    rw [show hotPressure t T μ + densityEnergy t μ ω - pairEnergy t μ r / 2 = hotPressure t T μ by
      rw [pairEnergy,h.energy hd he hr,h.energy hd he hr]; ring] at hl
    exact hl
  · refine Eventually.of_forall fun i => ?_
    have hf := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (switched_entropy (h.uniform i) (z i) (a i) (d i)) (volume_pos (l i)).le) hT.le
    rw [mul_div_assoc] at hf
    unfold value exchangeTable
    linarith only [hf]

end CubicXY.Heat
