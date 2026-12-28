module

public import CubicXY.HotClipping

/-! Identifying a cofinite correlation limit by a two-copy extreme state. -/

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

theorem paired_extreme (hT : 0 < T) (h : Equilibrium t T μ ω) :
    ∃ r, Paired t T μ r ∧ ErgodicTable layers r := by
  obtain ⟨p,hp,_,hm⟩ := peak (compact_pair hT t μ) (product_pair hT h h)
    (f := fun _ => 0) continuous_const (fun _ _ _ _ => by norm_num)
  refine ⟨p,hp,⟨hp.1,?_⟩⟩
  intro u v hu hv hmid
  obtain ⟨hu',hv'⟩ := Paired.split hp hT hu hv hmid
  exact hm _ hu' _ hv' hmid

theorem corr_eq (hT : 0 < T) (ht : T ≤ t) {η : State}
    (h : Equilibrium t T μ ω) (k : Equilibrium t T μ η) : corr ω = corr η := by
  funext x y
  exact agree hT ht h k [(x,true),(y,false)] rfl

theorem phase_sample {r : Table Layers} (he : ErgodicTable layers r) :
    Tendsto (fun L => sample L (corr (marginal r false) 0)) atTop
      (𝓝 ((‖amplitude (marginal r false)‖^2 : ℝ):ℂ)) := by
  let η := marginal r false
  have hs := he.cluster [((0,false),true)] [((0,false),false)]
  have hh (x : Cell) :
      r ([((0,false),true)] ++ layers.word x [((0,false),false)]) = corr η 0 x := by
    simp [Shifts.word,layers,η,marginal,corr,layer]
    rfl
  have hv : r [((0,false),true)] * r [((0,false),false)] = ((‖amplitude η‖^2:ℝ):ℂ) := by
    change η [(0,true)] * η [(0,false)] = _
    have hi : TI η := he.1.marginal false
    rw [creation_amplitude hi.1,
      ← show amplitude η = η [(0,false)] from rfl,Complex.conj_mul',Complex.ofReal_pow]
  simp only [hh,hv] at hs
  exact hs

theorem identify (hT : 0 < T) (ht : T ≤ t) (h : Equilibrium t T μ ω)
    {z : ℝ} (hz : Tendsto (corr ω 0) cofinite (𝓝 (z:ℂ))) : z = condensate ω := by
  obtain ⟨r,hr,he⟩ := paired_extreme hT h
  have k := hr.eqm hT false
  have ha := corr_eq hT ht h k
  rw [ha] at hz
  have hl := phase_sample he
  have hv := tendsto_nhds_unique (sample_converges hz) hl
  have hc : condensate ω = condensate (marginal r false) := by
    simp only [condensate,window,ha]
  rw [hc,Complex.ofReal_injective hv]
  refine le_antisymm (amplitude_le k.1) ?_
  have hu := re_limit hl
  simp only [sample_re,← step_window k.1,Complex.ofReal_re] at hu
  exact ge_of_tendsto hu (Eventually.of_forall fun L =>
    condensate_le k.1 (F := Finset.univ.map (liftSite L)) Finset.univ_nonempty.map)

end CubicXY.Heat
