module

public import CubicXY.MirrorHop
public import CubicXY.GrandDecay

/-! A pointwise lower bound from the antisymmetric mode of two identical copies. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {r : Table Layers} {ω : State} {z : Cell}

/-- The even matrix elements needed on a two-site set. -/
def PositivePairs (r : Table Layers) := ∀ (f : Bool ↪ Cell) (a b : Row Bool),
  totalN a = totalN b → parity a = parity b → 0 ≤ (localAmp r f a b).re

open Tile

theorem pipe_positive (hr : Valid r) (hp : PositivePairs r) (f : Bool ↪ Cell) :
    0 ≤ (moment (face r f) ((pipeAt false Tile.s)ᴴ * pipeAt true Tile.s)).re := by
  have h (a b i j : Tile) (hn : totalN (domino a b) = totalN (domino i j))
      (he : parity (domino a b) = parity (domino i j)) :
      0 ≤ (moment (face r f) (onSite false (ket a i) * onSite true (ket b j))).re := by
    let k := Function.Embedding.refl Bool
    change 0 ≤ (moment (face r f) (onSite (k false) _ * onSite (k true) _)).re
    rw [site_pair k _ _ _ _ (ensemble_family (face_ensemble hr f)),face_pull hr]
    exact hp _ _ _ hn he
  rw [pipe_expand,moment_sum,Complex.re_sum]
  refine sum_nonneg fun i _ => ?_
  rw [moment_sum,Complex.re_sum]
  refine sum_nonneg fun j _ => ?_
  cases i <;> cases j <;> simp only [edgePipe,Bool.false_eq_true,ite_false,ite_true] <;>
    apply h <;> simp [totalN,tileN,parity,signS]

theorem same_cross (hr : Valid r) (hp : PositivePairs r) (hz : 0 ≠ z) :
    (mixedHop r false true z + mixedHop r true false z).re ≤
    (mixedHop r false false z + mixedHop r true true z).re := by
  have he := pipe_positive hr hp (pairEmb hz)
  have hd := fold_duplex false true
  have hc := fold_cross false true
  simp only [duplex,crossover,Fintype.sum_bool,fold_add,Bool.not_true,Bool.not_false,conduct] at hd hc
  simp only [← face_hop hr hz]
  have h₁ := congrArg (moment (face r (pairEmb hz))) hd
  have h₂ := congrArg (moment (face r (pairEmb hz))) hc
  simp only [moment_add,moment_sub] at h₁ h₂
  rw [add_comm,add_comm (moment _ (foldOp (hop (false,false) (true,false)))),h₁,h₂,
    Complex.add_re,Complex.sub_re]
  linarith only [he]

theorem amplitude_floor (h : TI ω) (hp : PositivePairs (productState ω ω)) (hz : 0 ≠ z) :
    ‖amplitude ω‖^2 ≤ (corr ω 0 z).re := by
  have hs := h.2 z [(0,false)]
  simp only [relabel_cons,relabel_nil,add_zero] at hs
  have he := same_cross (product_stationary h h).1 hp hz
  change (ω [(0,true)] * ω [(z,false)] + ω [(z,false)] * ω [(0,true)]).re ≤
    (corr ω 0 z * ω [] + ω [] * corr ω 0 z).re at he
  rw [h.1.valid.unit,mul_one,one_mul,hs,creation_amplitude h.1,
    ← show amplitude ω = ω [(0,false)] from rfl,Complex.conj_mul',Complex.mul_conj',
    Complex.add_re,Complex.add_re] at he
  simp only [← Complex.ofReal_pow,Complex.ofReal_re] at he
  linarith

theorem cold_floor (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) (hz : 0 ≠ z) :
    condensate ω ≤ (corr ω 0 z).re := by
  obtain ⟨η,hη⟩ := extreme_exists t μ
  have ha := neutral_agreement ht hμ
  rw [ha.corr_eq h hη.1,ha.condensate_eq h hη.1,hη.condensed]
  exact amplitude_floor hη.1.1 ((product_joint hη.1 hη.1).even_nonneg ht hμ) hz

theorem hot_floor (hT : 0 < T) (ht : T ≤ t) (μ : ℝ) (hz : 0 ≠ z) :
    condensate (hotState t T μ) ≤ (corr (hotState t T μ) 0 z).re := by
  have h := hot_eqm hT ht μ
  obtain ⟨r,hr,he⟩ := paired_extreme hT h
  have k := hr.eqm hT false
  have ha := corr_eq hT ht h k
  have hl := sample_converges (long_range hT ht μ)
  rw [ha] at hl ⊢
  have hv := tendsto_nhds_unique hl (phase_sample he)
  rw [Complex.ofReal_injective hv]
  exact amplitude_floor k.1 ((product_pair hT k k).even_nonneg hT ht) hz

end CubicXY.Heat
