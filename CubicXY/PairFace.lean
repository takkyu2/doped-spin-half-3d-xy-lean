module

public import CubicXY.TwoEntropy

/-! The joint equilibrium face without any symmetry restriction. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {t T μ : ℝ} {L k : ℕ} {ω η : State} {m : Table (Site L)}

variable {r p q : Table Layers}

def pairEnergy (t μ : ℝ) (r : Table Layers) :=
  densityEnergy t μ (marginal r false) + densityEnergy t μ (marginal r true)

def Paired (t T μ : ℝ) (r : Table Layers) :=
  Stationary layers r ∧ 2 * hotPressure t T μ ≤ T * twoS r - pairEnergy t μ r

theorem pair_energy_cont (t μ : ℝ) : Continuous (pairEnergy t μ) :=
  ((continuous_densityEnergy t μ).comp (continuous_relabel _)).add
    ((continuous_densityEnergy t μ).comp (continuous_relabel _))

theorem pair_test_iff (hT : 0 < T) (t μ : ℝ) :
    Paired t T μ r ↔ Stationary layers r ∧
      ∀ (k : ℕ) (A : Op (Site k × Bool)), A.IsHermitian →
        2 * hotPressure t T μ ≤
        T * (2 * Real.log 2 - (1/volume k) * twoCost A r) - pairEnergy t μ r := by
  constructor
  · intro h
    exact ⟨h.1,fun _ _ ha => h.2.trans (sub_le_sub (mul_le_mul_of_nonneg_left (bound_two h.1.1 ha) hT.le) le_rfl)⟩
  · rintro ⟨h,hh⟩
    refine ⟨h,?_⟩
    by_contra! hu
    obtain ⟨k,A,ha,hl⟩ := find_two h.1
      (show twoS r < (2 * hotPressure t T μ + pairEnergy t μ r)/T from
        (lt_div_iff₀ hT).mpr (by linarith))
    rw [lt_div_iff₀ hT] at hl
    linarith [hh k A ha]

theorem compact_pair (hT : 0 < T) (t μ : ℝ) : IsCompact {r | Paired t T μ r} := by
  simp only [pair_test_iff hT,Set.ofPred_and,Set.ofPred_forall]
  refine (stationary_compact layers).inter_right
    (isClosed_iInter fun k => isClosed_iInter fun A => isClosed_iInter fun _ => ?_)
  exact isClosed_le continuous_const
    ((continuous_const.mul (continuous_const.sub (continuous_const.mul (twoCost_cont A)))).sub
      (pair_energy_cont t μ))

theorem pair_upper_bound (h : Stationary layers r) (hT : 0 < T) (t μ : ℝ) :
    T * twoS r - pairEnergy t μ r ≤ 2 * hotPressure t T μ := by
  have ha := variational hT t μ (h.marginal false)
  have hb := variational hT t μ (h.marginal true)
  unfold score at ha hb
  unfold pairEnergy
  linarith [mul_le_mul_of_nonneg_left (two_upper h) hT.le]

theorem Paired.split (h : Paired t T μ r) (hT : 0 < T) (hp : Stationary layers p)
    (hq : Stationary layers q) (hm : Mid r p q) :
    Paired t T μ p ∧ Paired t T μ q := by
  have he : pairEnergy t μ r = (pairEnergy t μ p + pairEnergy t μ q)/2 := by
    have hf (b) : Mid (marginal r b) (marginal p b) (marginal q b) := fun _ => hm _
    rw [pairEnergy,(hf _).energy,(hf _).energy,pairEnergy,pairEnergy]
    ring
  have hs := mul_le_mul_of_nonneg_left (two_mid h.1 hp hq hm) hT.le
  refine ⟨⟨hp,?_⟩,⟨hq,?_⟩⟩
  · linarith [h.2,pair_upper_bound hq hT t μ]
  · linarith [h.2,pair_upper_bound hp hT t μ]

theorem product_pair (hT : 0 < T) (h : Equilibrium t T μ ω) (k : Equilibrium t T μ η) :
    Paired t T μ (productState ω η) := by
  refine ⟨product_stationary h.1 k.1,?_⟩
  simp only [pairEnergy,marginal,product_layer h.1.1.valid k.1.1.valid,ite_true,
    Bool.false_eq_true,ite_false]
  have ha := h.pressure hT
  have hb := k.pressure hT
  unfold score at ha hb
  linarith [mul_le_mul_of_nonneg_left (two_product h.1 k.1) hT.le]

theorem Paired.eqm (h : Paired t T μ r) (hT : 0 < T) (b : Bool) :
    Equilibrium t T μ (marginal r b) := by
  refine ⟨h.1.marginal b,fun η hη => (variational hT _ _ hη).trans ?_⟩
  have ha := variational hT t μ (h.1.marginal false)
  have hb := variational hT t μ (h.1.marginal true)
  have hc := h.2
  unfold score at ha hb ⊢
  unfold pairEnergy at hc
  cases b <;> linarith [mul_le_mul_of_nonneg_left (two_upper h.1) hT.le]

/- The extraction by an extreme point follows the argument in Fold. -/
theorem pair_witness (hT : 0 < T) (h : Equilibrium t T μ ω) (k : Equilibrium t T μ η)
    {w : Word Cell} (hne : ω w ≠ η w) :
    ∃ r, Paired t T μ r ∧ ErgodicTable layers r ∧ difference w r ≠ 0 := by
  let r := productState ω η
  let z := conj (ω w - η w)
  let f (p : Table Layers) := (z * difference w p).re
  have hc : Continuous f := by unfold f difference marginal pull; fun_prop
  have ha (p q u) (hm : Mid u p q) : f u = (f p + f q)/2 := by
    unfold f difference marginal pull
    rw [hm,hm]
    simp
    ring
  obtain ⟨p,hp,he,hm⟩ := peak (compact_pair hT t μ) (product_pair hT h k) hc ha
  have hv : 0 < f r := by
    have hw : difference w r = ω w - η w := by
      simp only [difference,r,marginal,product_layer h.1.1.valid k.1.1.valid,ite_true,
        Bool.false_eq_true,ite_false]
    rw [show f r = (z * difference w r).re from rfl,hw,show z = conj (ω w - η w) from rfl,Complex.conj_mul',
      ← Complex.ofReal_pow,Complex.ofReal_re]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  refine ⟨p,hp,⟨hp.1,?_⟩,?_⟩
  · intro u v hu hv' hmid
    obtain ⟨hu',hv''⟩ := Paired.split hp hT hu hv' hmid
    exact hm _ hu' _ hv'' hmid
  · intro hz
    have hb : 0 < f p := hv.trans_le he
    simp [f,hz] at hb

end CubicXY.Heat
