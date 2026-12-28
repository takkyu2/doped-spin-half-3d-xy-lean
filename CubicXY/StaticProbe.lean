module

public import CubicXY.BranchesCalc

/-! Static curvature, contact term and comparison with the frequency kernel. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

variable {X : Type} [Fintype X] {t μ ν : ℝ} {L n : ℕ} {k : Axis}
  {ψ v : Wave (Site L)} {F : ℝ → ℝ}

structure StaticProbe (t μ : ℝ) (L : ℕ) (k : Axis) (F : ℝ → ℝ)
    (ψ v : Wave (Site L)) : Prop where
  regular : TwistRegular L F
  ground : Ground t μ L ψ
  count : ∃ m, HasCount m ψ ∧ HasCount m v
  orth : br v ψ = 0
  action : shifted t μ (energy t μ L ψ) L *ᵥ v = current t L k *ᵥ ψ
  value : helicity L F =
    ((ev ψ (stress t L k)).re - 2 * (br v (current t L k *ᵥ ψ)).re) / volume L

theorem Ground.static (hg : Ground t μ L ψ) (ht : 0 < t)
    (hp : Fixed n ψ) (k : Axis) (η : ℝ) :
    ∃ v, StaticProbe t μ L k (groundFree t η L (some n) k) ψ v := by
  obtain ⟨u,e,h⟩ := hg.branch ht hp k
  have hn : n ≤ Fintype.card (Site L) := by exact_mod_cast (hp.count.bounds hg.1).2
  have hr := twist_regular L (even_free t η L (some n) k) (sector_smooth ht η k hn)
  exact ⟨deriv u 0,hr,hg,⟨n,hp.count,h.count⟩,h.orthogonal,h.vector_gap hp hg.1,
    by rw [helicity,(h.formula hp hg η).deriv]⟩

theorem Ground.free_zero (hg : Ground t μ L ψ) (k : Axis) :
    groundFree t μ L none k 0 = energy t μ L ψ := by
  apply IsLeast.csInf_eq
  refine ⟨⟨ψ,by simp [allowed],hg.1,by rw [phaseH_zero]; rfl⟩,?_⟩
  rintro _ ⟨w,_,hw,rfl⟩
  rw [phaseH_zero]
  exact hg.2 _ hw

theorem full_probe (ht : 0 < t) (μ : ℝ) (L : ℕ) (k : Axis) :
    ∃ ψ v, StaticProbe t μ L k (groundFree t μ L none k) ψ v := by
  obtain ⟨n,hn,he⟩ := winning_sector ht μ L k
  obtain ⟨ψ,hg⟩ := exists_ground t μ L
  obtain ⟨φ,hp,hu,hf⟩ := (sector_bottom ht μ k hn 0).1
  rw [phaseH_zero,← he.self_of_nhds,hg.free_zero] at hf
  have hφ : Ground t μ L φ := ⟨hu,fun w hw => hf.trans_le (hg.2 _ hw)⟩
  obtain ⟨v,hv⟩ := hφ.static ht hp k μ
  have hr := twist_regular L (even_free t μ L none k) (full_smooth ht μ L k)
  exact ⟨φ,v,hr,hφ,hv.count,hv.orth,hv.action,
    by rw [← hv.value,helicity,helicity,he.deriv.deriv_eq]⟩

theorem stress_ev (t : ℝ) (k : Axis) (ψ : Wave (Site L)) :
    (ev ψ (stress t L k)).re = 2*t*(ev ψ (∑ x, bond L x k)).re := by
  simp only [stress,Finset.sum_add_distrib,← Matrix.conjTranspose_sum,ev_smul,ev_add,
    ev_adjoint,real_mul_re,Complex.add_re,Complex.conj_re]
  ring

theorem StaticProbe.nonneg (h : StaticProbe t μ L k F ψ v) (ht : 0 < t) :
    0 ≤ helicity L F := by
  have hi : UniformWave ψ := h.ground.invariant ht
  have he := h.ground.toField.optical_bound ht.le le_rfl hi k 0 _ h.orth
  rw [gap_zero_field,← br_ev,h.action] at he
  rw [h.value,stress_ev,hi.total_bond]
  refine div_nonneg ?_ (volume_pos L).le
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,one_mul,mul_zero,zero_mul] at he
  linarith

theorem kernel_vs_static {H : Op X} (hh : H.IsHermitian) (hn : ∀ i, 0 ≤ hh.eigenvalues i)
    (hp : ∀ w, 0 ≤ (ev w H).re) (hν : 0 < ν) (v : Wave X) :
    (ev (H *ᵥ v) (filterOp H ν)).re ≤ (br v (H *ᵥ v)).re := by
  let w := filterOp H ν *ᵥ H.mulVec v
  have hw : (ev w H).re ≤ (br w (H *ᵥ v)).re := by
    rw [br_re_flip]
    exact filter_energy hh hn hν _
  have he := hp (v-w)
  rw [← br_ev,Matrix.mulVec_sub,sub_br,br_sub,br_sub,Complex.sub_re,Complex.sub_re,
    Complex.sub_re,br_symm hh v w,br_ev w] at he
  change (br (H *ᵥ v) w).re ≤ _
  rw [br_re_flip]
  linarith

theorem StaticProbe.kubo (h : StaticProbe t μ L k F ψ v) (hν : 0 < ν) :
    helicity L F ≤ CubicXY.kubo t μ k ν L ψ := by
  have hg := h.ground.toField
  have he := kernel_vs_static (gap_hermitian _ _ _ _ _) hg.nonneg hg.lower hν v
  rw [gap_zero_field,h.action] at he
  rw [h.value,stress_ev]
  apply div_le_div_of_nonneg_right _ (volume_pos _).le
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left he (by norm_num))

end CubicXY
