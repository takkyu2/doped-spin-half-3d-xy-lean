module

public import CubicXY.ModeGates

/-! Both transfer directions and all momenta separate in the thermal quadratic form. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

def exchangeMode (p : Site L) := interlayer (bMode p)

theorem link_decomp (p : Site L) : linkP p = exchangeMode p + (exchangeMode p)ᴴ := by
  rw [exchangeMode,interlayer_adjoint,interlayer,stack,stack,linkP,Fintype.sum_bool]
  simp only [atLayer,extend_adj,Bool.not_true,Bool.not_false]
  have he := (layers_comm (bMode p) (bMode p)ᴴ).eq
  rw [extend_adj] at he
  rw [add_comm,he]

def pairedGen (t T μ : ℝ) (L : ℕ) := lift2 (gen t T μ L)

def doubleLevels (t T μ : ℝ) (L : ℕ) : Levels (pairedGen t T μ L) :=
  Classical.choice (pair_levels (gen_herm _ _ _ _) (gen_comm _ _ _ _))

theorem dagger_character {U : Op X} {z : ℂ} (ha : act U A = z • A) :
    act U Aᴴ = conj z • Aᴴ := by rw [act_adj,ha,conjTranspose_smul,Complex.star_def]

theorem parallel_zero (t T μ : ℝ) (p r : Site L) :
    action (pairedGen t T μ L) none (exchangeMode p) (exchangeMode r) = 0 ∧
      action (pairedGen t T μ L) none (exchangeMode p)ᴴ (exchangeMode r)ᴴ = 0 := by
  have hu := spin_unit (Site L) Complex.norm_I
  have hh := stack_preserves hu (spin_gen Complex.norm_I t T μ L)
  have he (p : Site L) := interlayer_act (spin_mode Complex.norm_I p)
  have s := doubleLevels t T μ L
  constructor
  · exact s.separate (gate_stack hu) hh (by norm_num) (he p) (he r)
  · exact s.separate (gate_stack hu) hh (by norm_num) (dagger_character (he p))
      (dagger_character (he r))

theorem mixed_zero (t T μ : ℝ) {p r : Site L} (hn : p ≠ r) :
    action (pairedGen t T μ L) none (exchangeMode p)ᴴ (exchangeMode r) = 0 := by
  obtain ⟨x,hx⟩ := not_forall.mp (mt eq_of_tone hn)
  have hu := shift_unit x
  have hh := stack_preserves hu (shift_gen x t T μ)
  have he (p : Site L) := interlayer_act (shift_mode x p)
  refine (doubleLevels t T μ L).separate (gate_stack hu) hh ?_
    (dagger_character (he p)) (he r)
  simp only [starRingEnd_self_apply]
  intro h
  have hn : conj (tone p x) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    simp
  exact hx (mul_left_cancel₀ hn
    ((tone_conj p x).trans h.symm))

theorem link_cross (t T μ : ℝ) (p r : Site L) :
    action (pairedGen t T μ L) none (linkP p) (linkP r) =
      if p = r then 2*susceptibility (pairedGen t T μ L) (exchangeMode p) else 0 := by
  obtain ⟨h₁,h₂⟩ := parallel_zero t T μ p r
  rw [link_decomp,link_decomp,action_expand,h₁,h₂,(doubleLevels t T μ L).symmetric
    (exchangeMode p) (exchangeMode r)ᴴ]
  by_cases hp : p = r
  · subst r; rw [ite_eq_left rfl,zero_add,add_zero,two_mul]; rfl
  rw [ite_eq_right hp,mixed_zero t T μ hp,mixed_zero t T μ (Ne.symm hp)]
  ring

end CubicXY.Heat
