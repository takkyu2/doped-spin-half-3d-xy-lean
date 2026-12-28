module

public import CubicXY.LeastBranch

/-! Conjugation of the bond phase and parity of the exact ground free energies. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

variable {X : Type} [Fintype X] {L : ℕ}

def bar (v : Wave X) : Wave X := fun i => conj (v i)

theorem bar_mass (v : Wave X) : mass (bar v) = mass v := by simp [mass,bar]

theorem bar_allowed {q : Option ℕ} {v : Wave (Site L)} (h : allowed q v) : allowed q (bar v) :=
  fun n hn i hi => h n hn i (fun hz => hi (by simp [bar,hz]))

theorem bar_hop (v : Wave X) (x y : X) :
    ev (bar v) (hop x y) = conj (ev v (hop x y)) := by
  simp [ev,bar,hop,Matrix.mulVec,dotProduct,Matrix.mul_apply,ladder,map_sum,apply_ite (starRingEnd ℂ)]

theorem bar_phase (t μ : ℝ) (v : Wave (Site L)) (k : Axis) (s : ℝ) :
    ev (bar v) (phaseH t μ L k (-s)) = conj (ev v (phaseH t μ L k s)) := by
  simp only [phaseH,hamiltonian,current,stress,bond,ev_sum,ev_add,ev_sub,ev_smul,ev_adjoint,
    bar_hop,map_sum,map_mul,map_add,map_neg,map_sub,Real.sin_neg,Real.cos_neg,
    Complex.ofReal_neg,Complex.conj_ofReal,Complex.conj_I,starRingEnd_self_apply]
  ring

theorem even_free (t μ : ℝ) (L : ℕ) (q : Option ℕ) (k : Axis) (s : ℝ) :
    groundFree t μ L q k (-s) = groundFree t μ L q k s := by
  unfold groundFree
  congr 1
  ext z
  constructor
  · rintro ⟨v,hv,hu,rfl⟩
    refine ⟨bar v,bar_allowed hv,(bar_mass _).trans hu,?_⟩
    simpa only [neg_neg,Complex.conj_re] using congrArg Complex.re (bar_phase t μ v k (-s)).symm
  · rintro ⟨v,hv,hu,rfl⟩
    exact ⟨bar v,bar_allowed hv,(bar_mass _).trans hu,by rw [bar_phase,Complex.conj_re]⟩

end CubicXY
