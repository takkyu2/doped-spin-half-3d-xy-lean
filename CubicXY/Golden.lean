module

public import CubicXY.LieStep
public import CubicXY.TraceBall

/-! Dyadic upper trace products by repeated reflection. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {X : Type} [Fintype X] {A B C : Op X} {a b c : ℝ} {n : ℕ}

theorem flow_sum (A : Op X) (a b : ℝ) :
    flow A (a+b) = flow A a * flow A b := by
  rw [flow,add_smul,Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _)]
  rfl

theorem flow_herm (h : A.IsHermitian) (a : ℝ) : (flow A a).IsHermitian := by
  rw [IsHermitian,flow,← Matrix.exp_conjTranspose,conjTranspose_smul,h.eq,star_trivial]

theorem gauge_herm (n : ℕ) (h : A.IsHermitian) :
    gauge n A = (A^periods n).trace.re := by
  rw [gauge,h.eq,← sq,← pow_mul,periods,pow_succ']

theorem cyclic_square (n : ℕ) (ha : A.IsHermitian) (hb : B.IsHermitian) :
    gauge (n+1) (A * B) = ((A^2*B^2)^periods n).trace.re := by
  rw [gauge_pair,ha.eq,hb.eq,sq,sq]
  rfl

def splitTrace (A B : Op X) (n : ℕ) :=
  ((flow A (periods n : ℝ)⁻¹ * flow B (periods n : ℝ)⁻¹)^periods n).trace.re

theorem flow_two (A : Op X) (n : ℕ) :
    (flow A (periods (n+1) : ℝ)⁻¹)^2 = flow A (periods n : ℝ)⁻¹ := by
  rw [sq,← flow_sum,periods_dbl,Nat.cast_mul,Nat.cast_ofNat]
  have hp : (0:ℝ) < periods n := by exact_mod_cast periods_pos n
  congr 1
  field_simp
  ring

theorem split_down (ha : A.IsHermitian) (hb : B.IsHermitian) :
    Antitone (splitTrace A B) := by
  refine antitone_nat_of_succ_le fun n => ?_
  unfold splitTrace
  refine ((dyadic _).1 _).trans_eq ?_
  rw [cyclic_square _ (flow_herm ha _) (flow_herm hb _),flow_two,flow_two]

theorem periods_limit : Tendsto periods atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)).comp
    (tendsto_atTop_mono (f := id) (g := fun n : ℕ => n+1) (fun _ => Nat.le_succ _) tendsto_id)

theorem golden (ha : A.IsHermitian) (hb : B.IsHermitian) (n : ℕ) :
    part (A+B) ≤ splitTrace A B n := by
  have hc : Continuous (fun A : Op X => A.trace.re) := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply]
    fun_prop
  have ht : Tendsto (splitTrace A B) atTop (𝓝 (part (A+B))) :=
    hc.continuousAt.tendsto.comp ((lie_limit A B).comp periods_limit)
  exact le_of_tendsto ht ((eventually_ge_atTop n).mono fun _ h => split_down ha hb h)

end CubicXY.Heat
