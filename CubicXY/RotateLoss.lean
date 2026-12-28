module

public import CubicXY.EventBound
public import CubicXY.CoreReach

/-! Trace loss under changes of basis, offsets and duplication. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset
open scoped ComplexOrder

variable {X Y : Type} [Fintype X] [Fintype Y] {L k : ℕ}
  {f : X ↪ Cell} {j : X ↪ Site k} {z : Cell} {t T μ : ℝ} {r : Table Layers}

open scoped Matrix.Norms.Operator

variable {A U : Op X} {m : Table X}

theorem act_exp (hu : IsGate U) (A : Op X) :
    act U (NormedSpace.exp A) = NormedSpace.exp (act U A) := by
  let g : Op X →+* Op X := { toFun := act U, map_one' := hu.one, map_zero' := by simp [act], map_add' := act_add U, map_mul' := hu.act_mul }
  have hc : Continuous g := by
    change Continuous (fun B : Op X => Uᴴ * B * U)
    fun_prop
  exact NormedSpace.map_exp g hc A

theorem part_act (hu : IsGate U) (A : Op X) : part (act U A) = part A := by
  rw [part,part,← act_exp hu,act,Matrix.trace_mul_cycle,hu.rev,one_mul]

theorem entropy_act_le (hm : m ∈ ensembles X) (hu : IsGate U) :
    entropy m ≤ entropy (basisChange m U) := by
  refine dual (changed_ensemble hm hu) fun A h => ?_
  rw [basisChange_moment,← part_act hu A]
  exact upper hm (by rw [IsHermitian,← act_adj,h.eq])

theorem entropy_fold (p : Table (X × Bool)) (hp : p ∈ ensembles (X × Bool)) :
    entropy (folded p) = entropy p := by
  apply le_antisymm _ (entropy_act_le hp (mixers_unit _).adj)
  have h : entropy (folded p) ≤ entropy (physical (folded p)) :=
    entropy_act_le (folded_ensemble hp) (mixers_unit _)
  rwa [physical_folded (ensemble_family hp)] at h

theorem loss_offset (hm : m ∈ ensembles X) (ha : A.IsHermitian) (c : ℝ) :
    loss m (A + (c:ℂ) • 1) ≤ loss m A := by
  have h : Real.log (part (A + (c:ℂ) • 1)) ≤ Real.log (part A) + c := by
    refine part_le (ha.add (by simp [IsHermitian])) ha fun ψ hψ => ?_
    rw [ev_add,ev_smul,ev_one,hψ]
    simp
  have he : moment m 1 = 1 := by
    rw [← wordOp_nil,(show Rep m from ensemble_family hm).word,ensemble_empty hm]
  rw [loss,loss,moment_add,moment_smul,he,mul_one,Complex.add_re,Complex.ofReal_re]
  linarith

theorem doubled_part (ha : A.IsHermitian) :
    Real.log (part (lift2 A)) = 2 * Real.log (part A) := by
  have h : ApartBlocks (layer X) := fun _ _ hij _ _ e => hij (congrArg Prod.snd e)
  have hd : gain (lift2 A) = ∑ _b : Bool, gain A :=
    (gain_many h (fun _ => A) (fun _ => ha) univ).2
  rw [Fintype.sum_bool,gain,gain,card_pair,Nat.cast_mul,Nat.cast_ofNat] at hd
  linarith

theorem twice_loss (p : Table (Site L × Bool)) (hp : p ∈ ensembles (Site L × Bool)) :
    loss (folded p) (twice t T μ L) ≤
      2 * Real.log (part (gen t T μ L)) - entropy p - (moment p (lift2 (gen t T μ L))).re := by
  have h : (foldOp (lift2 (gen t T μ L))).IsHermitian := by
    rw [IsHermitian,← fold_adj,← lift2_adj,(gen_herm t T μ L).eq]
  refine (loss_offset (folded_ensemble hp) h _).trans ?_
  rw [loss,entropy_fold _ hp,folded_moment,unfold_fold,foldOp,part_act (mixers_unit _),
    doubled_part (gen_herm _ _ _ _)]

end CubicXY.Heat
