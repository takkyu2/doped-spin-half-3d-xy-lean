module

public import CubicXY.ColdReality
public import CubicXY.SwitchPairs

/-! Cross-layer reflection for two distant copies. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {r : Table Layers} {z : Cell}

theorem hop_total (x y : X × Bool) (a b : Row X)
    (hn : totalN a ≠ totalN b) : foldOp (hop x y) (bits X a) (bits X b) = 0 := by
  have he := comm_num_word [(x,true),(y,false)]
  rw [hop_word,show diff [(x,true),(y,false)] = 0 by rfl,Int.cast_zero,zero_smul,sub_eq_zero] at he
  have hu := congrArg foldOp he
  rw [fold_mul,fold_mul,fold_number] at hu
  have hf := congrArg (fun A : Op (X × Bool) => A (bits X a) (bits X b)) hu
  simp only [rowDiag,Matrix.diagonal_mul,Matrix.mul_diagonal,Function.comp_apply,
    Equiv.symm_apply_apply] at hf
  have hz : (totalN a : ℂ) - totalN b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  rw [mul_comm _ (totalN b : ℂ),← sub_eq_zero,← sub_mul] at hf
  exact (mul_eq_zero.mp hf).resolve_left hz

theorem twin_hop (x y : X) :
    Twin (foldOp (hop (x,true) (y,false))) (foldOp (hop (x,false) (y,true))) := by
  rw [hop,hop,fold_mul,fold_mul]
  refine Twin.mul ?_ (twin_ladder y false)
  intro i j
  rw [← twin_ladder x true i j,starRingEnd_self_apply]

theorem face_hop (hr : Valid r) (hz : (0 : Cell) ≠ z) (b c : Bool) :
    moment (face r (pairEmb hz)) (foldOp (hop (false,b) (true,c))) = mixedHop r b c z := by
  rw [face,folded_moment,unfold_fold,← hop_word,(hr.rep _).word,pull_apply]
  rfl

def Reflected (r : Table Layers) := ∀ z : Cell, 0 ≠ z →
  conj (mixedHop r true false z) = mixedHop r false true z

theorem reflect_hop (hr : Valid r)
    (h : ∀ (f : Bool ↪ Cell) (a b : Row Bool), totalN a = totalN b →
      conj (localAmp r f a b) = localAmp r f a b) : Reflected r := by
  intro z hz
  rw [← face_hop hr hz,← face_hop hr hz,moment_panel,
    moment_panel _ (foldOp (hop (false,false) (true,true))),map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hn : totalN i = totalN j
  · rw [map_mul,twin_hop false true,show conj (panel (face r _) i j) = panel (face r _) i j
      from h _ _ _ hn]
  · rw [hop_total _ _ _ _ hn,hop_total _ _ _ _ hn,zero_mul,map_zero]

theorem reflect_cold (hr : Joint t μ r) (ht : 0 < t) (hμ : μ ∈ band t) : Reflected r :=
  reflect_hop hr.1.1 (fun f _ _ h => cold_real_all hr ht hμ f h)

theorem reflect_hot (hr : Paired t T μ r) (hT : 0 < T) (ht : T ≤ t) : Reflected r :=
  reflect_hop hr.1.1 (fun f _ _ h => hr.real_all hT ht f h)

end CubicXY.Heat
