module

public import CubicXY.EntropyDual

/-! Factorization of the normalized trace on disjoint sets of sites. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Real Finset
open scoped ComplexOrder

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {m n : Table X} {H A B : Op X}

open scoped Matrix.Norms.Operator

theorem extend_exp (f : X ↪ Y) (A : Op X) :
    extendOp f (NormedSpace.exp A) = NormedSpace.exp (extendOp f A) := by
  let g : Op X →+* Op Y := { toFun := extendOp f, map_one' := extend_one f, map_zero' := extend_zero f, map_add' := extend_add f, map_mul' := extend_mul f }
  have hc : Continuous g := by
    apply continuous_matrix
    intro i j
    change Continuous (fun T : Op X => extendOp f T i j)
    simp only [extendOp,of_apply]
    split <;> fun_prop
  exact NormedSpace.map_exp g hc A

theorem extend_herm (f : X ↪ Y) (h : A.IsHermitian) : (extendOp f A).IsHermitian := by
  rw [IsHermitian,← extend_adj,h.eq]

theorem tr_factor (f : X ↪ Y) (A : Op X) (C : Op Y) (hc : ∀ D, Commute (extendOp f D) C) :
    (Fintype.card (Config X) : ℂ) * (extendOp f A * C).trace = A.trace * C.trace := by
  let E (i j : Config X) : Op X := Matrix.single i j 1
  have hE (i j k : Config X) : E i j * E j k = E i k := by
    simp [E,single_mul_single_same]
  have ht (i k j : Config X) : (extendOp f (E i k) * C).trace =
      (extendOp f (E j k * E i j) * C).trace := by
    rw [← hE i j k,extend_mul,extend_mul,Matrix.mul_assoc,(hc _).eq,
      ← Matrix.mul_assoc,trace_mul_cycle]
  have hs (i k : Config X) :
      (Fintype.card (Config X) : ℂ) * (extendOp f (E i k) * C).trace =
        (E i k).trace * C.trace := by
    have hv := congrArg (fun F : Config X → ℂ => ∑ j, F j) (funext (ht i k))
    rw [sum_const,card_univ,nsmul_eq_mul,← Matrix.trace_sum,← Finset.sum_mul,← extend_sum] at hv
    rw [hv]
    by_cases he : k = i
    · subst k
      simp only [hE,E,Matrix.sum_single_eq_diagonal,diagonal_one,extend_one,one_mul]
      simp
    · simp [E,Matrix.single_mul_single_of_ne _ _ _ _ he,Ne.symm he]
  have ha : A = ∑ i, ∑ j, A i j • E i j := by
    ext a b
    simp [E,Matrix.sum_apply,single_apply,ite_and]
  conv_lhs => rw [ha]
  conv_rhs => rw [ha]
  simp only [extend_sum,extend_smul,Finset.sum_mul,Matrix.smul_mul,Matrix.trace_sum,
    trace_smul,Finset.mul_sum,smul_eq_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_left_comm,hs,mul_assoc]

theorem trace_real (h : H.IsHermitian) :
    (NormedSpace.exp H).trace = (part H : ℂ) := by
  rw [part_spectrum h,Complex.ofReal_sum]
  have he := resolve_exp h 1
  simp only [Complex.ofReal_one,one_smul,one_mul] at he
  rw [he,trace_resolve_one]

def gain (A : Op X) := Real.log (part A) - (Fintype.card X : ℝ) * Real.log 2

theorem log_dim (X : Type) [Fintype X] :
    Real.log (Fintype.card (Config X)) = (Fintype.card X : ℝ) * Real.log 2 := by
  rw [show Fintype.card (Config X) = 2 ^ Fintype.card X by simp [Config],
    Nat.cast_pow,Real.log_pow]
  norm_num

theorem gain_zero (X : Type) [Fintype X] : gain (0 : Op X) = 0 := by
  rw [gain,part,NormedSpace.exp_zero,trace_one,Complex.natCast_re,log_dim,sub_self]

theorem gain_split (f : X ↪ Y) (ha : A.IsHermitian) {C : Op Y} (hc : C.IsHermitian)
    (hd : ∀ D, Commute (extendOp f D) C) :
    gain (extendOp f A + C) = gain A + gain C := by
  have he := tr_factor f (NormedSpace.exp A) (NormedSpace.exp C) (fun D => (hd D).exp_right)
  rw [extend_exp,← Matrix.exp_add_of_commute _ _ (hd A),
    trace_real ((extend_herm f ha).add hc),trace_real ha,trace_real hc] at he
  have hr : (Fintype.card (Config X) : ℝ) * part (extendOp f A + C) = part A * part C := by
    exact_mod_cast he
  have hl := congrArg Real.log hr
  rw [Real.log_mul (by positivity) (part_pos ((extend_herm f ha).add hc)).ne',
    Real.log_mul (part_pos ha).ne' (part_pos hc).ne',log_dim] at hl
  unfold gain
  linarith

end CubicXY.Heat
