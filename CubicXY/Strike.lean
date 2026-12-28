module

public import CubicXY.HeatLinks
public import CubicXY.SplitArc
public import CubicXY.Events
public import CubicXY.Tagged
public import CubicXY.CubicMotion

/-! Removing one direction from the folded thermal generator. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

open Tile

def rake (a : ℝ) (F : Site L → Two L) := ∑ x, (a:ℂ) • F x

def ordinary (L : ℕ) (k : Axis) (x : Site L) := lift2 (bond L x k)

theorem ordinary_image (x : Site L) (k : Axis) :
    foldOp (ordinary L k x) = conduct x (x+project L (step k)) := by
  rw [ordinary,bond,lift2_hop,fold_duplex]

theorem even_rake (a : ℝ) (F : Site L → Two L) :
    evenPart (rake a F) = rake a (fun x => evenPart (F x)) := by
  simp only [evenPart,rake,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,smul_add,Finset.sum_add_distrib]

theorem odd_rake (a : ℝ) (F : Site L → Two L) :
    oddPart (rake a F) = rake a (fun x => oddPart (F x)) := by
  simp only [oddPart,rake,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,smul_sub,Finset.sum_sub_distrib,Finset.smul_sum,
    smul_comm Complex.I (a:ℂ)]

theorem even_ordinary (t T : ℝ) (L : ℕ) (k : Axis) :
    evenPart (rake (t/T) (ordinary L k)) = T⁻¹ • lift2 (stress t L k) := by
  rw [even_rake,← Complex.coe_smul T⁻¹,← lift2_smul,Complex.coe_smul,thermo_stress,lift2_sum]
  simp only [rake,ordinary,evenPart,lift2_add,lift2_adj,lift2_smul]

theorem odd_ordinary (t T : ℝ) (L : ℕ) (k : Axis) :
    oddPart (rake (t/T) (ordinary L k)) = T⁻¹ • lift2 (current t L k) := by
  rw [odd_rake,← Complex.coe_smul T⁻¹,← lift2_smul,Complex.coe_smul,thermo_current,lift2_sum]
  simp only [rake,ordinary,oddPart,lift2_sub,lift2_adj,lift2_smul]

theorem remains (ha : 0 ≤ t/T) (μ : ℝ) (L : ℕ) (k : Axis) :
    EntryPos (foldOp (pairedGen t T μ L - evenPart (rake (t/T) (ordinary L k))) +
      ((volume L * (2*|μ/T|):ℝ):ℂ) • (1 : Two L)) := by
  rw [fold_sub,sub_add_eq_add_sub,pairedGen,← twice,twice_events,Fintype.sum_prod_type,
    even_rake,rake,fold_sum,← Finset.sum_sub_distrib]
  refine sum_pos_entries fun x _ => ?_
  rw [Fintype.sum_option,← Finset.add_sum_erase _ _ (mem_univ k)]
  simp only [event,fold_smul,evenPart,fold_add,fold_adj,ordinary_image]
  rw [add_left_comm,link,add_sub_cancel_left]
  exact (field_pos _ _).add (sum_pos_entries fun i _ => link_pos ha _ _)

def Compatible (k : Axis) (F : Site L → Two L) :=
  ∀ x, EntryPos (conduct x (x+project L (step k)) + foldOp (F x)) ∧
       EntryPos (conduct x (x+project L (step k)) - foldOp (F x))

theorem cross_compatible (L : ℕ) (k : Axis) :
    Compatible k (fun x : Site L => crossover x (x+project L (step k))) := by
  intro x
  let y := x+project L (step k)
  have hp := (entry_pipe x c).adj.mul (entry_pipe y c)
  have hq := (entry_pipe x Tile.s).adj.mul (entry_pipe y Tile.s)
  rw [conduct,fold_cross]
  constructor
  · convert hp.add hp using 1
    unfold y
    abel
  · convert hq.add hq using 1
    unfold y
    abel

theorem strike (ha : 0 ≤ t/T) (μ : ℝ) {F : Site L → Two L}
    (hf : Compatible k F) (a b : ℝ) :
    let P := pairedGen t T μ L
    let J := T⁻¹ • lift2 (current t L k)
    let K := T⁻¹ • lift2 (stress t L k)
    let B := rake (t/T) F
    action P none (a • J + b • oddPart B) (a • J + b • oddPart B) ≤
      (moment (law P) ((a^2+b^2) • K + (2*a*b) • evenPart B)).re := by
  dsimp only
  rw [← even_ordinary,← odd_ordinary]
  refine split_arc (doubleLevels _ _ _ _) (lift_herm (gen_herm _ _ _ _))
    (mixers_unit _) ?_ ?_ (remains ha μ L k) _ _
  · change EntryPos (foldOp _)
    rw [rake,rake,← sum_add_distrib,fold_sum]
    refine sum_pos_entries fun x _ => ?_
    rw [← smul_add,fold_smul,fold_add,ordinary_image]
    exact (hf x).1.smul (by exact_mod_cast ha)
  · change EntryPos (foldOp _)
    rw [rake,rake,← sum_sub_distrib,fold_sum]
    refine sum_pos_entries fun x _ => ?_
    rw [← smul_sub,fold_smul,fold_sub,ordinary_image]
    exact (hf x).2.smul (by exact_mod_cast ha)

end CubicXY.Heat
