module

public import CubicXY.PhaseCurvature
public import CubicXY.PhaseMatrix

/-! Two independent real phases in the time window, with the twist on both layers. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

def sameHop (t T : ℝ) (L : ℕ) (k : Axis) := rake (t/T) (ordinary L k)
def swapHop (t T : ℝ) (L : ℕ) (k : Axis) :=
  rake (t/T) (fun x : Site L => crossover x (x+project L (step k)))

def colorCurrent (t T : ℝ) (L : ℕ) (k : Axis) (a : ℝ) :=
  speed (oddPart (swapHop t T L k)) (evenPart (swapHop t T L k)) a

def colorGen (t T μ : ℝ) (L : ℕ) (k : Axis) (a d : ℝ) :=
  arc (lift2 (twisted t T μ L k a)) (colorCurrent t T L k a)
    (waveBond (sameHop t T L k) a) d

@[simp] theorem color_zero (t T μ : ℝ) (L : ℕ) (k : Axis) (a : ℝ) :
    colorGen t T μ L k a 0 = lift2 (twisted t T μ L k a) := arc_zero _ _ _

theorem lift_real (a : ℝ) (A : Op X) : lift2 (a • A) = a • lift2 A := by
  rw [← Complex.coe_smul,lift2_smul,Complex.coe_smul]

theorem twisted_pair (t T μ : ℝ) (L : ℕ) (k : Axis) (a : ℝ) :
    lift2 (twisted t T μ L k a) =
      pairedGen t T μ L - evenPart (sameHop t T L k) + waveBond (sameHop t T L k) a := by
  simp only [twisted,arc,lift2_add,lift_real]
  simp only [pairedGen,sameHop,waveBond,Complex.coe_smul,
    even_ordinary,odd_ordinary,sub_smul,one_smul]
  abel

omit [Fintype X] in
theorem arc_colors (H A B : Op X) (a d : ℝ) :
    arc (H - evenPart A + waveBond A a) (speed (oddPart B) (evenPart B) a)
      (waveBond A a) d =
    H - evenPart A + waveBond (plusDrive A B) (a+d) +
      waveBond (minusDrive A B) (a-d) := by
  obtain ⟨p,q,r,s⟩ := parts_split A B
  simp only [arc,speed,waveBond,p,q,r,s,Complex.coe_smul,sin_add,sin_sub,cos_add,cos_sub]
  module

theorem color_split (t T μ : ℝ) (L : ℕ) (k : Axis) (a d : ℝ) :
    colorGen t T μ L k a d =
      pairedGen t T μ L - evenPart (sameHop t T L k) +
      waveBond (plusDrive (sameHop t T L k) (swapHop t T L k)) (a+d) +
      waveBond (minusDrive (sameHop t T L k) (swapHop t T L k)) (a-d) := by
  rw [colorGen,twisted_pair,colorCurrent,arc_colors]

theorem color_herm (t T μ : ℝ) (L : ℕ) (k : Axis) (a d : ℝ) :
    (colorGen t T μ L k a d).IsHermitian := by
  rw [color_split]
  exact (((lift_herm (gen_herm _ _ _ _)).sub (even_herm _)).add (wave_herm _ _)).add
    (wave_herm _ _)

theorem color_positive (h : 0 ≤ t/T) (L : ℕ) (k : Axis) :
    EntryPos (foldOp (plusDrive (sameHop t T L k) (swapHop t T L k))) ∧
    EntryPos (foldOp (minusDrive (sameHop t T L k) (swapHop t T L k))) := by
  constructor
  · rw [plusDrive,foldOp,act_smulR]
    refine scale_pos (by norm_num) ?_
    change EntryPos (foldOp _)
    rw [sameHop,swapHop,rake,rake,← sum_add_distrib,fold_sum]
    refine sum_pos_entries fun x _ => ?_
    rw [← smul_add,fold_smul,fold_add,ordinary_image]
    exact (cross_compatible L k x).1.smul (by exact_mod_cast h)
  rw [minusDrive,foldOp,act_smulR]
  refine scale_pos (by norm_num) ?_
  change EntryPos (foldOp _)
  rw [sameHop,swapHop,rake,rake,← sum_sub_distrib,fold_sum]
  refine sum_pos_entries fun x _ => ?_
  rw [← smul_sub,fold_smul,fold_sub,ordinary_image]
  exact (cross_compatible L k x).2.smul (by exact_mod_cast h)

theorem color_kernel (h : 0 ≤ t/T) (μ : ℝ) (L : ℕ) (k : Axis) (hs : 0 ≤ b) :
    SpectralSign (fun a d => foldOp (flow (colorGen t T μ L k a d) b)) := by
  have he (A : Two L) : foldOp (flow A b) = flow (foldOp A) b := by
    rw [flow,flow,foldOp,act_exp (mixers_unit _),act_smulR]
    rfl
  simp only [he]
  apply SpectralSign.shifted (c:=volume L * (2*|μ/T|)) _ hs
  have hw (A : Two L) (x : ℝ) : foldOp (waveBond A x) = waveBond (foldOp A) x :=
    wave_act _ _ _
  simp only [color_split,fold_add,hw]
  obtain ⟨hp,hq⟩ := color_positive h L k
  have hv := ((SpectralSign.const (remains h μ L k)).add (SpectralSign.wave hp 1 1)).add
    (SpectralSign.wave hq 1 (-1))
  simp only [one_mul,neg_one_mul,← sub_eq_add_neg] at hv
  unfold sameHop at *
  convert hv using 1
  funext x y
  abel

theorem outer_kernel (h : 0 ≤ t/T) (μ : ℝ) (L : ℕ) (k : Axis) (hs : 0 ≤ b) :
    SpectralSign (fun a _ => foldOp (flow (lift2 (twisted t T μ L k a)) b)) := by
  intro i j
  have hv := color_kernel h μ L k hs i j
  have aux {f : Phases} (hf : PhasePos f) : PhasePos (fun x _ => f x 0) := by
    induction hf with
    | basis s t => simpa only [oscillation,mul_zero,zero_mul] using!
        (show PhasePos (fun x y => oscillation s 0 x y) from PhasePos.basis s 0)
    | add _ _ ih jh => exact ih.add jh
    | scale c hc _ ih => exact PhasePos.scale c hc ih
    | @limit ι l _ f g _ hg ih =>
      exact PhasePos.limit (f:=fun i x _ => f i x 0) ih fun x _ => hg x 0
  simpa only [color_zero] using aux hv

end CubicXY.Heat
