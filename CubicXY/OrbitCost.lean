module

public import CubicXY.MirrorTrace

/-! Word sums with prescribed spatial envelopes and explicit support costs. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

theorem word_op_bound (w : Word X) : ‖wordOp w‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt (word_contracts w x.ofLp)

theorem mass_op (A : Op X) (v : Wave X) : mass (A *ᵥ v) ≤ ‖A‖^2 * mass v := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv _ ℂ).symm v)) 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h
  exact h

theorem ev_op (A : Op X) (v : Wave X) : ‖ev v A‖ ≤ ‖A‖ * mass v := by
  let e := (EuclideanSpace.equiv (Config X) ℂ).symm
  have ha : inner ℂ (e v) (e (A *ᵥ v)) = ev v A := by
    simp [PiLp.inner_apply,e,ev,mul_comm]
  rw [← ha]
  refine (norm_inner_le_norm _ _).trans ?_
  have hb : ‖e (A *ᵥ v)‖ ≤ ‖A‖ * ‖e v‖ := Matrix.l2_opNorm_mulVec A (e v)
  refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq ?_
  have hc : ‖e v‖^2 = mass v := EuclideanSpace.norm_sq_eq _
  rw [← hc]; ring

structure Chart (L : ℕ) (X : Type) where
  shift : Site L → X → X
  foot : X → Site L
  pos : ∀ x i, foot (shift x i) = x + foot i
  add : ∀ x y, shift (x+y) = shift x ∘ shift y

def plane (L : ℕ) : Chart L (Site L) where
  shift := (· + ·)
  foot := id
  pos _ _ := rfl
  add x y := funext fun i => add_assoc x y i

def duplexPlane (L : ℕ) : Chart L (Site L × Bool) where
  shift x i := (x+i.1,i.2)
  foot := Prod.fst
  pos _ _ := rfl
  add x y := funext fun i => Prod.ext (add_assoc x y i.1) rfl

variable {F : Chart L X} {w : Site L → ℝ} {m : ℕ}

def Chart.orbit (F : Chart L X) (g : Site L → ℂ) (u : Word X) : Op X :=
  ∑ x, g x • wordOp (relabel (F.shift x) u)

inductive Packet (F : Chart L X) (w : Site L → ℝ) (n : ℕ) : ℝ → Op X → Prop
  | zero : Packet F w n 0 0
  | seed {a : ℝ} {g : Site L → ℂ} {v : Word X} (ha : 0 ≤ a)
      (hg : ∀ x, ‖g x‖ ≤ a * w x) (hv : v.length ≤ n) :
      Packet F w n a (F.orbit g v)
  | add {a b : ℝ} {A B : Op X} (h : Packet F w n a A) (k : Packet F w n b B) :
      Packet F w n (a+b) (A+B)
  | inc {a b : ℝ} {A : Op X} (h : Packet F w n a A) (k : a ≤ b) : Packet F w n b A

namespace Packet

theorem nn (h : Packet F w n a A) : 0 ≤ a := by
  induction h with
  | zero => exact le_rfl
  | seed ha => exact ha
  | add _ _ ih jh => exact add_nonneg ih jh
  | inc _ k ih => exact ih.trans k

theorem grow (h : Packet F w n a A) (hn : n ≤ m) : Packet F w m a A := by
  induction h with
  | zero => exact .zero
  | seed ha hg hv => exact .seed ha hg (hv.trans hn)
  | add _ _ ih jh => exact ih.add jh
  | inc _ k ih => exact ih.inc k

theorem bound (h : Packet F w n a A) (hw : ∀ x, 0 ≤ w x) : ‖A‖ ≤ a * ∑ x, w x := by
  induction h with
  | zero => simp
  | @seed a g v ha hg hv =>
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (word_op_bound _)).trans (hg x)
  | add _ _ ih jh => rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add ih jh)
  | @inc a b A h k ih =>
    exact ih.trans (mul_le_mul_of_nonneg_right k (sum_nonneg fun x _ => hw x))

theorem scale (h : Packet F w n a A) (z : ℂ) :
    Packet F w n (‖z‖*a) (z • A) := by
  induction h with
  | zero => simp only [mul_zero,smul_zero]; exact .zero
  | @seed a g v ha hg hv =>
    have he : z • F.orbit g v = F.orbit (fun x => z * g x) v := by
      simp only [Chart.orbit,Finset.smul_sum,smul_smul]
    rw [he]
    exact .seed (by positivity) (fun x => by rw [norm_mul,mul_assoc]
                                             exact mul_le_mul_of_nonneg_left (hg x) (norm_nonneg z)) hv
  | add _ _ ih jh => rw [mul_add,smul_add]; exact ih.add jh
  | inc _ k ih => exact ih.inc (mul_le_mul_of_nonneg_left k (norm_nonneg _))

theorem neg (h : Packet F w n a A) : Packet F w n a (-A) := by simpa using h.scale (-1)

theorem sub (h : Packet F w n a A) (k : Packet F w n b B) :
    Packet F w n (a+b) (A-B) := by rw [sub_eq_add_neg]; exact h.add k.neg

theorem adj (h : Packet F w n a A) : Packet F w n a Aᴴ := by
  induction h with
  | zero => rw [conjTranspose_zero]; exact .zero
  | @seed a g v ha hg hv =>
    have he : (F.orbit g v)ᴴ = F.orbit (fun x => conj (g x)) (adjW v) := by
      simp only [Chart.orbit,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
        relabel_adjW,word_adjW]
    rw [he]
    exact .seed ha (by simpa only [Complex.norm_conj] using hg) (by simpa [adjW,flipW] using hv)
  | add _ _ ih jh => rw [conjTranspose_add]; exact ih.add jh
  | inc _ k ih => exact ih.inc k

theorem sum {ι : Type} {s : Finset ι} {f : ι → Op X} {g : ι → ℝ}
    (h : ∀ i ∈ s, Packet F w n (g i) (f i)) :
    Packet F w n (∑ i ∈ s, g i) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem sum_const {ι : Type} {s : Finset ι} {f : ι → Op X}
    (h : ∀ i ∈ s, Packet F w n a (f i)) :
    Packet F w n (s.card*a) (∑ i ∈ s, f i) := by
  simpa only [Finset.sum_const,nsmul_eq_mul] using sum (g := fun _ => a) h

end Packet

end CubicXY.Heat
