module

public import CubicXY.OrbitCost

/-! Only translations with a common letter can enter the commutator. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {F : Chart L X} {w : Site L → ℝ} {m : ℕ}

def collisions (F : Chart L X) (u v : Word X) :=
  (sites u ×ˢ sites v).image (fun p => F.foot p.2 - F.foot p.1)

omit [Fintype X] in
theorem collisions_card (F : Chart L X) (u v : Word X) :
    (collisions F u v).card ≤ u.length * v.length := by
  refine card_image_le.trans ?_
  rw [card_product]
  exact Nat.mul_le_mul ((List.toFinset_card_le _).trans (by rw [List.length_map]))
    ((List.toFinset_card_le _).trans (by rw [List.length_map]))

theorem miss (u v : Word X) (x y : Site L) (h : y ∉ collisions F u v) :
    adOp (wordOp (relabel (F.shift (x+y)) u)) (wordOp (relabel (F.shift x) v)) = 0 := by
  rw [adOp,sub_eq_zero]
  apply separated_words
  rw [sites_relabel,sites_relabel,disjoint_left]
  intro i hi hj
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨r,hr,he⟩ := mem_image.mp hj
  apply h
  refine mem_image.mpr ⟨(p,r),mem_product.mpr ⟨hp,hr⟩,?_⟩
  have hh := congrArg F.foot he
  rw [F.pos,F.pos,add_assoc] at hh
  exact sub_eq_of_eq_add (add_left_cancel hh)

theorem orbit_ad (F : Chart L X) (u v : Word X) (f g : Site L → ℂ) :
    adOp (F.orbit f u) (F.orbit g v) =
    ∑ y ∈ collisions F u v,
      (F.orbit (fun x => f (x+y)*g x) (relabel (F.shift y) u ++ v) -
       F.orbit (fun x => f (x+y)*g x) (v ++ relabel (F.shift y) u)) := by
  simp only [Chart.orbit,← Finset.sum_sub_distrib]
  rw [ad_sum,sum_comm (s := collisions F u v) (t:=univ)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ad,← Equiv.sum_comp (Equiv.addLeft x)]
  simp only [Equiv.coe_addLeft,smul_ad,ad_smul,smul_smul]
  rw [← sum_subset (subset_univ (collisions F u v)) (fun y _ hy => by
    rw [miss u v x y hy,smul_zero])]
  simp only [relabel_append,wordOp_append,relabel_comp,← F.add,adOp,smul_sub,mul_comm (g x)]

namespace Packet

theorem comm_seed {u v : Word X} {f g : Site L → ℂ}
    (ha : 0 ≤ a) (hf : ∀ x, ‖f x‖ ≤ a * (1:Site L → ℝ) x) (hu : u.length ≤ m)
    (hb : 0 ≤ b) (hg : ∀ x, ‖g x‖ ≤ b * w x) (hv : v.length ≤ n) :
    Packet F w (m+n) (2*m*n*a*b) (adOp (F.orbit f u) (F.orbit g v)) := by
  rw [orbit_ad]
  have hh (y : Site L) (x : Site L) : ‖f (x+y)*g x‖ ≤ a*b*w x := by
    rw [norm_mul,mul_assoc]
    exact mul_le_mul (by simpa using hf (x+y)) (hg x) (norm_nonneg _) ha
  have hk : ((collisions F u v).card : ℝ) ≤ (m:ℝ)*n := by
    exact_mod_cast (collisions_card F u v).trans (Nat.mul_le_mul hu hv)
  apply (sum_const (a:=a*b+a*b) (fun y _ => sub (seed (mul_nonneg ha hb) (hh y)
    (by simp only [List.length_append,relabel,List.length_map]; omega))
    (seed (mul_nonneg ha hb) (hh y) (by simp only [List.length_append,relabel,List.length_map]; omega)))).inc
  exact (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ a*b+a*b)).trans_eq (by ring)

theorem comm (h : Packet F 1 m a A) (k : Packet F w n b B) :
    Packet F w (m+n) (2*m*n*a*b) (adOp A B) := by
  induction h with
  | zero => simp only [mul_zero,zero_mul,adOp,sub_self]; exact .zero
  | @seed a f u ha hf hu =>
    induction k with
    | zero => simp only [mul_zero,zero_mul,adOp,sub_self]; exact .zero
    | seed hb hg hv => exact comm_seed ha hf hu hb hg hv
    | add _ _ ih jh => rw [ad_linear,mul_add]; exact ih.add jh
    | inc _ h' ih => exact ih.inc (mul_le_mul_of_nonneg_left h' (by positivity))
  | add _ _ ih jh =>
    rw [mul_add,add_mul]
    convert ih.add jh using 1
    unfold adOp
    noncomm_ring
  | inc _ h' ih =>
    exact ih.inc (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' (by positivity)) k.nn)

end Packet

end CubicXY.Heat
