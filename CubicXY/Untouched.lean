module

public import CubicXY.Bernoulli

/-! Marking physical edges and summing over sites untouched by all marks. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X E : Type} [Fintype X] {A B : Op X} {x : X} {a b m c d : ℝ}

omit [Fintype X] in
theorem siteFree.add (ha : siteFree A x) (hb : siteFree B x) : siteFree (A+B) x := by
  intro σ τ
  simp only [Matrix.add_apply,ha σ τ,hb σ τ]

theorem siteFree.mul (ha : siteFree A x) (hb : siteFree B x) : siteFree (A*B) x := by
  intro σ τ
  rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp (flipPerm x)]
  exact sum_congr rfl fun υ _ => congrArg₂ (· * ·) (ha σ υ) (hb υ τ)

theorem siteFree.exp (ha : siteFree A x) : siteFree (NormedSpace.exp A) x := by
  have hc : IsClosed {B : Op X | siteFree B x} := by
    simp only [siteFree,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)
  have hp (n : ℕ) : siteFree (A^n) x := by
    induction n with
    | zero =>
      intro σ τ
      have he : toggle x σ = toggle x τ ↔ σ = τ := (toggle_twice x).injective.eq_iff
      simp [Matrix.one_apply,he]
    | succ n ih => rw [pow_succ]; exact ih.mul ha
  have he : flow A 1 = NormedSpace.exp A := by rw [flow,one_smul]
  rw [← he]
  refine hc.mem_of_tendsto (flow_series _ _) (.of_forall fun s σ τ => ?_)
  rw [Matrix.sum_apply,Matrix.sum_apply]
  refine sum_congr rfl fun n _ => ?_
  rw [one_smul,Matrix.smul_apply,Matrix.smul_apply,hp n σ τ]

theorem free_marked (D : Inc X) (hf : ∀ B ∈ D, siteFree B x) (ha : siteFree A x) :
    siteFree (marked 1 D A) x := by
  induction D generalizing A with
  | nil =>
    change siteFree (flow A 1) _
    rw [flow,one_smul]
    exact ha.exp
  | cons B D ih =>
    have h {C : Op X} (hc : siteFree C x) := ih (fun _ hb => hf _ (List.mem_cons_of_mem _ hb)) hc
    intro σ τ
    rw [marked_cons,Matrix.sub_apply,Matrix.sub_apply,h (ha.add (hf _ List.mem_cons_self)) σ τ,
      h ha σ τ]

variable (F : E → Op X) (off : X → E → Prop)

def cutSum (F : E → Op X) (off : X → E → Prop) (s : Finset E) (x : X) :=
  ∑ e ∈ s, if off x e then F e else 0

theorem untouched (hf : ∀ e, EntryPos (F e)) (ho : ∀ x e, off x e → siteFree (F e) x)
    (s : Finset E) (U : Finset X) (D : Inc X) (hd : Positive D)
    (hu : ∀ x ∈ U, ∀ B ∈ D, siteFree B x) (a b c d : ℝ) :
    gapCoin a b * ∑ x ∈ U, tilt (marked 1 D (cutSum F off s x)) ((a+b)/2) ≤
      benefit (marked 1 D (∑ e ∈ s, F e)) a b c d := by
  induction s using Finset.induction_on generalizing U D with
  | empty =>
    simp only [sum_empty,cutSum,Finset.sum_const,nsmul_eq_mul]
    exact local_gap U (fun x hx => free_marked _ (hu x hx) (fun _ _ => rfl))
      (marked_pos (by norm_num) hd (zero_pos _)) _ _ _ _
  | @insert e s he ih =>
    have h₀ := ih U D hd hu
    have h₁ := ih (U.filter fun x => off x e) (F e::D) (hd.cons (hf e)) (by
      intro x hx B hB
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      rcases List.mem_cons.mp hB with rfl|hd'
      · exact ho _ _ he
      · exact hu x hx B hd')
    rw [marked_cons,benefit_sub] at h₁
    have hh := add_le_add h₀ h₁
    rw [show ∀ x y : ℝ, x+(y-x)=y from fun _ _ => by ring,← mul_add,sum_filter,← sum_add_distrib] at hh
    rw [sum_insert he,add_comm (F e)]
    refine le_trans (le_of_eq ?_) hh
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [cutSum,sum_insert he,add_comm]
    by_cases h : off x e
    · rw [ite_eq_left h,ite_eq_left h,marked_cons,tilt_sub,show ∀ x y : ℝ, x+(y-x)=y from fun _ _ => by ring]
      rfl
    · simp only [h,ite_false,add_zero,cutSum]

end CubicXY.Heat
