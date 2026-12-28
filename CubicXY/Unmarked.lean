module

public import CubicXY.TiltPart

/-! A size-independent cost for deleting the bonds at one site. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X E : Type} [Fintype X] {A B : Op X} {x : X} {a b m c d : ℝ}

variable {t T : ℝ} {L : ℕ}

def term (a : ℝ) (e : Event L) : Op (Site L) :=
  match e.2 with
  | none => 0
  | some d => (a:ℂ) • (bond L e.1 d + (bond L e.1 d)ᴴ)

def misses (x : Site L) (e : Event L) := e ∉ hits (CubicXY.single x)

omit [Fintype X] in
theorem ladder_pos (x : X) (c : Bool) : EntryPos (ladder x c) := by
  intro σ τ
  simp only [ladder,Matrix.of_apply]
  split <;> simp

omit [Fintype X] in
theorem ladder_free (x y : X) (h : x ≠ y) (c : Bool) : siteFree (ladder y c) x := by
  intro σ τ
  have he : toggle x (Function.update σ y (!c)) = Function.update (toggle x σ) y (!c) := by
    rw [toggle,toggle,Function.update_of_ne h,Function.update_comm h.symm]
  have hv : toggle x σ y = σ y := Function.update_of_ne h.symm _ _
  simp only [ladder,Matrix.of_apply,← he,(toggle_twice x).injective.eq_iff,hv]

theorem term_pos (ha : 0 ≤ a) (e : Event L) : EntryPos (term a e) := by
  rcases e with ⟨x,_|d⟩
  · exact zero_pos _
  have hb : EntryPos (bond L x d) := (ladder_pos _ _).mul (ladder_pos _ _)
  exact (hb.add hb.adj).smul (by exact_mod_cast ha)

theorem term_free (a : ℝ) (x : Site L) (e : Event L) (he : misses x e) :
    siteFree (term a e) x := by
  have h := not_or.mp (mt (hits_iff _ _).mpr he)
  rcases e with ⟨y,_|d⟩
  · exact fun _ _ => rfl
  have h₁ : x ≠ y := fun hx => h.1 ⟨(),hx⟩
  have h₂ : x ≠ y + project L (step d) := fun hx => h.2 ⟨(),hx⟩
  have hu := ((ladder_free _ _ h₁ true).mul (ladder_free _ _ h₂ false)).add
    ((ladder_free _ _ h₂ true).mul (ladder_free _ _ h₁ false))
  intro σ τ
  simp only [term,bond,hop_adj,Matrix.smul_apply]
  exact congrArg ((a:ℂ) • ·) (hu σ τ)

theorem term_herm (a : ℝ) (e : Event L) : (term a e).IsHermitian := by
  rcases e with ⟨y,_|d⟩ <;> simp [term,IsHermitian,add_comm]

theorem term_comm (a : ℝ) (e : Event L) : Commute (numOp (Site L)) (term a e) := by
  rcases e with ⟨y,_|d⟩
  · exact Commute.zero_right _
  simp only [term,bond,hop_adj]
  exact ((comm_num_hop _ _).add_right (comm_num_hop _ _)).smul_right _

theorem term_total (t T : ℝ) (L : ℕ) :
    (∑ e : Event L, term (t/T) e) = gen t T 0 L := by
  rw [Fintype.sum_prod_type,gen,hamiltonian,Finset.smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_option]
  simp only [term,zero_add,Complex.ofReal_zero,zero_smul,sub_zero,smul_smul,neg_mul_neg,
    Complex.ofReal_inv,div_eq_mul_inv,Complex.ofReal_mul]
  rw [mul_comm (↑T:ℂ)⁻¹,Finset.smul_sum]

theorem term_bound (ha : 0 ≤ a) (e : Event L) (ψ : Wave (Site L)) (hu : mass ψ = 1) :
    (ev ψ (term a e)).re ≤ 2 * a := by
  rcases e with ⟨x,_|d⟩
  · change (ev ψ 0).re ≤ _
    simp [ev]; positivity
  have hb : (ev ψ (bond L x d)).re ≤ 1 := by
    rw [bond,← hop_word]
    exact (Complex.re_le_norm _).trans (ensemble_bound (pure_ensemble hu) _)
  simp only [term,ev_smul,ev_add,ev_adjoint,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re,Complex.conj_re]
  nlinarith

def spared (a : ℝ) (x : Site L) := cutSum (term a) misses univ x

theorem spared_eq (a : ℝ) (x : Site L) :
    spared a x = ∑ e ∈ (hits (CubicXY.single x))ᶜ, term a e := by
  rw [spared,cutSum,← Finset.sum_filter]
  congr 1
  ext e
  rw [Finset.mem_filter,Finset.mem_compl]
  exact and_iff_right (mem_univ _)

theorem spared_herm (a : ℝ) (x : Site L) : (spared a x).IsHermitian := by
  rw [spared_eq]
  exact herm_sum _ _ (term_herm _)

theorem spared_comm (a : ℝ) (x : Site L) : Commute (numOp (Site L)) (spared a x) := by
  rw [spared_eq]
  exact Commute.sum_right _ _ _ fun e _ => term_comm a e

theorem cut_log (ha : 0 ≤ t/T) (x : Site L) (m : ℝ) :
    log (part (bias (gen t T 0 L) m)) ≤ log (part (bias (spared (t/T) x) m)) + 16*(t/T) := by
  refine part_le (bias_herm (gen_herm _ _ _ _) _) (bias_herm (spared_herm _ _) _) ?_
  intro ψ hψ
  let S := hits (CubicXY.single x)
  have hh : (∑ e ∈ S, (ev ψ (term (t/T) e)).re) ≤ 16*(t/T) := by
    refine (sum_le_sum fun e _ => term_bound ha e ψ hψ).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    have hs : (S.card : ℝ) ≤ 8 := by simpa using hits_card (CubicXY.single x)
    nlinarith
  have he : gen t T 0 L = (∑ e ∈ S, term (t/T) e) + spared (t/T) x := by
    rw [← term_total,spared_eq]
    exact (Finset.sum_add_sum_compl S _).symm
  rw [bias,bias,he,ev_add,ev_add,ev_add,Complex.add_re,Complex.add_re,Complex.add_re,
    ev_sum,Complex.re_sum]
  linarith

end CubicXY.Heat
