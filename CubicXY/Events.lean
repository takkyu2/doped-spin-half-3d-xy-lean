module

public import CubicXY.Neighborhood

/-! A nonnegative generator on an arbitrary periodic two-layer torus. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset
open scoped ComplexOrder

variable {X Y : Type} [Fintype X] [Fintype Y] {L k : ℕ}
  {f : X ↪ Cell} {j : X ↪ Site k} {z : Cell} {t T μ : ℝ} {r : Table Layers}

def link (a : ℝ) (x y : X) := (a:ℂ) • (conduct x y + (conduct x y)ᴴ)

def field (b : ℝ) (x : X) := (b:ℂ) • conduct x x + ((2*|b|:ℝ):ℂ) • (1 : Op (X × Bool))

def event (a b : ℝ) (e : Event L) :=
  match e.2 with
  | none => field b e.1
  | some d => link a e.1 (e.1 + project L (step d))

def twice (t T μ : ℝ) (L : ℕ) :=
  foldOp (lift2 (gen t T μ L)) + ((volume L * (2*|μ/T|):ℝ):ℂ) • 1

theorem link_pos {a : ℝ} (ha : 0 ≤ a) (x y : X) : EntryPos (link a x y) :=
  ((conducts x y).add (conducts x y).adj).smul (by exact_mod_cast ha)

theorem field_pos (b : ℝ) (x : X) : EntryPos (field b x) := by
  intro i j
  obtain ⟨σ,rfl⟩ := (bits X).surjective i
  obtain ⟨τ,rfl⟩ := (bits X).surjective j
  simp only [field,number_diagonal,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,diag_bits,
    Matrix.one_apply,Equiv.apply_eq_iff_eq]
  by_cases h : σ = τ
  · subst τ
    have hb := le_abs_self b
    have hn := neg_le_abs b
    have hp := abs_nonneg b
    cases σ x <;> norm_num [tileN,Complex.nonneg_iff] <;> linarith
  · simp [h]

theorem event_pos {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (e : Event L) : EntryPos (event a b e) := by
  rcases e with ⟨x,_|d⟩
  · exact field_pos _ _
  · exact link_pos ha _ _

theorem event_herm (a b : ℝ) (e : Event L) : (event a b e).IsHermitian := by
  rcases e with ⟨x,_|d⟩ <;>
    simp [event,field,link,IsHermitian,conduct_adj,add_comm]

theorem twice_events (t T μ : ℝ) (L : ℕ) :
    twice t T μ L = ∑ e : Event L, event (t/T) (μ/T) e := by
  let W : Op (Site L × Bool) := ((2*|μ/T|:ℝ):ℂ) • (1 : Op (Site L × Bool))
  have hc : ((volume L * (2*|μ/T|):ℝ):ℂ) • (1 : Op (Site L × Bool)) =
      ∑ _x : Site L, W := by
    rw [Finset.sum_const,card_univ,volume,Complex.ofReal_mul,Complex.ofReal_natCast,mul_smul,
      Nat.cast_smul_eq_nsmul]
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [twice,hc,gen,hamiltonian,Finset.smul_sum,lift2_sum,fold_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_option]
  simp only [event,field,link,bond,lift2_smul,lift2_sub,lift2_sum,lift2_add,lift2_hop,
    lift2_adj,fold_smul,fold_sub,fold_sum,fold_add,fold_duplex,fold_adj,W]
  simp only [smul_sub,smul_smul,neg_mul,neg_smul,smul_neg,neg_neg,
    sub_neg_eq_add,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
  rw [mul_comm (↑T : ℂ)⁻¹,mul_comm (↑T : ℂ)⁻¹,Finset.smul_sum]
  abel

def core (f : X ↪ Cell) (a : ℝ) : Op (X × Bool) :=
  ∑ e : Internal f, link a e.val.1 (dest e)

theorem core_pos (f : X ↪ Cell) {a : ℝ} (ha : 0 ≤ a) : EntryPos (core f a) :=
  sum_pos_entries fun _ _ => link_pos ha _ _

theorem extend_link (a : ℝ) (x y : X) (g : X ↪ Y) :
    extendOp (both g) (link a x y) = link a (g x) (g y) := by
  simp only [link,conduct,pipeAt,extend_smul,extend_add,extend_mul,extend_adj,onSite_extend]

theorem Buffer.core_image (h : Buffer f j z) (i : Tiles L k) (a b : ℝ) :
    extendOp (both (j.trans (tile i))) (core f a) =
    ∑ e ∈ univ.map (wire f (j.trans (tile i))), event a b e := by
  rw [core,extend_sum,sum_map]
  refine sum_congr rfl fun e _ => ?_
  rw [extend_link,h.line i (y := dest e) e.property.choose_spec]
  rfl

end CubicXY.Heat
