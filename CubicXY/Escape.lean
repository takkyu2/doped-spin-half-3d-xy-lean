module

public import CubicXY.Stripe

/-! Distance tending to infinity on tori of varying side length. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

/-- Escape from every fixed displacement, modulo the current period. -/
def Escapes (l : ℕ → ℕ) (z : ∀ i, Site (l i)) : Prop :=
  ∀ x : Cell, ∀ᶠ i in atTop, z i ≠ project (l i) x

def neighbourhood (R : ℕ) : Finset Cell :=
  let I := Finset.Icc (-(R:ℤ)) (R:ℤ)
  I ×ˢ I ×ˢ I

theorem neighbourhood_exhaust (x : Cell) : ∀ᶠ i in atTop, x ∈ neighbourhood i := by
  filter_upwards [eventually_ge_atTop (x.1.natAbs + x.2.1.natAbs + x.2.2.natAbs)] with i hi
  simp only [neighbourhood,Finset.mem_product,Finset.mem_Icc]
  omega

theorem small_coord (u : Coord L) (R : ℕ) (h : spanCoord u ≤ R) :
    ∃ v ∈ Finset.Icc (-(R:ℤ)) (R:ℤ), (v:Coord L) = u := by
  rcases min_le_iff.mp h with hl | hr
  · exact ⟨(u.val:ℤ),mem_Icc.mpr (by omega),by simp⟩
  exact ⟨-((-u).val:ℤ),mem_Icc.mpr (by omega),by simp⟩

theorem small_site (z : Site L) (R : ℕ) (h : ∀ j, spanCoord (component z j) ≤ R) :
    ∃ v ∈ neighbourhood R, z = project L v := by
  obtain ⟨x,hx,ha⟩ := small_coord z.1 R (h 0)
  obtain ⟨y,hy,hb⟩ := small_coord z.2.1 R (h 1)
  obtain ⟨w,hw,hc⟩ := small_coord z.2.2 R (h 2)
  exact ⟨(x,y,w),mem_product.mpr ⟨hx,mem_product.mpr ⟨hy,hw⟩⟩,by simp [project,ha,hb,hc]⟩

variable {l : ℕ → ℕ} {z : ∀ i, Site (l i)}

theorem Escapes.axis (hz : Escapes l z) :
    ∃ a : ℕ → Axis, Tendsto (fun i => spanCoord (component (z i) (a i))) atTop atTop := by
  choose a _ ha using fun i => Finset.exists_max_image univ
    (fun k => spanCoord (component (z i) k)) univ_nonempty
  refine ⟨a,tendsto_atTop.2 fun R => ?_⟩
  have hf : ∀ᶠ i in atTop, ∀ x ∈ neighbourhood R, z i ≠ project (l i) x :=
    (eventually_all_finset _).mpr fun x _ => hz x
  filter_upwards [hf] with i hi
  by_contra! hc
  obtain ⟨v,hv,he⟩ := small_site (z i) R fun j => (ha i j (mem_univ _)).trans hc.le
  exact hi v hv he

theorem Escapes.add (hz : Escapes l z) (v : Cell) :
    Escapes l (fun i => z i + project (l i) v) := by
  intro x
  filter_upwards [hz (x - v)] with i hi he
  apply hi
  exact add_right_cancel (show z i + project (l i) v =
    project (l i) (x-v) + project (l i) v by rw [he,← project_add,sub_add_cancel])

theorem spanCoord_le (u : Coord L) : spanCoord u ≤ L + 4 :=
  (min_le_left _ _).trans u.val_lt.le

end CubicXY.Heat
