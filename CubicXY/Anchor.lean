module

public import CubicXY.Tagged

/-! The auxiliary contact and mixed current reduce to one-body matrix elements. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

variable {X : Type} [Fintype X] {m : ℤ} {u v : Wave X} {x y z : X}

theorem cross_comm (hx : x ≠ z) (hy : y ≠ z) :
    Commute (crossover x y) (crossover z z) := by
  apply Commute.sum_left
  intro i _
  apply Commute.sum_right
  intro j _
  have he {a : X} (h : a ≠ z) (p q r s : Bool) :
      Commute (ladder (a,p) r) (ladder (z,q) s) :=
    ladder_commute (fun h' => h (congrArg Prod.fst h')) _ _
  exact ((he hx _ _ _ _).mul_right (he hx _ _ _ _)).mul_left
    ((he hy _ _ _ _).mul_right (he hy _ _ _ _))

theorem tag_adj (hx : x ≠ z) (hy : y ≠ z) : (tag x y z)ᴴ = tag y x z := by
  rw [tag,tag,Matrix.conjTranspose_mul,crossover_adj,crossover_adj,(cross_comm hy hx).eq]

theorem HasCount.no_pair (hu : HasCount m u) (x y : X) (a : Bool) :
    br u (ladder x a *ᵥ (ladder y a *ᵥ u)) = 0 := by
  rw [Matrix.mulVec_mulVec,br_ev]
  simpa [pureMoments] using hu.neutral [(x,a),(y,a)] (by cases a <;> simp [diff])

def link (v u : Wave X) (x y : X) := br v (hop x y *ᵥ u)

theorem tag_eval (hu : HasCount m u) (hy : y ≠ z) (x : X) :
    ev (tensorWave u u) (tag x y z) = 2 * (ev u (hop x z) * ev u (hop z y)) := by
  rw [← br_ev,tag,← Matrix.mulVec_mulVec]
  simp only [crossover_act,Matrix.mulVec_add,br_add,br_tensor,hu.no_pair,mul_zero,
    zero_add,add_zero]
  simp only [Matrix.mulVec_mulVec,ladder_commute hy false true,br_ev,hop]
  ring

theorem tag_tangent (hu : HasCount m u) (hy : y ≠ z) (x : X) (v : Wave X) :
    br (tangent u v) (tag x y z *ᵥ tensorWave u u) =
      2 * (link v u x z * ev u (hop z y) + ev u (hop x z) * link v u z y) := by
  rw [tangent,tag,← Matrix.mulVec_mulVec]
  simp only [crossover_act,Matrix.mulVec_add,add_br,br_add,br_tensor,hu.no_pair,mul_zero,zero_mul,
    zero_add,add_zero]
  simp only [Matrix.mulVec_mulVec,ladder_commute hy false true,br_ev,link,hop]
  ring

def edgePhase (v u : Wave X) (x z : X) := (link v u x z).im - (link v u z x).im

theorem tag_mixed (hu : HasCount m u) (hx : x ≠ z) (hy : y ≠ z) (v : Wave X) {a b : ℝ}
    (ha : ev u (hop z x) = a) (hb : ev u (hop z y) = b) :
    (br (tangent u v) (oddPart (tag x y z) *ᵥ tensorWave u u)).re =
      2 * (a * edgePhase v u y z - b * edgePhase v u x z) := by
  have ha' : ev u (hop x z) = a := by
    rw [← hop_adj z x,ev_adjoint,ha,Complex.conj_ofReal]
  have hb' : ev u (hop y z) = b := by
    rw [← hop_adj z y,ev_adjoint,hb,Complex.conj_ofReal]
  rw [oddPart,tag_adj hx hy,Matrix.smul_mulVec,Matrix.sub_mulVec,br_smul,br_sub,
    tag_tangent hu hy,tag_tangent hu hx,ha,ha',hb,hb']
  simp [edgePhase]
  ring

theorem tag_contact (hu : HasCount m u) (hy : y ≠ z) {a b : ℝ}
    (ha : ev u (hop z x) = a) (hb : ev u (hop z y) = b) :
    (ev (tensorWave u u) (evenPart (tag x y z))).re = 4*a*b := by
  have ha' : ev u (hop x z) = a := by
    rw [← hop_adj z x,ev_adjoint,ha,Complex.conj_ofReal]
  rw [evenPart,ev_add,ev_adjoint,tag_eval hu hy,ha',hb]
  simp
  ring

end CubicXY
