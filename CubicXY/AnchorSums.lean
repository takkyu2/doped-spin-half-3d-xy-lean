module

public import CubicXY.Anchor

/-! Summing translated anchors and choosing the sign of the mixed term. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

variable {t μ : ℝ} {L : ℕ} {m : ℤ} {ψ v : Wave (Site L)} {F : ℝ → ℝ} {k : Axis}

def point (ψ : Wave (Site L)) (r : Site L) := (cBox ψ r).re

theorem Ground.link_real (hg : Ground t μ L ψ) (ht : 0 < t) (hp : HasCount m ψ)
    (x y : Site L) : ev ψ (hop x y) = ((ev ψ (hop x y)).re:ℂ) := by
  obtain ⟨z,hz⟩ := hg.simple ht hp (hg.modulus_eigen ht hg.eigen) hp.modulus
  have he := mass_modulus ψ
  rw [hz,mass_smul,hg.1,mul_one] at he
  have hw : bar (CubicXY.modulus ψ) = CubicXY.modulus ψ := by
    funext σ
    simp [bar,CubicXY.modulus]
  have hv := bar_hop (CubicXY.modulus ψ) x y
  rw [hw,hz,ev_scale,he,one_smul] at hv
  have hi := congrArg Complex.im hv
  rw [Complex.conj_im] at hi
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

theorem Ground.anchored (hg : Ground t μ L ψ) (ht : 0 < t) (hp : HasCount m ψ)
    {x y r : Site L} (hy : x+r=y) : ev ψ (hop x y) = point ψ r := by
  rw [hg.link_real ht hp,← hy,UniformWave.hop_ev (hg.invariant ht)]
  rfl

def imbalanceSum (v ψ : Wave (Site L)) (r : Site L) :=
  ∑ x : Site L, edgePhase v ψ x (x-r)

def phaseQuotient (v ψ : Wave (Site L)) (r : Site L) := imbalanceSum v ψ r / point ψ r

theorem Ground.mixed_sum (hg : Ground t μ L ψ) (ht : 0 < t) (hp : HasCount m ψ)
    (v : Wave (Site L)) (k : Axis) (r : Site L)
    (hr : r ≠ 0) (hs : r + project L (step k) ≠ 0) :
    (br (tangent ψ v) (tagSum t k r oddPart *ᵥ tensorWave ψ ψ)).re =
      2*t*(point ψ r * imbalanceSum v ψ (r+project L (step k)) -
        point ψ (r+project L (step k)) * imbalanceSum v ψ r) := by
  let e := project L (step k)
  have hx (x : Site L) : x ≠ x-r := by intro h; exact hr (by rw [eq_sub_iff_add_eq,add_eq_left] at h; exact h)
  have hy (x : Site L) : x+e ≠ x-r := by intro h; apply hs; unfold e at h; rw [eq_sub_iff_add_eq,add_assoc,add_eq_left] at h; rwa [add_comm]
  have he (x : Site L) : (br (tangent ψ v)
      (oddPart (tagged x k r) *ᵥ tensorWave ψ ψ)).re =
      2*(point ψ r * edgePhase v ψ (x+e) ((x+e)-(r+e)) -
        point ψ (r+e) * edgePhase v ψ x (x-r)) := by
    rw [show (x+e)-(r+e) = x-r by abel]
    exact tag_mixed hp (hx x) (hy x) v (hg.anchored ht hp (by abel))
      (hg.anchored ht hp (by abel))
  have hsum : ∑ x : Site L, edgePhase v ψ (x+e) ((x+e)-(r+e)) = imbalanceSum v ψ (r+e) :=
    Equiv.sum_comp (Equiv.addRight e) (fun x => edgePhase v ψ x (x-(r+e)))
  rw [tagSum,Matrix.sum_mulVec,br_sum,Complex.re_sum]
  simp only [Matrix.smul_mulVec,br_smul,real_mul_re,he,← Finset.mul_sum,
    Finset.sum_sub_distrib,hsum]
  unfold imbalanceSum e
  ring

theorem Ground.contact_sum (hg : Ground t μ L ψ) (ht : 0 < t) (hp : HasCount m ψ)
    (k : Axis) (r : Site L) (hs : r + project L (step k) ≠ 0) :
    (ev (tensorWave ψ ψ) (tagSum t k r evenPart)).re =
      4*t*volume L*point ψ r*point ψ (r+project L (step k)) := by
  let e := project L (step k)
  have hy (x : Site L) : x+e ≠ x-r := by intro h; apply hs; unfold e at h; rw [eq_sub_iff_add_eq,add_assoc,add_eq_left] at h; rwa [add_comm]
  have he (x : Site L) : (ev (tensorWave ψ ψ) (evenPart (tagged x k r))).re =
      4*point ψ r*point ψ (r+e) :=
    tag_contact hp (hy x) (hg.anchored ht hp (by abel)) (hg.anchored ht hp (by abel))
  rw [tagSum,ev_sum,Complex.re_sum]
  simp only [ev_smul,real_mul_re,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,volume,e]
  ring

theorem stress_upper (hg : Ground t μ L ψ) (ht : 0 < t) (k : Axis) :
    (ev ψ (stress t L k)).re ≤ 2*t*volume L := by
  have hi : UniformWave ψ := hg.invariant ht
  rw [stress_ev,hi.total_bond,← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg (by positivity) (volume_pos L).le)
    ((Complex.re_le_norm _).trans (inBox_bound hg.1 [(0,true),(step k,false)]))

theorem StaticProbe.edge_bound (h : StaticProbe t μ L k F ψ v) (ht : 0 < t)
    {b : ℝ} (hb : 0 < b) (r : Site L) (hr : r ≠ 0) (hs : r + project L (step k) ≠ 0)
    (ha : b ≤ point ψ r) (hc : b ≤ point ψ (r + project L (step k)))
    (hf : phaseQuotient v ψ (r + project L (step k)) ≤ phaseQuotient v ψ r) :
    2*t*b^4 ≤ helicity L F := by
  obtain ⟨m,hp,_⟩ := h.count
  have he := h.tag_bound ht r (-(b^2))
  rw [h.ground.contact_sum ht hp _ _ hs,h.ground.mixed_sum ht hp v _ _ hr hs] at he
  rw [phaseQuotient,phaseQuotient,div_le_div_iff₀ (hb.trans_le hc) (hb.trans_le ha)] at hf
  have hm : point ψ r * imbalanceSum v ψ (r + project L (step k)) -
      point ψ (r + project L (step k)) * imbalanceSum v ψ r ≤ 0 := by
    rw [sub_nonpos,mul_comm,mul_comm (point ψ _)]
    exact hf
  have hmix := mul_nonneg_of_nonpos_of_nonpos (show 2 * -(b^2) ≤ 0 by nlinarith)
    (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*t by positivity) hm)
  have hv := volume_pos L
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul ha hc hb.le (hb.trans_le ha).le)
    (show 0 ≤ 4*t*volume L*b^2 by positivity)
  have hu := mul_le_mul_of_nonneg_left (stress_upper h.ground ht k) (show 0 ≤ b^4 by positivity)
  apply (mul_le_mul_iff_left₀ hv).mp
  linarith only [hh,hu,hmix,he]

end CubicXY
