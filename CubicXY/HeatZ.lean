module

public import CubicXY.GrandCorner
public import CubicXY.HeatDensity

/-! The longitudinal bound and the thermal variational comparison. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {m : Table (Site L)} {ω : State}

open Tile
variable {r : Table Layers} {x : Cell}

theorem Paired.cross_positive (hr : Paired t T μ r) (hT : 0 < T) (ht : T ≤ t)
    (f : Bool ↪ Cell) :
    0 ≤ (moment (face r f) (flux false * flux true) +
      moment (face r f) (imbalance false * imbalance true)).re := by
  have h (a b i j : Tile) (hn : totalN (domino a b) = totalN (domino i j))
      (hp : parity (domino a b) = parity (domino i j)) :
      0 ≤ (moment (face r f) (onSite false (ket a i) * onSite true (ket b j))).re := by
    let k := Function.Embedding.refl Bool
    change 0 ≤ (moment (face r f) (onSite (k false) _ * onSite (k true) _)).re
    rw [site_pair k _ _ _ _ (ensemble_family (face_ensemble hr.1.1 f)),face_pull hr.1.1]
    exact hr.even_nonneg hT ht _ _ _ hn hp
  simp only [flux_parts,imbalance_parts,Matrix.smul_mul,Matrix.mul_smul,moment_smul,
    add_mul,sub_mul,mul_sub,mul_add,moment_add,moment_sub,← mul_assoc,Complex.I_mul_I,
    neg_one_mul,Complex.add_re,Complex.sub_re,Complex.neg_re]
  linarith only [h c Tile.s Tile.s c (by simp [totalN,tileN]) (by simp [parity,signS]),
    h Tile.s c c Tile.s (by simp [totalN,tileN]) (by simp [parity,signS])]

theorem Equilibrium.link_sample (h : Equilibrium t T μ ω) (hT : 0 < T) (ht : T ≤ t)
    (hs : Symmetric ω) (hx : 0 ≠ x) :
    (linkSample (productState ω ω) x).re = 2 * (corr ω 0 x).re ^ 2 := by
  have he : ω [(0,false),(x,true)] = conj (corr ω 0 x) := by
    rw [corr,← h.1.1.valid.conj]
    exact h.1.1.valid.swap (u := [(0,false)]) (v := [(x,true)]) (by simp [sites,hx])
  have hz := hs [(0,true),(x,true)] (by simp [charge])
  have hy := hs [(0,false),(x,false)] (by simp [charge])
  change (corr ω 0 x * ω [(0,false),(x,true)] + ω [(0,false),(x,true)] * corr ω 0 x -
    (ω [(0,true),(x,true)] * ω [(0,false),(x,false)] +
      ω [(0,false),(x,false)] * ω [(0,true),(x,true)])).re = _
  rw [he,hz,hy,← h.real hT ht x]
  simp
  ring

theorem Equilibrium.longitudinal_bound (h : Equilibrium t T μ ω) (hT : 0 < T)
    (ht : T ≤ t) (hs : Symmetric ω) (hx : 0 ≠ x) :
    (1 - 2 * rho ω)^2 - 4 * (corr ω 0 x).re ^ 2 ≤ longitudinal ω x := by
  have hr := product_pair hT h h
  have hb := hr.cross_positive hT ht (pairEmb hx)
  rw [Complex.add_re,face_flux hr.1,pairEmb_true,pairEmb_false,sub_zero,
    h.link_sample hT ht hs hx,h.1.imbalance hx] at hb
  unfold longitudinal
  linarith

theorem Equilibrium.upper (h : Equilibrium t T μ ω) (hT : 0 < T) (ht : T ≤ t) :
    hotPressure t T μ ≤ 6*t*G ω + μ*rho ω + T := by
  rw [h.pressure hT,score]
  simp only [densityEnergy,Fin.sum_univ_three,h.isotropic hT ht]
  have he : s ω ≤ 1 := (s_bound h.1).trans
    ((Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))).trans (by norm_num))
  linarith [mul_le_of_le_one_right hT.le he]

theorem half (ω : State) : minority ω ≤ 1/2 := by
  unfold minority
  rcases le_total (rho ω) (1/2) with h|h
  · exact (min_le_left _ _).trans h
  exact (min_le_right _ _).trans (by linarith)

theorem minority_abs (ω : State) : |1-2*rho ω| = 1-2*minority ω := by
  unfold minority
  rcases le_total (rho ω) (1-rho ω) with h|h
  · rw [min_eq_left h,abs_of_nonneg (by linarith)]
  rw [min_eq_right h,abs_of_nonpos (by linarith)]
  ring

theorem trial_kinetic (h : Equilibrium t T μ ω) (hT : 0 < T) (ht : T ≤ t) :
    Test.base (minority ω)-T/t/6 ≤ G ω := by
  have he := pressure_product hT t μ
    (show rho ω ∈ Set.Icc (0:ℝ) 1 from rho_range h.1.1)
  have hb : Test.base (minority ω) = rho ω*(1-rho ω) := by
    unfold Test.base minority
    rcases min_choice (rho ω) (1-rho ω) with hx|hx <;> rw [hx]
    ring
  have ht' := hT.trans_le ht
  rw [hb]
  apply le_of_mul_le_mul_left _ ht'
  linarith only [he,h.upper hT ht,mul_div_cancel₀ T ht'.ne']

theorem thermal_field (h : Equilibrium t T μ ω) (hT : 0 < T) (ht : T ≤ t) :
    |μ| * minority ω ≤ 6*t*G ω+T := by
  have hu := h.upper hT ht
  unfold minority
  rcases le_total μ 0 with hμ|hμ
  · rw [abs_of_nonpos hμ]
    have hp : 0 ≤ hotPressure t T μ := by
      simpa using pressure_product hT t μ (u:=0) (by simp)
    linarith only [hp,hu,mul_le_mul_of_nonneg_left (min_le_left (rho ω) (1-rho ω)) (neg_nonneg.mpr hμ)]
  rw [abs_of_nonneg hμ]
  have hp : μ ≤ hotPressure t T μ := by
    simpa using pressure_product hT t μ (u:=1) (by simp)
  linarith only [hp,hu,mul_le_mul_of_nonneg_left (min_le_right (rho ω) (1-rho ω)) hμ]

end CubicXY.Heat
