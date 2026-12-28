module

public import CubicXY.AuxThermal
public import CubicXY.BEC

/-! Homogeneous thermal moments on finite periodic cubes. -/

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

theorem moment_opposite (m : Table X) (A : Op X) : moment m (-A) = -moment m A := by
  simp [moment,neg_mul,Finset.sum_neg_distrib]

theorem moment_fixed {m : Table X} (h : Rep m) (hh : A.IsHermitian) :
    moment m A = ((moment m A).re:ℂ) := by
  obtain ⟨x,hx⟩ := Complex.conj_eq_iff_real.mp (show conj (moment m A) = moment m A by
    rw [← h.adj,hh.eq])
  rw [hx,Complex.ofReal_re]

def boxPair (m : Table (Site L)) (x : Site L) := moment m (hop 0 x)

theorem Homogeneous.rep (h : Homogeneous m) : Rep m := ensemble_family h.1

theorem Homogeneous.pair (h : Homogeneous m) (x u : Site L) :
    moment m (hop x (x+u)) = boxPair m u := by
  rw [boxPair,← hop_word,← hop_word,h.rep.word,h.rep.word]
  simpa using h.2 x [(0,true),(u,false)]

theorem Homogeneous.back (h : Homogeneous m) (x u : Site L) :
    moment m (hop x (x-u)) = conj (boxPair m u) := by
  rw [← h.pair (x-u) u,sub_add_cancel,← h.rep.adj,hop_adj]

theorem Homogeneous.number_cplx (h : Homogeneous m) (x : Site L) :
    moment m (hop x x) = (rho (periodic m):ℂ) := by
  rw [moment_fixed h.rep (show (hop x x).IsHermitian from hop_adj _ _),h.number]

theorem Homogeneous.project (h : Homogeneous m) (x : Cell) :
    boxPair m (CubicXY.project L x) = corr (periodic m) 0 x := by
  rw [boxPair,← hop_word,h.rep.word]
  simp [corr,periodic]

theorem Homogeneous.pauli (h : Homogeneous m) (x : Site L) :
    moment m (pauliZ x) = ((1-2*rho (periodic m):ℝ):ℂ) := by
  have he : moment m 1 = 1 := by rw [← wordOp_nil,h.rep.word,ensemble_empty h.1]
  rw [pauliZ,moment_sub,he,moment_smul,h.number_cplx]
  push_cast
  rfl

theorem Homogeneous.zz (h : Homogeneous m) (x : Site L) (y : Cell) :
    moment m (pauliZ x * pauliZ (CubicXY.project L y + x)) =
      (longitudinal (periodic m) y:ℂ) := by
  rw [add_comm _ x]
  have hh : (pauliZ x * pauliZ (x+CubicXY.project L y)).IsHermitian := by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_mul,z_adj,z_adj,z_commute]
  have he : moment m (hop x x * hop (x+CubicXY.project L y) (x+CubicXY.project L y)) =
      periodic m [(0,true),(0,false),(y,true),(y,false)] := by
    rw [← hop_word,← hop_word,← wordOp_append,h.rep.word]
    simpa [periodic] using
      h.2 x [(0,true),(0,false),(CubicXY.project L y,true),(CubicXY.project L y,false)]
  have ho : moment m 1 = 1 := by rw [← wordOp_nil,h.rep.word,ensemble_empty h.1]
  rw [moment_fixed h.rep hh]
  apply congrArg Complex.ofReal
  simp only [pauliZ,sub_mul,mul_one,one_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    moment_sub,ho,moment_smul,h.number_cplx,he,longitudinal,Complex.add_re,Complex.sub_re,
    Complex.ofReal_re,Complex.one_re,two_mul]
  ring

def occupation (t T μ : ℝ) (p : Site L) := strength (gen t T μ L) (bMode p)

theorem occ_nn (t T μ : ℝ) (p : Site L) : 0 ≤ occupation t T μ p :=
  strength_nn (gen_herm _ _ _ _) _

theorem occ_vac (t T μ : ℝ) (p : Site L) :
    strength (gen t T μ L) (bMode p)ᴴ = occupation t T μ p + (1 - 2*rho (gibbs t μ T⁻¹ L)) := by
  have hi := homogeneous_grand t T μ L
  have he := congrArg (moment (grand t T μ L)) (ad_modes p)
  have ha := strength_cplx (gen_herm t T μ L) (bMode p)ᴴ
  rw [Matrix.conjTranspose_conjTranspose] at ha
  rw [adOp,moment_sub,moment_sum] at he
  simp only [moment_smul,hi.pauli,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show (Fintype.card (Site L):ℂ) = (volume L:ℂ) by simp [volume],
    mul_inv_cancel_left₀ (volume_ne L),grand_periodic] at he
  rw [grand,ha,strength_cplx (gen_herm _ _ _ _)] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,add_comm (occupation t T μ p:ℂ)]
  exact sub_eq_iff_eq_add.mp he

end CubicXY.Heat
