module

public import CubicXY.OverlapShift

/-! Parseval with a spectator matrix and uniform local costs for time-dependent Fourier modes. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

theorem hs_transform (f : Site L → Op X) (U : Op X) :
    ∑ p, hsSq (transform f p * U) = ∑ x, hsSq (f x * U) := by
  have he : ∑ p, (transform f p)ᴴ * transform f p = ∑ x, (f x)ᴴ * f x := by
    simpa only [mul_one] using transform_pair f f 1
  have hh (A : Op X) : hsSq (A * U) = (Uᴴ * (Aᴴ * A) * U).trace.re := by
    simp only [hsSq,hsPair,conjTranspose_mul,mul_assoc]
  simp only [hh,← Complex.re_sum,← trace_sum,← Finset.sum_mul,← Finset.mul_sum,he]

theorem evolved_transform (f : Site L → Op X) (H : Op X) (s : ℝ) (p : Site L) :
    evolve H s (transform f p) = transform (fun i => evolve H s (f i)) p := by
  simp only [transform,evolve_sum,evolve_smul]

theorem evolved_comm (H A : Op X) (s : ℝ) :
    adOp H (evolve H s A) = evolve H s (adOp H A) := by
  rw [evolve_ad,evolve_fixed (Commute.refl H)]

def chargeScale (K : ℝ) := 2048*K

def Letter (r : ℝ) (F : Site L → Op (Site L)) :=
  (∀ p, Radius (plane L) 1 4 (r*(√(volume L))⁻¹) (F p)) ∧
  (∀ U : Op (Site L), ∑ p, hsSq (F p * U) ≤ r^2 * hsSq U * volume L)

section
variable {H U : Op (Site L)} {r e : ℝ} {F G J : Site L → Op (Site L)}

theorem Letter.of_sites {f : Site L → Op (Site L)} {j : Equiv.Perm (Site L)}
    (he : ∀ p, F p = transform f (j p)) (hf : ∀ i, ‖f i‖ ≤ r)
    (hp : ∀ p, Radius (plane L) 1 4 (r*(√(volume L))⁻¹) (F p)) : Letter r F := by
  refine ⟨hp,fun U => ?_⟩
  simp only [he]
  rw [Equiv.sum_comp j (fun p => hsSq (transform f p * U)),hs_transform]
  calc
    _ ≤ ∑ _ : Site L, r^2 * hsSq U := by
      refine sum_le_sum fun x _ => (hs_left _ _).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf x) _) (hs_nn _)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]; rfl

theorem letter_base (h : Packet (plane L) 1 2 r H) (hr : 1 ≤ r)
    (hs : |e| ≤ spanTime r) (b : Bool) :
    Letter (chargeScale r) (fun p => evolve H e
      (transform (fun x => ladder x b) (if b then -p else p))) := by
  let j : Equiv.Perm (Site L) := if b then Equiv.neg _ else Equiv.refl _
  have hv : 512 ≤ chargeScale r := by unfold chargeScale; linarith
  refine Letter.of_sites (j:=j) (f:=fun x => evolve H e (ladder x b))
    (fun p => ?_) (fun x => ?_) (fun p => ?_)
  · rw [evolved_transform]
    cases b <;> rfl
  · have hb := (short_radius h ((packet_site x b).grow (by norm_num))
      (time_short hr hs)).bound (by norm_num) (by intro i; simp [deltaSite]; split <;> norm_num)
    simp [deltaSite] at hb
    exact hb.trans hv
  have hi : Packet (plane L) 1 1 (√(volume L))⁻¹
      (transform (fun x => ladder x b) (if b then -p else p)) := by
    cases b
    · exact packet_mode p
    simpa [bMode_adj] using (packet_mode p).adj
  exact (short_radius h (hi.grow (by norm_num)) (time_short hr hs)).inc
    (mul_le_mul_of_nonneg_right hv (by positivity))

theorem letter_lower (h : Packet (plane L) 1 2 r H) (hr : 1 ≤ r) (hs : |e| ≤ spanTime r) :
    Letter (chargeScale r) (fun p => evolve H e (bMode p)) := letter_base h hr hs false

theorem letter_upper (h : Packet (plane L) 1 2 r H) (hr : 1 ≤ r) (hs : |e| ≤ spanTime r) :
    Letter (chargeScale r) (fun p => evolve H e (bMode p)ᴴ) := by
  simp only [bMode_adj]
  exact letter_base h hr hs true

theorem letter_comm (h : Packet (plane L) 1 2 r H) (hr : 1 ≤ r) (hs : |e| ≤ spanTime r) :
    Letter (chargeScale r) (fun p => adOp H (evolve H e (bMode p))) := by
  refine Letter.of_sites (j:=Equiv.refl _) (f:=fun x => evolve H e (adOp H (ladder x false)))
    (fun p => ?_) (fun x => ?_) (fun p => ?_)
  · simp only [evolved_comm,bMode,transform,ad_sum,ad_smul,evolve_sum,evolve_smul,
      Equiv.refl_apply]
  · have hb := (short_radius h ((h.comm (packet_site x false)).grow (by norm_num))
      (time_short hr hs)).bound (by norm_num) (by intro i; simp [deltaSite]; split <;> norm_num)
    simp [deltaSite] at hb
    unfold chargeScale
    linarith
  rw [evolved_comm]
  refine (short_radius h ((h.comm (packet_mode p)).grow (by norm_num)) (time_short hr hs)).inc ?_
  unfold chargeScale
  push_cast
  exact le_of_eq (by ring)

theorem Letter.size (h : Letter r F) (p : Site L) : ‖F p‖ ≤ r * √(volume L) := by
  refine ((h.1 p).uniform (by norm_num)).trans_eq ?_
  have hp := volume_pos L
  have hv := Real.sqrt_pos.mpr hp
  rw [mul_assoc,show (√(volume L))⁻¹ * volume L = √(volume L) from by
    rw [inv_mul_eq_div,div_eq_iff hv.ne',← pow_two,Real.sq_sqrt hp.le]]

def pairFee (r : ℝ) := 2*r*r
def tripleFee (r : ℝ) := 2*r*pairFee r

theorem Letter.comm (hf : Letter r F) (hg : Letter r G) (p : Site L) :
    Radius (plane L) 1 2 (pairFee r*(volume L)⁻¹) (adOp (F p) (G p)) := by
  have he (J : Site L → Op (Site L)) (hj : Letter r J) :
      Radius (plane L) 1 (2*2) (r*(√(volume L))⁻¹) (J p) := by norm_num; exact hj.1 p
  refine ((he F hf).ad (he G hg) (by norm_num)).inc (le_of_eq ?_)
  have hh := Real.sq_sqrt (volume_pos L).le
  rw [show 2*(r*(√(volume L))⁻¹)*(r*(√(volume L))⁻¹) =
    pairFee r * ((√(volume L))⁻¹)^2 by unfold pairFee; ring,inv_pow,hh]

theorem Letter.pair (hf : Letter r F) (hg : Letter r G) (p : Site L) :
    ‖adOp (F p) (G p)‖ ≤ pairFee r := by
  simpa only [mul_assoc,inv_mul_cancel₀ (volume_pos L).ne',mul_one] using
    (hf.comm hg p).uniform (by norm_num)

theorem Letter.triple (hf : Letter r F) (hg : Letter r G) (hj : Letter r J) (p : Site L)
    (hr : 0 ≤ r) : ‖adOp (F p) (adOp (G p) (J p))‖ ≤ tripleFee r := by
  have hb : Radius (plane L) 1 (2*1) (pairFee r*(volume L)⁻¹) (adOp (G p) (J p)) := by
    norm_num; exact hg.comm hj p
  have ha := (hf.1 p).shrink (show (0:ℝ) ≤ 2*1 by norm_num) (by norm_num)
  refine ((ha.ad hb (by norm_num)).uniform le_rfl).trans ?_
  have hv : 1 ≤ volume L := by rw [volume_eq]; exact one_le_pow₀ (by linarith)
  have hw : (√(volume L))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hv)
  unfold tripleFee pairFee
  rw [mul_assoc _ (_*(volume L)⁻¹),mul_assoc _ (volume L)⁻¹,
    inv_mul_cancel₀ (volume_pos L).ne',mul_one]
  gcongr
  exact mul_le_of_le_one_right hr hw

end

end CubicXY.Heat
