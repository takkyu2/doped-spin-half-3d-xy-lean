module

public import CubicXY.WindowState

/-! Charge conservation and the volume-order bound for the integrated colour current. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

def windowB (t T μ : ℝ) (L : ℕ) (k : Axis) (a : ℝ) :=
  let e := spanTime (sizeRate t T μ)
  integrated (lift2 (twisted t T μ L k a)) (colorCurrent t T L k a) (-e) e

theorem colorCurrent_herm (t T : ℝ) (L : ℕ) (k : Axis) (a : ℝ) :
    (colorCurrent t T L k a).IsHermitian := by
  rw [IsHermitian,colorCurrent,speed,conjTranspose_sub,conjTranspose_smul,conjTranspose_smul,
    (oddPart_hermitian _).eq,(even_herm _).eq,star_trivial,star_trivial]

theorem packet_current (t T μ : ℝ) (L : ℕ) (k : Axis) (a : ℝ) :
    Packet (duplexPlane L) 1 2 (sizeRate t T μ) (colorCurrent t T L k a) := by
  have h : Packet (duplexPlane L) 1 2 (|t/T| * 2) (swapHop t T L k) := by
    rw [swapHop,rake,← Finset.smul_sum,Complex.coe_smul]
    exact (packet_swap _).realScale _
  rw [colorCurrent,speed]
  refine ((h.odd.realScale _).sub (h.even.realScale _)).inc ?_
  unfold sizeRate
  linarith [abs_nonneg (μ/T),abs_nonneg (t/T),
    mul_le_mul_of_nonneg_right (abs_sin_le_one a) (abs_nonneg (t/T)),
    mul_le_mul_of_nonneg_right (abs_cos_le_one a) (abs_nonneg (t/T))]

theorem packet_stress (t T μ : ℝ) (L : ℕ) (k : Axis) (a : ℝ) :
    Packet (duplexPlane L) 1 2 (sizeRate t T μ) (waveBond (sameHop t T L k) a) := by
  have h : Packet (duplexPlane L) 1 2 (|t/T| * (2*1)) (sameHop t T L k) := by
    rw [sameHop,rake,← Finset.smul_sum,Complex.coe_smul]
    simpa only [ordinary,directed,lift2_sum] using!
      (packet_hopping L k).double.realScale (t/T)
  rw [waveBond,Complex.coe_smul,Complex.coe_smul]
  refine ((h.even.realScale _).add (h.odd.realScale _)).inc ?_
  unfold sizeRate
  linarith [abs_nonneg (μ/T),abs_nonneg (t/T),
    mul_le_mul_of_nonneg_right (abs_sin_le_one a) (abs_nonneg (t/T)),
    mul_le_mul_of_nonneg_right (abs_cos_le_one a) (abs_nonneg (t/T))]

theorem window_main (h : 0 ≤ t/T) (μ : ℝ) (hq : admissible (Site L) q) (k : Axis)
    (z : Site L) (a : ℝ) :
    ∃ r, Second (fun d => (windowAmp t T μ q k z 1 a d).re) r ∧
      |r - mass (windowB t T μ L k a *ᵥ windowWave t T μ q k z a)| ≤
        slabCost (sizeRate t T μ) * volume L := by
  obtain ⟨r,hr,hb⟩ := insert_main (window_max h μ hq k z a) (lift_herm (twisted_herm t T μ L k a))
    (colorCurrent_herm t T L k a) (wave_herm (sameHop t T L k) a) (spanTime (sizeRate t T μ))
  exact ⟨r,hr,hb.trans (residual_bound (packet_pair _ _ _ _ _ _)
    (packet_current _ _ _ _ _ _) (packet_stress _ _ _ _ _ _) (size_min _ _ _) rfl)⟩

theorem plain_pos (h : 0 ≤ t/T) (μ : ℝ) (q : Option ℕ) (k : Axis) (z : Site L) :
    PhasePos (windowAmp t T μ q k z 1) := windowAmp_pos h μ q k z (by rw [fold_one]; exact one_pos _)

theorem window_bound (h : 0 ≤ t/T) (μ : ℝ) (hq : admissible (Site L) q) (k : Axis)
    (z : Site L) (a : ℝ) :
    mass (windowB t T μ L k a *ᵥ windowWave t T μ q k z a) ≤
      2 * slabCost (sizeRate t T μ) * volume L := by
  obtain ⟨r,hr,hb⟩ := window_main h μ hq k z a
  obtain ⟨s,hs,hc⟩ := window_main h μ hq k z 0
  have he := (plain_pos h μ q k z).curvature (x:=a) hs hr
  linarith [(abs_le.mp hb).1,(abs_le.mp hc).1,
    mass_nonneg (windowB t T μ L k 0 *ᵥ windowWave t T μ q k z 0)]

theorem tagged_pos (h : 0 ≤ t/T) (μ : ℝ) (q : Option ℕ) (k : Axis) (z : Site L) :
    let f := windowAmp t T μ q k z 1
    let g := windowAmp t T μ q k z (tagMean L)
    PhasePos (fun x y => f x y + g x y) ∧ PhasePos (fun x y => f x y - g x y) := by
  constructor
  · convert windowAmp_pos h μ q k z (tag_sign L).1 using 1
    funext a d
    simp only [windowAmp,inserted,mul_add,add_mul,ev_add]
  convert windowAmp_pos h μ q k z (tag_sign L).2 using 1
  funext a d
  simp only [windowAmp,inserted,mul_sub,sub_mul,ev_sub]

def windowSignal (t T μ : ℝ) (q : Option ℕ) (k : Axis) (z : Site L) (a : ℝ) :=
  let v := windowWave t T μ q k z a
  (br (tagMean L *ᵥ v) (windowB t T μ L k a *ᵥ v)).re

theorem window_compare (h : 0 ≤ t/T) (μ : ℝ) (hq : admissible (Site L) q) (k : Axis)
    (z : Site L) (a s : ℝ) :
    2*s*windowSignal t T μ q k z a ≤
      2*s^2*(1 - mass (windowWave t T μ q k z a)) +
        slabCost (sizeRate t T μ) * volume L + 2*|s| * tagCost (sizeRate t T μ) := by
  obtain ⟨r,hr,hb⟩ := window_main h μ hq k z 0
  obtain ⟨w,hw,hw'⟩ := insert_mixed (window_max h μ hq k z a) (tag_herm L)
    (lift2 (twisted t T μ L k a)) (colorCurrent t T L k a) (waveBond (sameHop t T L k) a)
    (spanTime (sizeRate t T μ))
  have hv : |w - windowSignal t T μ q k z a| ≤ tagCost (sizeRate t T μ) :=
    hw'.trans (tag_bound (packet_pair _ _ _ _ _ _) (packet_current _ _ _ _ _ _) (size_min _ _ _) rfl)
  obtain ⟨c,hc⟩ := insert_second (lift2 (twisted t T μ L k a)) (colorCurrent t T L k a)
    (waveBond (sameHop t T L k) a) (tagMean L) (spanTime (sizeRate t T μ))
    (windowWave t T μ q k z a)
  obtain ⟨hp,hn⟩ := tagged_pos h μ q k z
  have hs := PhasePos.cross (f:=windowAmp t T μ q k z 1)
    (g:=windowAmp t T μ q k z (tagMean L)) hp hn (x:=a) hr hc hw s
  rw [windowAmp_plain,windowAmp_plain,window_one _ _ _ hq] at hs
  have ht := mul_le_mul_of_nonneg_left hv (abs_nonneg s)
  rw [← abs_mul] at ht
  linarith [(abs_le.mp hb).1,(abs_le.mp ht).1,
    mass_nonneg (windowB t T μ L k 0 *ᵥ windowWave t T μ q k z 0)]

end CubicXY.Heat
