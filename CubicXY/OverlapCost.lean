module

public import CubicXY.FourLetters

/-! The pointwise infrared inequality and its summable remainder. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {H U : Op (Site L)} {K s : ℝ}

def matter (U : Op (Site L)) (p : Site L) := hsSq (bMode p * U)
def ribbon (U : Op (Site L)) (p : Site L) := (bMode p)ᴴ * U * (bMode p)ᴴ
def content (U : Op (Site L)) (p : Site L) := hsSq (ribbon U p) + matter U p ^ 2

theorem rising_zero (H U : Op (Site L)) (p : Site L) : rising H U p 0 = ribbon U p := by
  simp [rising,ribbon]

theorem content_nn (U : Op (Site L)) (p : Site L) : 0 ≤ content U p :=
  add_nonneg (hs_nn _) (sq_nonneg _)

def remainderAt (H U : Op (Site L)) (p : Site L) (s : ℝ) :=
  trade H U (bMode p) 0 + trade H U (bMode p) s + trade H U (bMode p) (-s) +
    |cost2 H U (atTime H (bMode p) (s/2))| + |cost2 H U (atTime H (bMode p) (-(s/2)))|

theorem remainder_nn (H U : Op (Site L)) (p : Site L) (s : ℝ) : 0 ≤ remainderAt H U p s :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (trade_nn _ _ _ _) (trade_nn _ _ _ _))
    (trade_nn _ _ _ _)) (abs_nonneg _)) (abs_nonneg _)

theorem overlap_content (S : Levels H) (q : Option ℕ) (c : ℝ)
    (hm : hsSq (halfState H q c) ≤ 1) (hs : |s| ≤ 1/4) (p : Site L) :
    let U := halfState H q c
    content U p ≤ overlapEven H U p s + remainderAt H U p s := by
  dsimp only [content,matter,remainderAt]
  have he := overlap_same S.selfadjoint (S.half_herm q c) p
  rw [rising_zero] at he
  have hp := overlap_bottom S q c p hs
  dsimp only at hp
  linarith only [hp,he,S.occupation_sq q c hm (bMode p),
    le_abs_self (cost2 H (halfState H q c) (atTime H (bMode p) (s/2))),
    le_abs_self (cost2 H (halfState H q c) (atTime H (bMode p) (-(s/2))))]

def tradePrice (r : ℝ) := r^2 + (pairFee r)^2*r^2
def remainderPrice (K : ℝ) := 3*tradePrice (chargeScale K) + 2*fourPrice (chargeScale K)

theorem short_trade (h : Packet (plane L) 1 2 K H) (hr : 1 ≤ K) (hm : hsSq U ≤ 1)
    (hs : |s| ≤ spanTime K) :
    ∑ p, trade H U (bMode p) s ≤ tradePrice (chargeScale K) * volume L := by
  have hf := letter_lower h hr hs
  have hg := letter_upper h hr hs
  have hz : Letter (chargeScale K) (fun p : Site L => bMode p) := by
    simpa only [evolve_zero] using! letter_lower h hr (e:=0)
      (by rw [abs_zero]; exact (span_pos hr).le)
  have hl {G : Site L → Op (Site L)} (hg : Letter (chargeScale K) G) :
      ∑ p, hsSq (G p * U) ≤ (chargeScale K)^2 * volume L :=
    (hg.2 U).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (sq_nonneg _) hm) (volume_pos L).le)
  rw [tradePrice,add_mul,mul_assoc ((pairFee _)^2)]
  simp only [trade,sum_add_distrib]
  refine add_le_add (hl hf) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl hz) (sq_nonneg _))
  rw [Finset.mul_sum]
  exact sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hz.pair hg p) _) (hs_nn _)

theorem short_four (hh : H.IsHermitian) (h : Packet (plane L) 1 2 K H) (hr : 1 ≤ K)
    (hu : U.IsHermitian) (hm : hsSq U ≤ 1) (hs : |s| ≤ spanTime K) :
    ∑ p, |cost2 H U (atTime H (bMode p) s)| ≤ fourPrice (chargeScale K) * volume L := by
  have hn : |-s| ≤ spanTime K := by rwa [abs_neg]
  have ha : Letter (chargeScale K) (fun p => (evolve H (-s) (bMode p))ᴴ) := by
    simp only [evolve_adj hh,neg_neg]
    exact letter_upper h hr hs
  exact four_price hh hu hm (by unfold chargeScale; linarith) (letter_lower h hr hn)
    ha (letter_comm h hr hn)

theorem sum_remainder (hh : H.IsHermitian) (h : Packet (plane L) 1 2 K H) (hr : 1 ≤ K)
    (hu : U.IsHermitian) (hm : hsSq U ≤ 1) (hs : |s| ≤ spanTime K) :
    ∑ p, remainderAt H U p s ≤ remainderPrice K * volume L := by
  have hp := span_pos hr
  have he : |s/2| ≤ spanTime K := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  simp only [remainderAt,sum_add_distrib,remainderPrice]
  linarith only [short_trade h hr hm hs,short_trade h hr hm (s:=0) (by simpa using hp.le),
    short_trade h hr hm (s:=-s) (by rwa [abs_neg]),short_four hh h hr hu hm he,
    short_four hh h hr hu hm (s:=-(s/2)) (by rwa [abs_neg])]

theorem twist_packet (t T μ : ℝ) (L : ℕ) (k : Axis) (a : ℝ) :
    Packet (plane L) 1 2 (sizeRate t T μ) (twisted t T μ L k a) :=
  (packet_twist _ _ _ _ _ _).inc (by linarith [size_min t T μ])

theorem twist_remainder (h : 0 ≤ t/T) (μ : ℝ) (hq : admissible (Site L) q)
    (k : Axis) (a : ℝ) (hs : |s| ≤ spanTime (sizeRate t T μ)) :
    let H := twisted t T μ L k a
    let U := plate t T μ L q k a
    (∀ p, content U p ≤ overlapEven H U p s + remainderAt H U p s) ∧
      ∑ p, remainderAt H U p s ≤ remainderPrice (sizeRate t T μ) * volume L := by
  obtain ⟨S⟩ := levels_twisted t T μ L k a
  have hm := plate_bound h μ hq k a
  have hr := size_min t T μ
  exact ⟨overlap_content S _ _ hm (hs.trans (span_le hr)),
    sum_remainder S.selfadjoint (twist_packet _ _ _ _ _ _) hr (S.half_herm _ _) hm hs⟩

end CubicXY.Heat
