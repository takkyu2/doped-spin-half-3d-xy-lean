module

public import CubicXY.SlabInsert

/-! Uniform support estimates for the two error terms in the window. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {F : Chart L X} {r e : ℝ}

def spanTime (K : ℝ) := 1 / (1024 * K)
def slabCost (K : ℝ) := 512*K + 2*(512*K)*(512*K)
def tagCost (K : ℝ) := 2*(512*K)*(16*2)

theorem span_pos (hr : 1 ≤ r) : 0 < spanTime r := by
  unfold spanTime; have : 0 < r := by linarith
  positivity

theorem span_le (hr : 1 ≤ r) : spanTime r ≤ 1/4 := by
  rw [spanTime,div_le_iff₀ (by linarith)]
  linarith

theorem time_short (hr : 1 ≤ r) (hs : |a| ≤ spanTime r) : |a| *(256*r) ≤ 1/2 := by
  rw [spanTime,le_div_iff₀ (by linarith)] at hs
  linarith

theorem Radius.average {f : ℝ → Op X} (hc : Continuous f) (hab : a ≤ b)
    (hl : b-a ≤ 1) (hd : 0 ≤ d) (hf : ∀ s ∈ Set.Icc a b, Radius F 1 r d (f s)) :
    Radius F 1 r d (∫ s in a..b, f s) := by
  refine ⟨hd,fun P K hk hp => ?_⟩
  rw [← P.intervalIntegral_comp_comm (hc.intervalIntegrable a b)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=K*d) ?_).trans ?_
  swap
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact mul_le_of_le_one_right (by positivity) hl
  intro s hs
  rw [Set.uIoc_of_le hab] at hs
  exact (hf s ⟨hs.1.le,hs.2⟩).2 P K hk hp

theorem short_mean (hh : Packet F 1 2 r H) (ha : Packet F 1 2 r A) (hr : 1 ≤ r)
    (he : e = spanTime r) (hs : a ∈ Set.Icc (-e) e) :
    Radius F 1 4 (512*r) (integrated H A (-e) a) := by
  have he' := he.le.trans (span_le hr)
  refine Radius.average (by fun_prop) hs.1 (by linarith [hs.2]) (by linarith) ?_
  intro s hs'
  exact short_radius hh (ha.grow (by norm_num)) (time_short hr
    (by rw [← he,abs_le]; exact ⟨hs'.1,hs'.2.trans hs.2⟩))

theorem moved_force (H A B : Op X) (e s : ℝ) :
    evolve H (-e) (forceOp H A B s) = evolve H (s-e) B +
      adOp (integrated H A (-e) (s-e)) (evolve H (s-e) A) := by
  have hv (A B : Op X) :
      evolve H (-e) (adOp A B) = adOp (evolve H (-e) A) (evolve H (-e) B) := by
    rw [adOp,adOp,← evolve_mul,← evolve_mul]
    simp only [evolve,mul_sub,sub_mul]
  rw [forceOp,evolve_add,hv,moved_push,evolve_twice,evolve_twice,neg_add_eq_sub]

theorem residual_bound (hh : Packet F 1 2 r H) (ha : Packet F 1 2 r A)
    (hb : Packet F 1 2 r B) (hr : 1 ≤ r) (he : e = spanTime r) :
    ‖residual H A B e‖ ≤ slabCost r * volume L := by
  have hp := span_pos hr
  have hv : Continuous (forceOp H A (-B)) := by
    change Continuous (fun x => forceOp H A (-B) x)
    fun_prop
  rw [residual,← moving_apply,
    ← (moving H (-e)).intervalIntegral_comp_comm (hv.intervalIntegrable 0 (2*e))]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=slabCost r * volume L)
    ?_).trans ?_
  swap
  · rw [sub_zero,abs_of_pos (by linarith : 0 < 2*e)]
    exact mul_le_of_le_one_right (by
      unfold slabCost; have := volume_pos L; have : 0 < r := by linarith
      positivity) (by linarith [span_le hr])
  intro s hs
  rw [Set.uIoc_of_le (by linarith)] at hs
  have hx : s-e ∈ Set.Icc (-e) e := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have ht := time_short (a:=s-e) hr (by rw [← he,abs_le]; exact hx)
  have hy : Radius F 1 (2*2) (512*r) (integrated H A (-e) (s-e)) := by
    norm_num; exact short_mean hh ha hr he hx
  have hz : Radius F 1 (2*2) (512*r) (evolve H (s-e) A) := by
    norm_num; exact short_radius hh (ha.grow (by norm_num)) ht
  rw [moving_apply,moved_force,slabCost,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((short_radius hh (hb.neg.grow (by norm_num)) ht).uniform (by norm_num))
    ((hy.ad hz (by norm_num)).uniform (by norm_num)))

theorem tag_bound {H A : Two L} (hh : Packet (duplexPlane L) 1 2 r H)
    (ha : Packet (duplexPlane L) 1 2 r A) (hr : 1 ≤ r) (he : e = spanTime r) :
    ‖adOp (integrated H A (-e) 0) (tagMean L)‖ ≤ tagCost r := by
  have hp := span_pos hr
  have hy : Radius (duplexPlane L) 1 (2*2) (512*r) (integrated H A (-e) 0) := by
    norm_num; exact short_mean hh ha hr he ⟨by linarith,by linarith⟩
  have hz := Radius.of_packet (packet_tag L) (by norm_num : (0:ℝ) ≤ 2*2)
  refine ((hy.ad hz (by norm_num)).uniform (by norm_num)).trans_eq ?_
  have := volume_pos L
  unfold tagCost
  field_simp
  ring

end CubicXY.Heat
