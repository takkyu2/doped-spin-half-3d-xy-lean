module

public import CubicXY.AdFlow

/-! Summable local expansions tested by continuous real linear maps. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {F : Chart L X} {w : Site L → ℝ} {m : ℕ} {r : ℝ}

/-- A word of length n costs r^n. The probe formulation also admits
convergent sums without selecting a representation of an operator. -/
def Radius (F : Chart L X) (w : Site L → ℝ) (r a : ℝ) (A : Op X) :=
  0 ≤ a ∧ ∀ (P : EndOp X) (K : ℝ), 0 ≤ K →
    (∀ {n b B}, Packet F w n b B → ‖P B‖ ≤ K * r^n * b) → ‖P A‖ ≤ K * a

namespace Radius

theorem of_packet (h : Packet F w n a A) (hr : 0 ≤ r) : Radius F w r (r^n*a) A := by
  refine ⟨mul_nonneg (pow_nonneg hr _) h.nn,fun P K _ hk => ?_⟩
  rw [← mul_assoc]; exact hk h

theorem inc (h : Radius F w r a A) (hab : a ≤ b) : Radius F w r b A :=
  ⟨h.1.trans hab,fun P K hk hp => (h.2 P K hk hp).trans (mul_le_mul_of_nonneg_left hab hk)⟩

theorem shrink (h : Radius F w r a A) {s : ℝ} (hs : 0 ≤ s) (hle : s ≤ r) :
    Radius F w s a A := by
  refine ⟨h.1,fun P K hk hp => h.2 P K hk fun {n b B} hb => (hp hb).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hle n)
    hk) hb.nn

theorem bound (h : Radius F w r a A) (hr : 1 ≤ r) (hw : ∀ x, 0 ≤ w x) :
    ‖A‖ ≤ a * ∑ x, w x := by
  rw [mul_comm]
  have he := sum_nonneg (s:=univ) fun x _ => hw x
  refine h.2 (ContinuousLinearMap.id ℝ _) _ he fun {n b B} hb => (hb.bound hw).trans ?_
  rw [mul_comm b]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right he (one_le_pow₀ hr)) hb.nn

theorem uniform (h : Radius F 1 r a A) (hr : 1 ≤ r) : ‖A‖ ≤ a * volume L := by
  simpa only [Pi.one_apply,sum_const,card_univ,nsmul_eq_mul,mul_one,volume] using
    h.bound hr (fun _ => zero_le_one)

theorem ad (h : Radius F 1 (2*r) a A) (k : Radius F w (2*r) b B) (hr : 0 ≤ r) :
    Radius F w r (2*a*b) (adOp A B) := by
  have ha := h.1
  have hb := k.1
  refine ⟨by positivity,fun P K hk hp => ?_⟩
  have hl (m : ℕ) : (m : ℝ) * r^m ≤ (2*r)^m := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_nonneg hr _)
  have step {n d D} (hd : Packet F w n d D) :
      ‖P (adOp A D)‖ ≤ (K * (2*a)) * (2*r)^n * d := by
    let R : EndOp X := rightOp D - leftOp D
    have hD := hd.nn
    have hh : (K*(2*a))*(2*r)^n*d = (K*2*(2*r)^n*d)*a := by ring
    rw [hh]
    refine h.2 (P.comp R) _ (by positivity) fun {m c C} hc => (hp (hc.comm hd)).trans ?_
    have hC := hc.nn
    calc
      _ = (K*2*d*c) * ((m:ℝ)*r^m) * ((n:ℝ)*r^n) := by rw [pow_add]; ring
      _ ≤ (K*2*d*c) * (2*r)^m * (2*r)^n := by gcongr <;> apply hl
      _ = _ := by ring
  rw [← mul_assoc]
  exact k.2 (P.comp (bracket A)) (K*(2*a)) (by positivity) (by exact fun h' => step h')

end Radius

theorem Packet.iterate (h : Packet F 1 2 a H) (k : Packet F w 4 b B) (j : ℕ) :
    Packet F w (4+2*j) ((16*a)^j*j.factorial*b) ((bracket H ^ j) B) := by
  induction j with
  | zero => simpa using k
  | succ j ih =>
    rw [pow_succ' (bracket H),mul_apply_eq_comp,bracket_apply,
      show 4 + 2 * (j+1) = 2 + (4 + 2*j) by omega]
    refine (h.comm ih).inc ?_
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_one,pow_succ]
    have hk := h.nn
    have hb := k.nn
    have hl : 2 * (2:ℝ) * (4 + 2*j) ≤ 16 * (j+1:ℝ) := by linarith
    convert mul_le_mul_of_nonneg_right hl
      (show 0 ≤ a * ((16*a)^j * j.factorial * b) by positivity) using 1 <;> push_cast <;> ring

theorem short_radius (h : Packet F 1 2 a H) (k : Packet F w 4 b B) {s : ℝ}
    (hs : |s| * (256 * a) ≤ 1/2) :
    Radius F w 4 (512*b) (evolve H s B) := by
  have ha := h.nn
  have hb := k.nn
  refine ⟨by positivity,fun P K hk hp => ?_⟩
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (K*256*b)
  rw [show K*256*b*(1-1/2:ℝ)⁻¹ = K*(512*b) by ring] at hg
  refine (P.hasSum (evolve_series H B s)).norm_le_of_bounded hg fun j => ?_
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg j.factorial : (0:ℝ) ≤ _)]
  refine (mul_le_mul_of_nonneg_left (hp (h.iterate k j)) (by positivity)).trans ?_
  have hj : (0:ℝ) < j.factorial := by positivity
  calc
    _ = K*256*b*(|s| * (256*a))^j := by
      rw [pow_add,pow_mul]
      have ht : ((4:ℝ)^2)^j * (16*a)^j = (256*a)^j := by
        rw [← mul_pow]; congr 1; ring
      rw [mul_pow |s|,← ht]
      field_simp
      ring
    _ ≤ _ := by gcongr

end CubicXY.Heat
