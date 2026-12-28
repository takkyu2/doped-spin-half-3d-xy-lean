module

public import CubicXY.CutTrace

/-! A finite-volume bound on the expectation of the local source. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {X : Type} [Fintype X] {A B C : Op X} {a b c : ℝ} {n : ℕ}

open scoped ComplexOrder

variable {K : Op X} {D : Inc X} {L : List (Cut X)} {i : Cut X}
  {u v : ℝ} {m : ℕ}

def loss (p : Table X) (A : Op X) := Real.log (part A) - entropy p - (moment p A).re

theorem loss_nonneg {p : Table X} (hp : p ∈ ensembles X) (h : A.IsHermitian) :
    0 ≤ loss p A := by
  unfold loss
  linarith [upper hp h]

theorem bill_bound (δ c : ℝ) (_hv : 0 < v) (m : ℕ) :
    bill (Real.exp (v*δ)) (2*v) c m ≤
    Real.exp (v * (δ + 2 * Real.exp c / m)) := by
  rw [bill,mul_add v,Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem source_bound {p : Table X} (hp : p ∈ ensembles X)
    {H : Op X} (hh : H.IsHermitian) (hk : (deck L K).IsHermitian)
    (he : EntryPos K) (δ : ℝ) (hv : 0 < v) (n : ℕ)
    (hl : ∀ i ∈ L, Good (periods n:ℝ)⁻¹ (Real.exp (v*δ)) (2*v) i)
    (hc : ∀ i ∈ L, Cheap c i) (hx : L.Pairwise Distinct) (hi : ∀ i ∈ L, Idle i K)
    (hflow : flow H (periods n:ℝ)⁻¹ = pulses L) :
    (moment p H).re ≤ loss p (deck L K) +
      (periods n:ℝ) * (L.length * (v * (δ + 2 * Real.exp c / periods n))) := by
  have hg := golden hk hh n
  rw [splitTrace,hflow] at hg
  have hu := total_bill hk he (Real.exp_pos _).le (by positivity) n hl hc hx hi
  have hd : 0 ≤ bill (Real.exp (v*δ)) (2*v) c (periods n) := by
    unfold bill; positivity
  have hb := pow_le_pow_left₀ (pow_nonneg hd L.length)
    (pow_le_pow_left₀ hd (bill_bound δ c hv _) L.length) (periods n)
  have hz := Real.log_le_log (part_pos (hk.add hh)) ((hg.trans hu).trans
    (mul_le_mul_of_nonneg_right hb (part_pos hk).le))
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,
    Real.log_mul (Real.exp_pos _).ne' (part_pos hk).ne',Real.log_exp] at hz
  have ho := upper hp (hk.add hh)
  rw [moment_add,Complex.add_re] at ho
  unfold loss
  linarith

theorem sign_limit {g : ℕ → ℝ} {k : ℕ → ℕ} (h : Tendsto g atTop (𝓝 0))
    {d : ℝ} (hd : 0 < d) (ht : Tendsto (fun L => (k L:ℝ)/volume L) atTop (𝓝 d))
    (c x : ℝ)
    (he : ∀ n : ℕ, ∀ δ : ℝ, 0 < δ → ∃ v : ℝ, 0 < v ∧
      ∀ᶠ L in atTop, (periods n:ℝ) * v * (k L : ℝ) * (x - (δ + 2 * Real.exp c / periods n)) ≤
        volume L * g L) : x ≤ 0 := by
  have hx (n : ℕ) (δ : ℝ) (hδ : 0 < δ) : x ≤ δ + 2 * Real.exp c / periods n := by
    obtain ⟨v,hv,hv'⟩ := he n δ hδ
    have hy := (ht.const_mul ((periods n:ℝ)*v)).mul_const (x-(δ + 2 * Real.exp c / periods n))
    have hb : (periods n:ℝ) * v * d * (x - (δ + 2 * Real.exp c / periods n)) ≤ 0 := by
      apply le_of_tendsto_of_tendsto hy h
      filter_upwards [hv'] with L hL
      have hg := volume_pos L
      simp only [← mul_div_assoc,div_mul_eq_mul_div]
      exact (div_le_iff₀ hg).mpr (by linarith)
    have hn : 0 < (periods n : ℝ) := by exact_mod_cast periods_pos n
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hb (by positivity))
  have hy := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp periods_limit
  have hu := (tendsto_const_nhds (x := 2 * Real.exp c)).div_atTop hy
  by_contra! hn
  have hb := ge_of_tendsto ((tendsto_const_nhds (x := x/2)).add hu)
    (.of_forall fun n => hx n (x/2) (by linarith))
  linarith

end CubicXY.Heat
