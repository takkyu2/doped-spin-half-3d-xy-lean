module

public import CubicXY.TwoStep
public import CubicXY.SectorPeak

/-! Positive Fourier weights after subtracting the full zero mode. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {m : Table (Site L)} {w : ℝ}

def SpectrumAt (m : Table (Site L)) (w : ℝ) : Prop :=
  ∃ f : Site L → ℝ, (∀ p, 0 ≤ f p) ∧ ∀ x, boxPair m x - (w:ℂ) = seriesBox f x

theorem remove_atom (f : Site L → ℝ) (hf : ∀ p, 0 ≤ f p)
    (he : ∀ x, boxPair m x = seriesBox f x) : SpectrumAt m (f 0 / volume L) := by
  let g (p : Site L) := if p = 0 then 0 else f p
  have hh (p : Site L) : 0 ≤ g p := by unfold g; split <;> simp [hf]
  refine ⟨g,hh,fun x => ?_⟩
  have hi (p : Site L) : conj (tone p x) * (g p:ℂ) =
      conj (tone p x) * (f p:ℂ) - if p = 0 then (f 0:ℂ) else 0 := by
    by_cases hp : p = 0 <;> simp [g,hp]
  rw [he,seriesBox,seriesBox]
  simp only [hi,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,
    Complex.ofReal_inv,Complex.ofReal_mul,mul_sub,div_eq_inv_mul]

def magnified (f : Site L → ℝ) (x : X → Site L) (p : Site L) :=
  ‖∑ i, tone p (x i)‖^2 * f p

theorem window_series (f : Site L → ℝ) (x : X → Site L) (z : Site L) :
    ∑ i, ∑ j, seriesBox f (z + (x i - x j)) = seriesBox (magnified f x) z := by
  simp only [seriesBox,← Finset.mul_sum]
  congr 1
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [magnified,Complex.ofReal_mul,Complex.ofReal_pow,← Complex.conj_mul',map_sum]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [tone_add,tone_sub,map_mul,map_mul,starRingEnd_self_apply]
  ring

theorem series_origin (f : Site L → ℝ) (hf : ∀ p, 0 ≤ f p) (z : Site L) :
    ‖seriesBox f z‖ ≤ (seriesBox f 0).re := by
  have hi := seriesBox_error f (fun _ => 0) hf z
  simpa [seriesBox,Complex.re_sum] using hi

theorem SpectrumAt.control (h : SpectrumAt m w) (x : X → Site L) (z : Site L) :
    ‖∑ i, ∑ j, (boxPair m (z + (x i - x j)) - (w:ℂ))‖ ≤
    (∑ i, ∑ j, (boxPair m (x i - x j) - (w:ℂ))).re := by
  obtain ⟨f,hf,he⟩ := h
  simp only [he,window_series]
  have hi := series_origin (magnified f x) (fun p => mul_nonneg (sq_nonneg _) (hf p)) z
  rw [← window_series f x 0] at hi
  simpa only [zero_add] using hi

end CubicXY.Heat
