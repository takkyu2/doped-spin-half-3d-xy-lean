module

public import CubicXY.Densities

/-! Spectral Jensen inequality and the finite Gibbs bound. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Real Finset
open scoped ComplexOrder

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {m n : Table X} {H A B : Op X}

def proj (v : Wave X) : Op X := Matrix.of fun i j => v i * conj (v j)

theorem trace_proj (v : Wave X) (A : Op X) : (proj v * A).trace = ev v A := by
  simp only [proj,trace,diag_apply,Matrix.mul_apply,of_apply,ev,mulVec,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem proj_ev (u v : Wave X) : ev u (proj v) = ev v (proj u) := by
  rw [← trace_proj,trace_mul_comm,trace_proj]

theorem proj_formula (u v : Wave X) :
    ev u (proj v) = (↑(‖∑ i, conj (u i) * v i‖^2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  simp only [proj,ev,mulVec,dotProduct,of_apply,map_sum,map_mul,starRingEnd_self_apply,
    Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem proj_nn (u v : Wave X) : 0 ≤ (ev u (proj v)).re := by
  rw [proj_formula,Complex.ofReal_re]; positivity

theorem proj_sum (h : H.IsHermitian) (u : Wave X) :
    (∑ j, (ev (mode h j) (proj u)).re) = mass u := by
  rw [← Complex.re_sum,(mode_complete h).2,← mul_one (proj u),trace_proj,ev_one,
    Complex.ofReal_re]

theorem resolve_ev (h : H.IsHermitian) (u : Wave X) (f : Config X → ℝ) :
    (ev u (resolve h (fun j => (f j : ℂ)))).re =
      ∑ j, (ev (mode h j) (proj u)).re * f j := by
  rw [← trace_proj,trace_mul_comm,trace_resolve,Complex.re_sum]
  simp [mul_comm]

theorem peierls (h : H.IsHermitian) (u : Wave X) (hu : mass u = 1) :
    Real.exp (ev u H).re ≤ (ev u (NormedSpace.exp H)).re := by
  have he := resolve_exp h 1
  simp only [Complex.ofReal_one,one_smul,one_mul] at he
  have hf := resolve_ev h u h.eigenvalues
  rw [resolve_eq] at hf
  rw [he,hf,resolve_ev]
  exact convexOn_exp.map_sum_le (fun j _ => proj_nn _ _) ((proj_sum h u).trans hu)
    (fun _ _ => Set.mem_univ _)

def part (A : Op X) := (NormedSpace.exp A).trace.re

theorem part_spectrum (h : H.IsHermitian) :
    part H = ∑ i, Real.exp (h.eigenvalues i) := by
  have he := resolve_exp h 1
  simp only [Complex.ofReal_one,one_smul,one_mul] at he
  rw [part,he,trace_resolve_one,Complex.re_sum]
  simp only [Complex.ofReal_re]

theorem part_pos (h : H.IsHermitian) : 0 < part H := by
  rw [part_spectrum h]
  exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    negMulLog x + x * Real.log y ≤ y - x := by
  rcases hx.eq_or_lt with he|hp
  · simp [← he,hy.le]
  have h := Real.log_le_sub_one_of_pos (div_pos hy hp)
  rw [Real.log_div hy.ne' hp.ne',le_sub_iff_add_le,le_div_iff₀ hp] at h
  unfold negMulLog
  linarith

theorem Mixture.upper {ψ : ι → Wave X} {p : ι → ℝ} (hm : Mixture m p ψ)
    (h : H.IsHermitian) : ent p + (moment m H).re ≤ Real.log (part H) := by
  let f (i : ι) := (ev (ψ i) H).re
  have hb : ∑ i, Real.exp (f i) ≤ part H := by
    refine (sum_le_sum (s := univ) fun i _ => peierls h (ψ i) (hm.1.1 i)).trans_eq ?_
    rw [← Complex.re_sum,hm.1.2,part]
  have hs := sum_le_sum (s := univ) fun i _ =>
    tangent (p i) _ (hm.2.1 i) (div_pos (Real.exp_pos (f i)) (part_pos h))
  simp only [Real.log_div (Real.exp_pos _).ne' (part_pos h).ne', Real.log_exp,
    mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,hm.2.2.1,one_mul,
    ← Finset.sum_div] at hs
  rw [hm.2.2.2,Complex.re_sum]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,ent]
  dsimp only [f] at hs
  linarith only [hs, (div_le_one (part_pos h)).mpr hb]

theorem upper (hm : m ∈ ensembles X) (h : H.IsHermitian) :
    entropy m + (moment m H).re ≤ Real.log (part H) := by
  rw [entropy_eq hm]
  exact Mixture.upper (own_mixture hm) h

end CubicXY.Heat
