module

public import CubicXY.EntropyDual
public import CubicXY.Clustering

/-! Uniform cost of mixing two states, independent of the dimension. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Real Finset
open scoped ComplexOrder

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {m n : Table X} {H A B : Op X}

theorem inv_bound (h : H.IsHermitian) (q : Config X → ℝ) (hq : ∀ j, 0 < q j)
    (hq' : ∀ j, h.eigenvalues j ≤ q j) (u : Wave X) {p : ℝ}
    (hp : ∀ v, p * (ev v (proj u)).re ≤ 2 * (ev v H).re) :
    p * (ev u (functional h fun i => (q i)⁻¹)).re ≤ 2 := by
  let K := functional h fun i => (q i)⁻¹
  have hk : K.IsHermitian := functional_herm _ _
  have hk0 : 0 ≤ (ev u K).re := by
    rw [show K = resolve h _ from rfl,resolve_ev]
    exact sum_nonneg fun j _ => mul_nonneg (proj_nn _ _) (inv_nonneg.mpr (hq j).le)
  have hl : (ev (K *ᵥ u) H).re ≤ (ev u K).re := by
    rw [ev_post,hk.eq]
    have he : K * H * K = functional h (fun i =>
        (q i)⁻¹ * h.eigenvalues i * (q i)⁻¹) := by
      have hd : functional h h.eigenvalues = H := resolve_eq h
      conv_lhs => enter [1,2]; rw [← hd]
      rw [show K = functional h (fun i => (q i)⁻¹) from rfl,functional_mul,functional_mul]
    rw [he]
    unfold K functional
    rw [resolve_ev,resolve_ev]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (proj_nn _ _)
    have hi := hq i
    field_simp
    exact hq' i
  have he : (ev (K *ᵥ u) (proj u)).re = (ev u K).re ^ 2 := by
    rw [proj_ev,proj_formula]
    change ((↑(‖ev u K‖ ^ 2 : ℝ) : ℂ)).re = _
    conv_lhs => rw [ev_real hk u, Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_re]
  have hw := hp (K *ᵥ u)
  rw [he] at hw
  change p * (ev u K).re ≤ 2
  rcases hk0.eq_or_lt with he|ht
  · rw [← he,mul_zero]; norm_num
  exact (mul_le_mul_iff_left₀ ht).mp (by nlinarith)

theorem per_vector (h : H.IsHermitian) (q : Config X → ℝ) (hq : ∀ j, 0 < q j)
    (hq' : ∀ j, h.eigenvalues j ≤ q j) (u : Wave X) (hu : mass u = 1)
    {p : ℝ} (hp : 0 ≤ p)
    (hb : ∀ v, p * (ev v (proj u)).re ≤ 2 * (ev v H).re) :
    -p * (ev u (functional h fun i => Real.log (q i))).re ≤ negMulLog p + 2*p := by
  rcases hp.eq_or_lt with he|hpos
  · simp [← he]
  have hg (i) : Real.log p - Real.log (q i) ≤ p * (q i)⁻¹ := by
    rw [← Real.log_div hpos.ne' (hq i).ne',← div_eq_mul_inv]
    exact (Real.log_le_sub_one_of_pos (div_pos hpos (hq i))).trans (by linarith)
  have hi := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hg i) (proj_nn (mode h i) u)
  have hm := inv_bound h q hq hq' u hb
  simp only [functional,resolve_ev] at hm ⊢
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,proj_sum h u,hu,one_mul,
    mul_left_comm _ p,← Finset.mul_sum] at hi
  unfold negMulLog
  nlinarith

theorem dominance_cost (k : H.IsHermitian) (q : Config X → ℝ) (hq : ∀ j, 0 < q j)
    (hq' : ∀ j, k.eigenvalues j ≤ q j) (hm : m ∈ ensembles X)
    (hb : ∀ v, (moment m (proj v)).re ≤ 2 * (ev v H).re) :
    -(moment m (functional k fun i => Real.log (q i))).re ≤ entropy m + 2 := by
  let e := (data_pos (ensemble_family hm)).isHermitian
  have hw : Mixture m e.eigenvalues (mode e) := own_mixture hm
  have hn (i) (v : Wave X) :
      e.eigenvalues i * (ev v (proj (mode e i))).re ≤ 2 * (ev v H).re := by
    refine le_trans ?_ (hb v)
    rw [hw.2.2.2,proj_ev,Complex.re_sum]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact single_le_sum (fun j _ => mul_nonneg (hw.2.1 j) (proj_nn (mode e j) v)) (mem_univ i)
  have hs := sum_le_sum (s := univ) fun i _ =>
    per_vector k q hq hq' _ (mode_unit e i) (hw.2.1 i) (hn i)
  rw [hw.2.2.2,Complex.re_sum,entropy_eq hm]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp only [neg_mul,Finset.sum_neg_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    hw.2.2.1,mul_one] at hs
  exact hs

theorem middle {s : Table X} (h : Mid s m n) (A : Op X) :
    (moment s A).re = ((moment m A).re + (moment n A).re) / 2 := by
  rw [← h.eq,moment_eq,moment_eq,moment_eq,data_split,Matrix.add_mul,
    Matrix.smul_mul,Matrix.smul_mul,trace_add,trace_smul,trace_smul]
  simp only [Complex.add_re,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem moment_proj (m : Table X) (u : Wave X) : moment m (proj u) = ev u (data m) := by
  rw [moment_eq,trace_mul_comm,trace_proj]

theorem moment_proj_nonneg (hm : m ∈ ensembles X) (v : Wave X) :
    0 ≤ (moment m (proj v)).re := by
  obtain ⟨ψ,he⟩ := ensemble_family hm
  rw [he,moment_family,Complex.re_sum]
  exact sum_nonneg (fun _ _ => proj_nn _ _)

theorem mix_cost {s : Table X} (hs : s ∈ ensembles X)
    (hm : m ∈ ensembles X) (hn : n ∈ ensembles X) (h : Mid s m n) :
    entropy s ≤ (entropy m + entropy n)/2 + 3 := by
  let k := (data_pos (ensemble_family hs)).isHermitian
  let p := k.eigenvalues
  have hw : Mixture s p (mode k) := own_mixture hs
  let d : ℝ := Fintype.card (Config X)
  have hd : 0 < d := by unfold d; positivity
  let q i := p i + d⁻¹
  have hq (i) : 0 < q i := add_pos_of_nonneg_of_pos (hw.2.1 i) (inv_pos.mpr hd)
  have hq' (i) : k.eigenvalues i ≤ q i := le_add_of_nonneg_right (inv_pos.mpr hd).le
  have h₁ := dominance_cost k q hq hq' hm fun v => by
    rw [← moment_proj,middle h]
    linarith [moment_proj_nonneg hn v]
  have h₂ := dominance_cost k q hq hq' hn fun v => by
    rw [← moment_proj,middle h]
    linarith [moment_proj_nonneg hm v]
  have h₃ : entropy s + (moment s (functional k fun i => Real.log (q i))).re ≤ 1 := by
    rw [entropy_eq hs,functional_moment,ent,← Finset.sum_add_distrib]
    refine le_trans (sum_le_sum fun i _ => tangent (p i) (q i) (hw.2.1 i) (hq i)) ?_
    simp only [q,add_sub_cancel_left,Finset.sum_const,card_univ,nsmul_eq_mul]
    exact (mul_inv_cancel₀ hd.ne').le
  rw [middle h] at h₃
  linarith

end CubicXY.Heat
