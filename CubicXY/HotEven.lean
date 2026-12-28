module

public import CubicXY.HotSign

/-! Suppressing the contribution of configurations without a mobile letter. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset
open scoped ComplexOrder

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X ↪ Cell} {t T μ : ℝ}
  {ω η : State} {r : Table Layers} {a b : Row X}

theorem Paired.mobile (hr : Paired t T μ r) (ht : 0 < t) (hT : 0 < T)
    (f : X ↪ Cell) (ha : Mobile a) (hb : Mobile b) (he : Sector true a b) :
    0 ≤ localAmp r f a b := by
  obtain ⟨n,j,rfl⟩ := grid_contains f
  rw [localAmp,← face_pull hr.1.1,panel_pull (ensemble_family (face_ensemble hr.1.1 _))]
  refine Finset.sum_nonneg fun σ _ => ?_
  split
  · rename_i h
    have hs := he.patch h
    have hm : Mobile σ := by
      have hh : Mobile (patch j σ (σ ∘ j)) := mobile_patch (h.symm ▸ ha)
      rwa [patch_id] at hh
    exact hr.linked_nonneg ht hT ((gridAxes n).connect hm (mobile_patch hb) hs.1 (hs.2.mpr rfl))
  · exact le_rfl

variable {w : ℂ} {M : ℝ} {i : Tile}

def weak (r : Table Layers) (w : ℂ) (f : X ↪ Cell) (a b : Row X) :=
  (w * localAmp r f a b).re

def ErrorBound (r : Table Layers) (w : ℂ) (M : ℝ) :=
  ∀ {X : Type} [Fintype X] (f : X ↪ Cell) (a b : Row X), Sector true a b →
    weak r w f a b ≤ M * (CubicXY.law (face r f) a + CubicXY.law (face r f) b)

theorem error_one (hr : Valid r) (hw : ‖w‖ ≤ 1) : ErrorBound r w 1 := by
  intro X _ f a b _
  have hm := face_ensemble hr f
  have hb := (panel_bound (ensemble_family hm) a b).trans (affinityAt_le (prob_law hm) _ _)
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (hb.trans (by
    linarith [norm_nonneg (panel (face r f) a b)]))

theorem weak_refine (hr : Valid r) (w : ℂ) (j : X ↪ Y) (k : Y ↪ Cell) (a b : Row X) :
    weak r w (j.trans k) a b =
      pick j a (fun σ => weak r w k σ (patch j σ b)) := by
  rw [weak,localAmp,← face_pull hr,panel_pull (ensemble_family (face_ensemble hr _)),
    Finset.mul_sum,Complex.re_sum,pick]
  exact Finset.sum_congr rfl fun σ _ => by split <;> simp [weak,localAmp]

theorem ErrorBound.remove (h : ErrorBound r w M)
    (hr : Paired t T μ r) (ht : 0 < t) (hT : 0 < T) (hw : w.re ≤ 0)
    (hi : Blank i) (j : X ↪ Y) (k : Y ↪ Cell) {x : Y} (hx : x ∉ Set.range j)
    (he : Sector true a b) :
    weak r w (j.trans k) a b ≤ M *
      ((CubicXY.law (face r (j.trans k)) a - (jointEvent r (j.trans k) a i (k x)).re) +
       (CubicXY.law (face r (j.trans k)) b - (jointEvent r (j.trans k) b i (k x)).re)) := by
  rw [weak_refine hr.1.1,← jointEvent_pick hr.1.1,← jointEvent_pick hr.1.1,
    pick_interchange j a b (omitLetter _ x i),pick,pick,pick,← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases ha : σ ∘ j = a
  · simp only [ha,ite_true]
    rw [interchange_of_eq _ _ _ ha]
    have hsec := he.patch ha
    have hx' := patch_out σ b hx
    by_cases hxi : σ x = i
    · have h₁ : Mobile σ := ⟨x,hxi.symm ▸ hi⟩
      have h₂ : Mobile (patch j σ b) := ⟨x,by rwa [hx',hxi]⟩
      simp only [omitLetter,hx',hxi,ite_true,add_zero,mul_zero]
      have hpos := Complex.nonneg_iff.mp (hr.mobile ht hT k h₁ h₂ hsec)
      rw [weak,Complex.mul_re,← hpos.2,mul_zero,sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hw hpos.1
    simp only [omitLetter,hx',hxi,ite_false]
    exact h k σ _ hsec
  simp [ha]

theorem ErrorBound.far (h : ErrorBound r w M)
    (hr : Paired t T μ r) (ht : 0 < t) (hT : 0 < T) (hw : w.re ≤ 0)
    (hi : Blank i) (f : X ↪ Cell) (z : Cell) (hz : z ∉ Set.range f) (he : Sector true a b) :
    weak r w f a b ≤ M *
      (CubicXY.law (face r f) a + CubicXY.law (face r f) b - (jointEvent r f a i z + jointEvent r f b i z).re) := by
  have hh := h.remove hr ht hT hw hi (someSite X) (appendSite f z hz)
    (x := none) (by rintro ⟨j,hj⟩; cases hj) he
  rw [far_site] at hh
  change weak r w f a b ≤ M *
    ((CubicXY.law (face r f) a - (jointEvent r f a i z).re) +
      (CubicXY.law (face r f) b - (jointEvent r f b i z).re)) at hh
  rw [Complex.add_re]
  linarith only [hh]

theorem ErrorBound.shrink (h : ErrorBound r w M)
    (hr : Paired t T μ r) (ht : 0 < t) (hT : 0 < T) (hw : w.re ≤ 0)
    (her : ErgodicTable layers r) (hi : Blank i) : ErrorBound r w (M * (1-chance r i)) := by
  intro X _ f a b he
  have hv := (jointEvent_limit her f a i).add (jointEvent_limit her f b i)
  simp only [← sample_add] at hv
  have hh : ∀ᶠ z in cofinite, z ∉ Set.range f := by
    change ((Set.range f)ᶜ)ᶜ.Finite
    rw [compl_compl]
    exact Set.finite_range f
  have hf := sample_ceiling hv (hh.mono fun z hz => h.far hr ht hT hw hi f z hz he) (h f a b he)
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hf
  linarith only [hf]

theorem Paired.nonpos (hr : Paired t T μ r) (hT : 0 < T) (ht : T ≤ t)
    (her : ErgodicTable layers r) (hw : w.re ≤ 0) (hn : ‖w‖ ≤ 1)
    (f : X ↪ Cell) (he : Sector true a b) : weak r w f a b ≤ 0 := by
  obtain ⟨i,hi,hp⟩ := hr.blank hT ht
  have hb (n : ℕ) : ErrorBound r w ((1 - chance r i)^n) := by
    induction n with
    | zero => rw [pow_zero]; exact error_one hr.1.1 hn
    | succ n ih => rw [pow_succ]; exact ih.shrink hr (hT.trans_le ht) hT hw her hi
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (chance_le hr.1.1 i))
    (sub_lt_self (1:ℝ) hp)
  have hl := hz.mul_const (CubicXY.law (face r f) a + CubicXY.law (face r f) b)
  rw [zero_mul] at hl
  exact ge_of_tendsto hl (.of_forall fun n => hb n f a b he)

theorem Paired.even (hr : Paired t T μ r) (hT : 0 < T) (ht : T ≤ t)
    (her : ErgodicTable layers r) (f : X ↪ Cell) (a b : Row X)
    (hn : totalN a = totalN b) (hp : parity a = parity b) : 0 ≤ localAmp r f a b := by
  have he : Sector true a b := ⟨hn,iff_of_true hp rfl⟩
  have hu := hr.nonpos hT ht her (w := -1) (by simp) (by simp) f he
  have hv := hr.nonpos hT ht her (w := Complex.I) (by simp) (by simp) f he
  have hw := hr.nonpos hT ht her (w := -Complex.I) (by simp) (by simp) f he
  simp [weak,Complex.mul_re] at hu hv hw
  exact Complex.nonneg_iff.mpr ⟨by linarith, by linarith⟩

end CubicXY.Heat
