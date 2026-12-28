module

public import CubicXY.HeatModel
public import CubicXY.HeatLaw
public import CubicXY.Tiling

/-! The periodic variational principle and restriction back to a cube. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {t T μ : ℝ} {L k : ℕ} {ω η : State} {m : Table (Site L)}

def gen (t T μ : ℝ) (L : ℕ) := (-((T⁻¹ : ℝ):ℂ)) • hamiltonian t μ L

theorem gen_herm (t T μ : ℝ) (L : ℕ) : (gen t T μ L).IsHermitian := by
  simp [gen,IsHermitian,(hamiltonian_hermitian t μ L).eq]

def grand (t T μ : ℝ) (L : ℕ) := law (gen t T μ L)

theorem grand_ensemble (t T μ : ℝ) (L : ℕ) : grand t T μ L ∈ ensembles (Site L) :=
  law_ensemble (gen_herm t T μ L)

def periodic (m : Table (Site L)) : State := fun w => m (relabel (project L) w)

def Homogeneous (m : Table (Site L)) : Prop :=
  m ∈ ensembles (Site L) ∧
  ∀ x : Site L, ∀ w, m (relabel (x+·) w) = m w

theorem homogeneous_grand (t T μ : ℝ) (L : ℕ) : Homogeneous (grand t T μ L) :=
  ⟨grand_ensemble _ _ _ _,fun x w => thermal_shift t μ T⁻¹ L x w⟩

theorem grand_periodic (t T μ : ℝ) (L : ℕ) : periodic (grand t T μ L) = gibbs t μ T⁻¹ L := rfl

theorem Homogeneous.bounded (h : Homogeneous m) : periodic m ∈ CubicXY.bounded :=
  mem_bounded.mpr fun _ => ensemble_bound h.1 _

theorem Homogeneous.invariant (h : Homogeneous m) : Invariant (periodic m) := by
  intro x w
  rw [periodic,periodic,← h.2 (project L x) (relabel (project L) w),relabel_comp,relabel_comp]
  simp [Function.comp_def]

theorem Homogeneous.tile (h : Homogeneous m) (i : Tiles L k) :
    pull (Heat.tile i) m = pull (liftSite k) (periodic m) := by
  funext w
  rw [pull_apply,pull_apply,periodic,← h.2 (project L (offset i))
    (relabel (project L) (relabel (liftSite k) w)),relabel_comp,relabel_comp]
  congr 2
  funext x
  exact tile_project i x

theorem Homogeneous.ti {l : ℕ → ℕ} {r : ∀ i, Table (Site (l i))}
    (hl : Tendsto l atTop atTop) (hr : ∀ i, Homogeneous (r i))
    (hω : Tendsto (fun i => periodic (r i)) atTop (𝓝 ω)) : TI ω := by
  refine ⟨limit_local hω ?_,limit_invariant hω (.of_forall fun i => (hr i).invariant)⟩
  intro X _ f
  filter_upwards [hl.eventually (project_eventually_injective f)] with i hi
  simp only [periodic,relabel_comp]
  exact ((show Rep (r i) from ensemble_family (hr i).1).restrict ⟨_,hi⟩).normal
    (by simp [ensemble_empty (hr i).1])

theorem total_ev (h : Rep m) (t μ : ℝ) :
    (moment m (hamiltonian t μ L)).re = total t μ L m := by
  have hp (x y) : (moment m (hop x y)).re = pair m x y := by
    rw [← hop_word,h.word]; rfl
  simp only [total,hamiltonian,moment_sum,moment_sub,moment_smul,moment_add,h.adj,
    Complex.re_sum,Complex.sub_re,Complex.add_re,Complex.conj_re,Complex.mul_re,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,
    sub_zero,bond,hp,Finset.sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem Homogeneous.total_eq (h : Homogeneous m) (t μ : ℝ) :
    total t μ L m = volume L * densityEnergy t μ (periodic m) := by
  have he (x : Site L) (a : Cell) :
      pair m x (x + project L a) = (corr (periodic m) 0 a).re := by
    simpa [pair,corr,periodic] using congrArg Complex.re
      (h.2 x [(0,true),(project L a,false)])
  have hn (x : Site L) : pair m x x = rho (periodic m) := by
    simpa [rho,corr] using he x 0
  simp only [total,hn,he,densityEnergy,Finset.sum_const,card_univ,nsmul_eq_mul,volume]

theorem gen_value (hm : Rep m) (hT : 0 < T) (t μ : ℝ) :
    T * (moment m (gen t T μ L)).re = -total t μ L m := by
  simp only [gen,moment_smul,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,neg_zero,zero_mul,sub_zero,total_ev hm]
  field_simp

theorem trial (hm : m ∈ ensembles (Site L)) (hT : 0 < T) (t μ : ℝ) :
    T * entropy m - total t μ L m ≤ volume L * hotBox t T μ L := by
  have hh := mul_le_mul_of_nonneg_left (upper hm (gen_herm t T μ L)) hT.le
  change _ ≤ volume L * (T * Real.log (part (gen t T μ L)) / volume L)
  rw [mul_div_cancel₀ _ (volume_pos L).ne']
  linarith [gen_value (ensemble_family hm) hT t μ]

theorem grand_opt (hT : 0 < T) (t μ : ℝ) (L : ℕ) :
    hotBox t T μ L = T * (entropy (grand t T μ L)/volume L) -
      densityEnergy t μ (periodic (grand t T μ L)) := by
  have hm := homogeneous_grand t T μ L
  have he := gen_value (ensemble_family hm.1) hT t μ
  rw [hm.total_eq] at he
  change T * Real.log (part (gen t T μ L)) / volume L = _
  rw [← law_optimal (gen_herm t T μ L),div_eq_iff (volume_pos L).ne',
    sub_mul,mul_assoc T (_ / _),div_mul_cancel₀ _ (volume_pos L).ne']
  unfold grand at *
  linarith

def rate (L : ℕ) (ω : State) := entropy (pull (liftSite L) ω) / volume L

theorem trial_ti (hT : 0 < T) (t μ : ℝ) (L : ℕ) (h : TI ω) :
    T * rate L ω - densityEnergy t μ ω - 12*|t|/(L+4:ℝ) ≤ hotBox t T μ L := by
  have hh := trial (h.1 _ (liftSite L)) hT t μ
  have hs := seam_total t μ L h
  have hu : (12*|t|/(L+4:ℝ)) * volume L = 12 * |t| * (L+4:ℝ)^2 := by
    rw [volume_eq]; field_simp
  apply (mul_le_mul_iff_left₀ (volume_pos L)).mp
  rw [rate,sub_mul,sub_mul,mul_assoc T (_ / _),div_mul_cancel₀ _ (volume_pos L).ne',hu]
  unfold pull
  linarith

end CubicXY.Heat
