module

public import CubicXY.ThermalTorus

/-! Existence, affinity and upper bounds for the entropy per site. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {t T μ : ℝ} {L k : ℕ} {ω η : State} {m : Table (Site L)}

def s (ω : State) : ℝ := ⨅ L, rate L ω

theorem rate_nonneg (h : TI ω) (L : ℕ) : 0 ≤ rate L ω :=
  div_nonneg (entropy_nonneg (h.1 _ (liftSite L))) (volume_pos _).le

theorem s_nonneg (h : TI ω) : 0 ≤ s ω :=
  le_ciInf fun L => rate_nonneg h L

theorem s_le (h : TI ω) (L : ℕ) : s ω ≤ rate L ω :=
  ciInf_le ⟨0,by rintro _ ⟨l,rfl⟩; exact rate_nonneg h l⟩ L

theorem s_bound (h : TI ω) : s ω ≤ Real.log 2 := by
  refine (s_le h 0).trans ((div_le_iff₀ (volume_pos 0)).mpr ?_)
  rw [mul_comm]
  exact entropy_bound (h.1 _ (liftSite 0))

def cost (A : Op (Site k)) (ω : State) := test A (pull (liftSite k) ω)

theorem cost_cont (A : Op (Site k)) : Continuous (cost A) :=
  (Complex.continuous_re.comp ((continuous_moment A).comp
    (continuous_relabel (liftSite k)))).sub continuous_const

theorem test_s (h : TI ω) {A : Op (Site k)} (ha : A.IsHermitian) :
    s ω ≤ Real.log 2 - (1/volume k) * cost A ω := by
  apply (s_le h k).trans
  rw [rate,div_le_iff₀ (volume_pos k),sub_mul,mul_comm _ (cost _ _),
    mul_assoc (cost _ _),div_mul_cancel₀ _ (volume_pos k).ne',mul_one,mul_comm]
  exact le_sub_iff_add_le.mpr (testing (h.1 _ (liftSite k)) ha)

theorem find_test (h : TI ω) {b : ℝ} (hb : s ω < b) :
    ∃ (k : ℕ) (A : Op (Site k)), A.IsHermitian ∧ Real.log 2 - (1/volume k) * cost A ω < b := by
  have hu : ∃ k, rate k ω < b := by
    by_contra! hh
    exact hb.not_ge (le_ciInf hh)
  obtain ⟨k,hk⟩ := hu
  let ε := (b - rate k ω) * volume k / 2
  have he : 0 < ε := half_pos (mul_pos (sub_pos.mpr hk) (volume_pos k))
  obtain ⟨A,ha,hl⟩ := near (h.1 _ (liftSite k)) he
  refine ⟨k,A,ha,?_⟩
  apply (mul_lt_mul_iff_left₀ (volume_pos k)).mp
  rw [sub_mul,mul_comm _ (cost _ _),mul_assoc (cost _ _),
    div_mul_cancel₀ _ (volume_pos k).ne',mul_one,cost,test,gain]
  change Real.log 2 * volume k - (_ - (_ - volume k * _)) < _
  have heq : rate k ω * volume k = entropy (pull (liftSite k) ω) :=
    div_mul_cancel₀ _ (volume_pos _).ne'
  unfold ε at he hl
  unfold pull at *
  linarith

theorem pack_limit {l : ℕ → ℕ} {r : ∀ i, Table (Site (l i))} {w : ℕ → State}
    (hl : Tendsto l atTop atTop) (hr : ∀ i, r i ∈ ensembles (Site (l i)))
    (hp : ∀ i k (j : Tiles (l i) k), pull (tile j) (r i) = pull (liftSite k) (w i))
    (hω : TI ω) (hw : Tendsto w atTop (𝓝 ω)) {b : ℝ} (hb : s ω < b) :
    ∀ᶠ i in atTop, entropy (r i)/volume (l i) < b := by
  obtain ⟨k,A,ha,hu⟩ := find_test hω hb
  have hv := (tendsto_const_nhds (x := Real.log 2)).sub
    (((tiles_limit k).comp hl).mul ((cost_cont A).continuousAt.tendsto.comp hw))
  filter_upwards [hv.eventually (gt_mem_nhds hu)] with i hi
  refine lt_of_le_of_lt ?_ hi
  have ht := pack (apart_tiles (l i) k) (hr i) (hp i k) ha
  change _ ≤ Real.log 2 - _ / volume (l i) * cost A (w i)
  rw [div_le_iff₀ (volume_pos _),sub_mul,mul_comm _ (cost _ _),
    mul_assoc (cost _ _),div_mul_cancel₀ _ (volume_pos _).ne',mul_comm (cost _ _),mul_comm]
  exact le_sub_iff_add_le.mpr ht

theorem rate_limit (h : TI ω) : Tendsto (fun L => rate L ω) atTop (𝓝 (s ω)) := by
  refine tendsto_order.mpr ⟨fun _ hb => .of_forall fun i => hb.trans_le (s_le h i),?_⟩
  intro b hb
  refine pack_limit (l := id) (r := fun L => pull (liftSite L) ω)
    (w := fun _ => ω) tendsto_id (fun i => h.1 _ _) ?_ h tendsto_const_nhds hb
  intro i k j
  funext w
  simp only [pull_apply,relabel_comp]
  rw [← h.2 (offset j) (relabel (liftSite k) w),relabel_comp]
  congr 2
  funext x
  exact tile_lift j x

theorem rate_split {ξ : State} (hw : TI ω) (hη : TI η) (hξ : TI ξ) (hm : Mid ω η ξ) :
    s ω ≤ (s η + s ξ) / 2 := by
  have he := (tendsto_const_nhds (x := (3:ℝ))).div_atTop volume_atTop
  have hs := (((rate_limit hη).add (rate_limit hξ)).div_const 2).add he
  rw [add_zero] at hs
  refine le_of_tendsto_of_tendsto (rate_limit hw) hs (.of_forall fun i => ?_)
  have ht := mix_cost (hw.1 _ (liftSite i)) (hη.1 _ (liftSite i)) (hξ.1 _ (liftSite i))
    (fun w => hm _)
  unfold rate pull
  have hi := volume_pos i
  field_simp
  linarith

end CubicXY.Heat
