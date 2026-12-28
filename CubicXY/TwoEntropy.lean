module

public import CubicXY.ThermalPressure
public import CubicXY.TensorEntropy

/-! Double-copy entropy density on the full tensor algebra. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {t T μ : ℝ} {L k : ℕ} {ω η : State} {m : Table (Site L)}

variable {r p q : Table Layers}

def pairBox (L : ℕ) (r : Table Layers) := pull (both (liftSite L)) r
def twoRate (L : ℕ) (r : Table Layers) := entropy (pairBox L r) / volume L
def twoS (r : Table Layers) := ⨅ L, twoRate L r

theorem pair_mem (h : Valid r) (L : ℕ) : pairBox L r ∈ ensembles (Site L × Bool) :=
  h _ _

theorem two_le (h : Valid r) (L : ℕ) : twoS r ≤ twoRate L r := by
  apply ciInf_le
  refine ⟨0,?_⟩
  rintro _ ⟨l,rfl⟩
  exact div_nonneg (entropy_nonneg (pair_mem h l)) (volume_pos _).le

theorem card_pair (X : Type) [Fintype X] : Fintype.card (X × Bool) = 2 * Fintype.card X := by
  simp [Fintype.card_prod,mul_comm]

def twoCost (A : Op (Site k × Bool)) (r : Table Layers) := test A (pairBox k r)

theorem twoCost_cont (A : Op (Site k × Bool)) : Continuous (twoCost A) :=
  (Complex.continuous_re.comp ((continuous_moment A).comp
    (continuous_relabel (both (liftSite k))))).sub continuous_const

theorem find_two (h : Valid r) {b : ℝ} (hb : twoS r < b) :
    ∃ (k : ℕ) (A : Op (Site k × Bool)), A.IsHermitian ∧
      2 * Real.log 2 - (1/volume k) * twoCost A r < b := by
  have hu : ∃ k, twoRate k r < b := by
    by_contra! hh
    exact hb.not_ge (le_ciInf hh)
  obtain ⟨k,hk⟩ := hu
  let ε := (b - twoRate k r) * volume k / 2
  have he : 0 < ε := half_pos (mul_pos (sub_pos.mpr hk) (volume_pos k))
  obtain ⟨A,ha,hl⟩ := near (pair_mem h k) he
  refine ⟨k,A,ha,?_⟩
  apply (mul_lt_mul_iff_left₀ (volume_pos k)).mp
  rw [sub_mul,mul_comm _ (twoCost _ _),mul_assoc (twoCost _ _),
    div_mul_cancel₀ _ (volume_pos k).ne',mul_one,twoCost,test,gain,card_pair,
    Nat.cast_mul,Nat.cast_ofNat]
  have heq : twoRate k r * volume k = entropy (pairBox k r) :=
    div_mul_cancel₀ _ (volume_pos _).ne'
  unfold ε at he hl
  unfold volume at *
  linarith

theorem bound_two (h : Valid r) {A : Op (Site k × Bool)} (ha : A.IsHermitian) :
    twoS r ≤ 2*Real.log 2 - (1/volume k) * twoCost A r := by
  apply (two_le h k).trans
  rw [twoRate,div_le_iff₀ (volume_pos k),sub_mul,mul_comm _ (twoCost _ _),
    mul_assoc (twoCost _ _),div_mul_cancel₀ _ (volume_pos k).ne',mul_one,mul_comm]
  have ht := testing (pair_mem h k) ha
  rw [card_pair,Nat.cast_mul,Nat.cast_ofNat] at ht
  unfold volume twoCost
  linarith

theorem tile_pair (i : Tiles L k) (h : Stationary layers r) :
    pull (both (tile i)) (pairBox L r) = pairBox k r := by
  funext w
  simp only [pairBox,pull_apply,relabel_comp]
  rw [← h.2 (offset i) (relabel (both (liftSite k)) w),Shifts.word,relabel_comp]
  congr 2
  funext x
  exact Prod.ext (tile_lift i x.1) rfl

theorem pair_tiles (L k : ℕ) : ApartBlocks (fun i : Tiles L k => both (tile i)) :=
  fun i j h a b e => apart_tiles L k i j h a.1 b.1 (congrArg Prod.fst e)

theorem two_limit (h : Stationary layers r) :
    Tendsto (fun L => twoRate L r) atTop (𝓝 (twoS r)) := by
  refine tendsto_order.mpr ⟨fun _ hb => .of_forall fun i => hb.trans_le (two_le h.1 i),?_⟩
  intro b hb
  obtain ⟨k,A,ha,hu⟩ := find_two h.1 hb
  have hv := (tendsto_const_nhds (x := 2*Real.log 2)).sub ((tiles_limit k).mul_const (twoCost A r))
  filter_upwards [hv.eventually (gt_mem_nhds hu)] with i hi
  refine lt_of_le_of_lt ?_ hi
  have ht := pack (pair_tiles i k) (pair_mem h.1 i) (fun j => tile_pair j h) ha
  rw [card_pair,Nat.cast_mul,Nat.cast_ofNat] at ht
  change _ ≤ 2*Real.log 2 - _ / volume i * twoCost A r
  rw [twoRate,div_le_iff₀ (volume_pos _),sub_mul,mul_comm _ (twoCost _ _),
    mul_assoc (twoCost _ _),div_mul_cancel₀ _ (volume_pos _).ne']
  unfold volume twoCost
  linarith

theorem two_mid (h : Stationary layers r) (hp : Stationary layers p)
    (hq : Stationary layers q) (hm : Mid r p q) :
    twoS r ≤ (twoS p + twoS q)/2 := by
  have he := (tendsto_const_nhds (x := (3:ℝ))).div_atTop volume_atTop
  have hs := (((two_limit hp).add (two_limit hq)).div_const 2).add he
  rw [add_zero] at hs
  refine le_of_tendsto_of_tendsto (two_limit h) hs (.of_forall fun i => ?_)
  have ht := mix_cost (pair_mem h.1 i) (pair_mem hp.1 i) (pair_mem hq.1 i) (fun w => hm _)
  unfold twoRate
  have hi := volume_pos i
  field_simp
  linarith

theorem pull_layer (r : Table Layers) (L : ℕ) (b : Bool) :
    pull (layer (Site L) b) (pairBox L r) = pull (liftSite L) (marginal r b) := by
  rw [pairBox,marginal,pull_comp,pull_comp]
  rfl

theorem two_upper (h : Stationary layers r) :
    twoS r ≤ s (marginal r false) + s (marginal r true) := by
  refine le_of_tendsto_of_tendsto (two_limit h)
    ((rate_limit (h.marginal false)).add (rate_limit (h.marginal true))) (.of_forall fun i => ?_)
  have ht := add_bound (layer (Site i) false) (layer (Site i) true) (by simp)
    (pair_mem h.1 i) (card_pair _)
    (by rw [pull_layer]; exact (h.marginal false).1 _ _)
    (by rw [pull_layer]; exact (h.marginal true).1 _ _)
  rw [pull_layer,pull_layer] at ht
  simp only [rate,twoRate]
  rw [← add_div]
  exact div_le_div_of_nonneg_right ht (volume_pos _).le

theorem two_product (h : TI ω) (h' : TI η) :
    s ω + s η ≤ twoS (productState ω η) := by
  refine le_ciInf fun L => ?_
  refine (add_le_add (s_le h L) (s_le h' L)).trans ?_
  rw [rate,rate,← add_div,twoRate,pairBox,product_pull]
  exact div_le_div_of_nonneg_right (product_lower (h.1 _ _) (h'.1 _ _)) (volume_pos _).le

end CubicXY.Heat
