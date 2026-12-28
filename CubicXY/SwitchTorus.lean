module

public import CubicXY.Stripe
public import CubicXY.PairFace

/-! Two copies with one translated layer and a common strip exchange. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {m : Table (Site L)} {p : Table (Site L × Bool)} {d : ℕ}

def carry (z : Site L) (b : Bool) := if b then z else 0

def switchSites (z : Site L) (k : Axis) (d : ℕ) (r : Coord L) :
    (Site L × Bool) ↪ (Site L × Bool) where
  toFun i :=
    let y := i.1 + carry z i.2
    (y, i.2 ^^ stripe d (r+component y k))
  inj' := by
    rintro ⟨u,b⟩ ⟨v,c⟩ he
    have ha : u + carry z b = v + carry z c := congrArg Prod.fst he
    have hb : (b ^^ stripe d (r+component (u+carry z b) k)) =
        (c ^^ stripe d (r+component (v+carry z c) k)) := congrArg Prod.snd he
    rw [ha] at hb
    have hh : b = c := by cases b <;> cases c <;> simp_all
    subst c
    rw [add_right_cancel ha]

def switched (m : Table (Site L)) (z : Site L) (k : Axis) (d : ℕ) : Table (Site L × Bool) :=
  ∑ r : Coord L, (L+4:ℝ)⁻¹ • pull (switchSites z k d r) (productState m m)

theorem stripe_weights (L : ℕ) : ∑ _ : Coord L, (L+4:ℝ)⁻¹ = 1 := by
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

def pairShift (x : Site L) := both (Equiv.addLeft x).toEmbedding

def PairInvariant (p : Table (Site L × Bool)) : Prop :=
  p ∈ ensembles _ ∧ ∀ x w, p (relabel (pairShift x) w) = p w

theorem switched_ok (h : Homogeneous m) (z : Site L) (k : Axis) (d : ℕ) :
    PairInvariant (switched m z k d) := by
  have hp := product_ensemble h.1 h.1
  constructor
  · refine convex_closedConvexHull.sum_mem (fun _ _ => by positivity)
      (stripe_weights L) (fun r _ => ?_)
    exact ((show Rep _ from ensemble_family hp).restrict (switchSites z k d r)).normal
      (by simp [ensemble_empty hp])
  intro x w
  have hi (v) : productState m m (relabel (pairShift x) v) = productState m m v := by
    simp only [pairShift,productState,selectW_relabel,Equiv.coe_toEmbedding,Equiv.coe_addLeft,h.2]
  have he (r : Coord L) : ⇑(switchSites z k d r) ∘ pairShift x =
      ⇑(pairShift x) ∘ switchSites z k d (r+component x k) := by
    funext i
    simp only [Function.comp_apply,switchSites,Function.Embedding.coeFn_mk,pairShift,both_apply,
      Equiv.coe_addLeft,add_assoc,axis_add]
  simp only [switched,Finset.sum_apply,Pi.smul_apply,pull_apply,relabel_comp,he]
  conv_rhs =>
    rw [← Equiv.sum_comp (Equiv.addRight (component x k))
      (fun r => (L+4:ℝ)⁻¹ • productState m m (relabel (switchSites z k d r) w))]
  exact sum_congr rfl fun r _ => by rw [← relabel_comp,hi]; rfl

def pairProject (L : ℕ) (x : Layers) := (project L x.1,x.2)

def periodicPair (p : Table (Site L × Bool)) : Table Layers :=
  fun w => p (relabel (pairProject L) w)

theorem PairInvariant.member (h : PairInvariant p) : periodicPair p ∈ unitTables Layers := by
  intro w _
  simpa only [Metric.mem_closedBall,dist_zero_right,periodicPair] using
    ensemble_bound h.1 (relabel (pairProject L) w)

theorem PairInvariant.tile (h : PairInvariant p) (i : Tiles L n) :
    pull (both (Heat.tile i)) p = pairBox n (periodicPair p) := by
  funext w
  rw [pairBox,pull_apply,pull_apply,periodicPair,← h.2 (project L (offset i))
    (relabel (pairProject L) (relabel (both (liftSite n)) w)),relabel_comp,relabel_comp]
  congr 2
  funext x
  exact Prod.ext (tile_project i x.1) rfl

theorem PairInvariant.shift (h : PairInvariant p) (x : Cell) (w : Word Layers) :
    periodicPair p (layers.word x w) = periodicPair p w := by
  rw [periodicPair,periodicPair,Shifts.word,← h.2 (project L x) (relabel (pairProject L) w),
    relabel_comp,relabel_comp]
  congr 2
  funext y
  exact Prod.ext (project_add L x y.1) rfl


variable {l : ℕ → ℕ} {P : ∀ i, Table (Site (l i) × Bool)} {r : Table Layers}

theorem PairInvariant.stationary (hl : Tendsto l atTop atTop) (hp : ∀ i, PairInvariant (P i))
    (hr : Tendsto (fun i => periodicPair (P i)) atTop (𝓝 r)) : Stationary layers r := by
  constructor
  · refine valid_both fun F => ?_
    apply isClosed_closedConvexHull.mem_of_tendsto
      ((continuous_relabel (both (inPatch F))).continuousAt.tendsto.comp hr)
    filter_upwards [hl.eventually (project_eventually_injective (inPatch F))] with i hi
    let f : F ↪ Site (l i) := ⟨_,hi⟩
    have hh := ((show Rep _ from ensemble_family (hp i).1).restrict (both f)).normal
      (by simp [ensemble_empty (hp i).1])
    change (fun w => periodicPair (P i) (relabel (both (inPatch F)) w)) ∈ ensembles _
    simp only [periodicPair,relabel_comp]
    exact hh
  intro x w
  have ha := tendsto_pi_nhds.mp hr (layers.word x w)
  simp only [fun i => (hp i).shift x w] at ha
  exact tendsto_nhds_unique ha (tendsto_pi_nhds.mp hr w)

theorem PairInvariant.subseq (hp : ∀ i, PairInvariant (P i)) :
    ∃ r : Table Layers, ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun i => periodicPair (P (u i))) atTop (𝓝 r) := by
  obtain ⟨p,_,u,hu,hp⟩ := (table_compact Layers).tendsto_subseq
    (x:=fun i => periodicPair (P i)) (fun i => (hp i).member)
  exact ⟨p,u,hu,hp⟩

end CubicXY.Heat
