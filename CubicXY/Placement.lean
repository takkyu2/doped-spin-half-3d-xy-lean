module

public import CubicXY.SourceBound
public import CubicXY.Turn
public import CubicXY.Tiling

/-! Disjoint copies of a local test in a finite Gibbs variational problem. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {X : Type} [Fintype X] {A B C : Op X} {a b c : ℝ} {n : ℕ}

open scoped ComplexOrder

variable {Y ι : Type} [Fintype Y] [Fintype ι] {p : Table Y} {q : Table X}
  {K H : Op Y} {R : ι → Op Y} {f : ι → (X ↪ Y)} {δ v : ℝ}

structure Placement (q : Table X) (p : Table Y) (A : Op X) (H : Op Y) (c : ℝ)
    (f : ι → (X ↪ Y)) (K : Op Y) (R : ι → Op Y) : Prop where
  state : p ∈ ensembles Y
  self : H.IsHermitian
  fields : H = K + ∑ i, (extendOp (f i) A + R i)
  blocks : ApartBlocks f
  positive : EntryPos K
  rim : ∀ i, EntryPos (R i)
  herm : ∀ i, (R i).IsHermitian
  small : ∀ i ψ, mass ψ = 1 → (ev ψ (R i)).re ≤ c
  outside : ∀ i M, Commute (extendOp (f i) M) K
  away : ∀ i j, i ≠ j → ∀ M, Commute (extendOp (f i) M) (R j)
  readout : ∀ i, pull (f i) p = q

theorem extend_scale (f : X ↪ Y) (A : Op X) (a : ℝ) :
    extendOp f (a • A) = a • extendOp f A := by
  ext i j
  simp [extendOp,smul_ite]

theorem extend_flow (f : X ↪ Y) (A : Op X) (a : ℝ) :
    extendOp f (flow A a) = flow (extendOp f A) a := by
  rw [flow,extend_exp,extend_scale]; rfl

theorem extend_pos (f : X ↪ Y) (ha : EntryPos A) : EntryPos (extendOp f A) := by
  intro i j
  simp only [extendOp,of_apply]
  split
  · exact ha _ _
  · exact le_rfl

theorem extend_under (f : X ↪ Y) (ha : Under A B) :
    Under (extendOp f A) (extendOp f B) := by
  refine ⟨extend_pos f ha.1,fun i j => ?_⟩
  simp only [extendOp,of_apply]
  split
  · exact ha.2 _ _
  · simp

def station (A B C : Op X) (f : X ↪ Y) (R : Op Y) (v : ℝ) : Cut Y :=
  ⟨extendOp f A,R,extendOp f (flow B v),extendOp f C⟩

theorem station_good (h : Pulse A B C) {u v a : ℝ}
    (hf : Under (flow A a * flow B v) (u • flow A a))
    (hg : Under (flow B v) (u • (1+(2*v) • C)))
    (f : X ↪ Y) (hR : EntryPos H) :
    Good a u (2*v) (station A B C f H v) := by
  refine ⟨extend_pos f h.pos,hR,?_,?_,extend_pos f h.clean⟩
  · simpa only [extend_scale,extend_mul,extend_flow,station] using extend_under f hf
  · simpa only [extend_scale,extend_add,extend_one,station] using extend_under f hg

theorem list_univ_sum {M : Type} [AddCommMonoid M] (g : ι → M) :
    ((univ : Finset ι).toList.map g).sum = ∑ i, g i := by
  rw [← List.sum_toFinset g (nodup_toList _),toList_toFinset]

omit [Fintype ι] in
theorem pulse_list (g : ι → Op X) (h : ∀ i j, i ≠ j → Commute (g i) (g j)) (v : ℝ)
    (l : List ι) (hl : l.Nodup) :
    flow (l.map g).sum v = (l.map fun i => flow (g i) v).prod := by
  induction l with
  | nil => simp [flow]
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    rw [List.map_cons,List.sum_cons,List.map_cons,List.prod_cons,← ih ht]
    have hc : Commute (g i) (l.map g).sum := by
      rw [← List.sum_toFinset g ht]
      exact Commute.sum_right _ _ _ (fun j hj => h i j (by rintro rfl; exact hi (List.mem_toFinset.mp hj)))
    rw [flow,smul_add,Matrix.exp_add_of_commute _ _ ((hc.smul_left _).smul_right _)]
    rfl

theorem scaled_probe (A : Op X) (v : ℝ) {m : ℕ} (h : 0 < m) :
    flow ((((m:ℝ)*v):ℝ) • A) (m:ℝ)⁻¹ = flow A v := by
  rw [flow,smul_smul,inv_mul_cancel_left₀ (by positivity)]
  rfl

theorem moment_scale (q : Table X) (A : Op X) (v : ℝ) :
    (moment q (v • A)).re = v * (moment q A).re := by
  have he : v • A = (v:ℂ) • A := by ext; simp [Complex.real_smul]
  rw [he,moment_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem Placement.bound (hp : Placement q p A H c f K R)
    (h : Pulse A B C) (n : ℕ) (δ : ℝ) (hv : 0 < v)
    (hf : Under (flow A (periods n:ℝ)⁻¹ * flow B v)
      (Real.exp (v*δ) • flow A (periods n:ℝ)⁻¹))
    (hg : Under (flow B v) (Real.exp (v*δ) • (1+(2*v) • C))) :
    (periods n:ℝ) * v * (Fintype.card ι:ℝ) *
      ((moment q B).re - (δ + 2 * Real.exp c / periods n)) ≤ loss p H := by
  let g := fun i => station A B C (f i) (R i) v
  let L := (univ : Finset ι).toList.map g
  let J := ∑ i, extendOp (f i) B
  let W := ((periods n:ℝ)*v) • J
  have hw : W.IsHermitian := by
    unfold W J
    rw [IsHermitian,conjTranspose_smul,star_trivial,conjTranspose_sum]
    simp only [(extend_herm _ h.self).eq]
  have he : H = deck L K := by
    simp only [deck,L,List.map_map,list_univ_sum,Function.comp_def,g,station]
    exact hp.fields
  have hpair : L.Pairwise Distinct := by
    refine List.pairwise_map.mpr ((nodup_toList _).pairwise_of_forall_ne ?_)
    intro i _ j _ hij
    have hm (U V) := disjoint_commute _ _ U V (hp.blocks i j hij)
    have hk (U V) := disjoint_commute _ _ U V (hp.blocks j i hij.symm)
    exact ⟨⟨⟨hm _ _,hm _ _⟩,⟨hp.away i j hij _,hp.away i j hij _⟩,
      ⟨hk _ _,hk _ _⟩,⟨hp.away j i hij.symm _,hp.away j i hij.symm _⟩⟩,hm _ _⟩
  have hi : ∀ i ∈ L, Idle i K := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨hp.outside i _,hp.outside i _⟩
  have hc : ∀ i ∈ L, Cheap c i := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    refine ⟨hp.herm i,hp.small i,?_⟩
    change extendOp _ C * (extendOp _ C)ᴴ = _
    rw [← extend_adj,← extend_mul,h.unit,extend_one]
  have hl : ∀ i ∈ L, Good (periods n:ℝ)⁻¹ (Real.exp (v*δ)) (2*v) i := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact station_good h hf hg _ (hp.rim i)
  have hflow : flow W (periods n:ℝ)⁻¹ = pulses L := by
    rw [scaled_probe _ _ (periods_pos _)]
    have hd := pulse_list (fun i => extendOp (f i) B)
      (fun i j hij => disjoint_commute _ _ _ _ (hp.blocks i j hij))
      v _ (nodup_toList univ)
    rw [list_univ_sum] at hd
    simpa only [J,pulses,L,g,station,List.map_map,Function.comp_def,extend_flow] using hd
  have hs := source_bound hp.state hw (he ▸ hp.self) hp.positive δ hv n hl hc hpair hi hflow
  have hp' : Rep p := ensemble_family hp.state
  have hm (i) : moment p (extendOp (f i) B) = moment q B := by
    rw [hp'.embedded]
    exact congrArg (fun u => moment u B) (hp.readout i)
  unfold W J at hs
  rw [← he,moment_scale,moment_sum,Complex.re_sum] at hs
  simp only [hm,Finset.sum_const,card_univ,nsmul_eq_mul,L,List.length_map,
    length_toList] at hs
  linarith

def Repeat (q : Table X) (A : Op X) : Prop :=
  ∃ (k : ℕ) (c : ℝ) (g : ℕ → ℝ), Tendsto g atTop (𝓝 0) ∧
    ∀ᶠ L in atTop, ∃ (Y : Type) (_inst : Fintype Y) (p : Table Y) (H : Op Y)
      (f : Tiles L k → (X ↪ Y)) (K : Op Y) (R : Tiles L k → Op Y),
      Placement q p A H c f K R ∧ loss p H ≤ volume L * g L

theorem Repeat.le (hr : Repeat q A) (h : Pulse A B C) : (moment q B).re ≤ 0 := by
  obtain ⟨k,c,g,hg,hp⟩ := hr
  refine sign_limit hg (one_div_pos.mpr (volume_pos k)) (tiles_limit k) c _ ?_
  intro n δ hd
  have hn : 0 < (periods n:ℝ) := by exact_mod_cast periods_pos n
  obtain ⟨v,⟨h₁,h₂⟩,hv⟩ :=
    ((h.compare _ (inv_pos.mpr hn) δ hd).and self_mem_nhdsWithin).exists
  refine ⟨v,hv,?_⟩
  filter_upwards [hp] with L hl
  obtain ⟨Y,inst,p,H,f,K,R,hf,hh⟩ := hl
  exact (hf.bound h n δ hv h₁ h₂).trans hh

end CubicXY.Heat
