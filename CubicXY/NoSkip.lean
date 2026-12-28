module

public import CubicXY.FoldKernel

/-! Adjacent counts at a ground-state crossing. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

open Tile

variable {X : Type} [Fintype X] [DecidableEq X] {t μ : ℝ} {L : ℕ}
  {ψ φ : Wave (Site L)} {m n : ℤ}

theorem lift_pattern {u v : Wave X} {S T : Finset X} (hst : S ⊆ T)
    (hu : u (pattern S) ≠ 0) (hv : v (pattern T) ≠ 0) :
    ∃ σ : Row X, packRow u v (bits X σ) ≠ 0 ∧
      (∀ z ∈ S, σ z = d) ∧ ∀ z ∈ T, z ∉ S → tileN (σ z) = 1 := by
  let τ : Row X := fun i => if i ∈ S then d else if i ∈ T then s else e
  have hp : twins (bits X τ) = (pattern S,pattern T) := by
    apply Prod.ext
    · funext i
      change base (τ i) false = _
      by_cases h : i ∈ S <;> by_cases k : i ∈ T <;> simp [τ,pattern,h,k,base]
    · funext i
      change base (τ i) true = _
      by_cases h : i ∈ S
      · simp [τ,h,base,pattern,hst h]
      by_cases k : i ∈ T <;> simp [τ,h,k,base,pattern]
  have hq : tensorWave u v (bits X τ) ≠ 0 := by
    rw [tensorWave,hp]
    exact mul_ne_zero hu hv
  obtain ⟨σ,hσ,he⟩ := rows_lift hq
  refine ⟨σ,hσ,?_,?_⟩
  · intro z hz
    have hk : tileN (σ z) = 2 := by rw [← he z,show τ z = d by simp [τ,hz]]; rfl
    cases hs : σ z <;> rw [hs] at hk <;> contradiction
  · intro z hz hz'
    rw [← he z,show τ z = s by simp [τ,hz,hz']]
    rfl

theorem cc_pattern {u v : Wave X} (hp : HasCount m u) {S T : Finset X} (hc : (S.card:ℤ) = m)
    (hst : S ⊆ T) (hu : u (pattern S) ≠ 0) (hv : v (pattern T) ≠ 0)
    {x y : X} (hxy : x ≠ y) (hx : x ∉ S) (hy : y ∉ S) (hx' : x ∈ T) (hy' : y ∈ T) :
    ∃ σ : Row X, packRow u v (bits X σ) ≠ 0 ∧ (∀ z ∈ S, σ z = d) ∧ σ x = c ∧ σ y = c := by
  obtain ⟨σ,hσ,hd,hl⟩ := lift_pattern hst hu hv
  have ha := force_c hp hc hd hx (hl x hx' hx) hσ
  have hd' (z) (hz : z ∈ S) : Function.update σ x c z = d :=
    (Function.update_of_ne (show z ≠ x from fun h => hx (h ▸ hz)) _ _).trans (hd _ hz)
  have hb := force_c hp hc hd' hy
    (by rw [Function.update_of_ne hxy.symm]; exact hl y hy' hy) ha
  refine ⟨_,hb,?_,by simp [hxy],by simp⟩
  intro z hz
  rw [Function.update_of_ne (show z ≠ y from fun h => hy (h ▸ hz))]
  exact hd' z hz

theorem Ground.count_gap (hg : Ground t μ L ψ) (ht : 0 < t) (hp : HasCount m ψ)
    (hf : Ground t μ L φ) (hq : HasCount n φ) : n ≤ m + 1 := by
  by_contra h
  let x : Site L := 0
  let a : Axis := 0
  let y := x + project L (step a)
  have hxy : x ≠ y := neighbor_ne L x a
  obtain ⟨S,T,hs,ht',hst,hx,hy,hu,hv⟩ := nested_counts hxy (hp.bounds hg.1).1
    (show m + 2 ≤ n by omega) (hq.bounds hf.1).2
  obtain ⟨σ,hσ,hd,hc,hc'⟩ := cc_pattern hp hs hst
    (hg.full ht hp (by rw [count_card,occupied_pattern,hs]))
    (hf.full ht hq (by rw [count_card,occupied_pattern,ht'])) hxy hx hy hu hv
  let f := pairEmb hxy
  let τ := patch f σ (domino d e)
  have hτ (z) (hz : z ∈ S) : τ z = d := by
    have hne : z ∉ Set.range f := by
      rintro ⟨i,rfl⟩
      cases i
      · exact hx hz
      · exact hy hz
    exact (patch_out _ _ hne).trans (hd z hz)
  have hz : packRow ψ φ (bits (Site L) τ) = 0 :=
    forbids_double hp hs hτ hx (patch_in f σ (domino d e) false)
  have ha := channel_zero ht (hg.rows_kernel ht hf) hz x a
  have hb : τ ∘ f = headPair (true,true,false) := patch_comp f σ (domino d e)
  have he := unit_zero _ τ f ha (true,true,false) hb
  have hw : tailPair (true,true,false) = σ ∘ f :=
    ((match_domino σ f c c).mpr ⟨hc,hc'⟩).symm
  rw [hw,show τ = patch f σ (domino d e) from rfl,patch_patch,patch_id] at he
  exact hσ he

end CubicXY
