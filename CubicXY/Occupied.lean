module

public import CubicXY.Fourier

/-! Particle sectors, full support and simplicity at fixed count. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

section Occupations

variable {X : Type} [Fintype X]

def occupied (σ : Config X) : Finset X := Finset.univ.filter (fun x => σ x)

@[simp] theorem mem_occupied (σ : Config X) (x : X) : x ∈ occupied σ ↔ σ x = true := by
  simp [occupied]

def pattern (S : Finset X) : Config X := fun i => decide (i ∈ S)

@[simp] theorem occupied_pattern (S : Finset X) : occupied (pattern S) = S := by
  ext
  simp [pattern]

theorem count_card (σ : Config X) : countBits σ = ((occupied σ).card : ℤ) := by
  rw [occupied, Finset.card_filter]
  simp only [countBits,deltaBit,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem permute_count {σ τ : Config X} (h : countBits σ = countBits τ) :
    ∃ e : Equiv.Perm X, σ ∘ e = τ := by
  let p : X → Prop := fun x => τ x
  let q : X → Prop := fun x => σ x
  have hc : Fintype.card {x // p x} = Fintype.card {x // q x} := by
    rw [count_card, count_card] at h
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact_mod_cast h.symm
  let e := Fintype.equivOfCardEq hc
  let f : {x // ¬p x} ≃ {x // ¬q x} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl p, Fintype.card_subtype_compl q, hc])
  let u := (Equiv.sumCompl p).symm.trans ((Equiv.sumCongr e f).trans (Equiv.sumCompl q))
  refine ⟨u,funext fun x => ?_⟩
  obtain ⟨z,rfl⟩ := (Equiv.sumCompl p).surjective x
  cases z with
  | inl a =>
    simp only [Function.comp_apply,u,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (show σ (e a) = true from (e a).2).trans a.2.symm
  | inr b =>
    simp only [Function.comp_apply,u,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (show σ (f b) = false from Bool.eq_false_iff.mpr (f b).2).trans
      (Bool.eq_false_iff.mpr b.2).symm

theorem some_wave {ψ : Wave X} (h : mass ψ = 1) : ∃ σ, ψ σ ≠ 0 := by
  by_contra! hz
  simp [mass,hz] at h

theorem HasCount.bounds {m : ℤ} {ψ : Wave X} (hp : HasCount m ψ) (hu : mass ψ = 1) :
    0 ≤ m ∧ m ≤ Fintype.card X := by
  obtain ⟨σ,hσ⟩ := some_wave hu
  rw [← hp σ hσ, count_card]
  exact ⟨by positivity,by exact_mod_cast Finset.card_le_univ _⟩

theorem nested_counts [DecidableEq X] {x y : X} (hxy : x ≠ y) {m n : ℤ}
    (hm : 0 ≤ m) (hmn : m + 2 ≤ n) (hn : n ≤ Fintype.card X) :
    ∃ S T : Finset X, (S.card : ℤ) = m ∧ (T.card : ℤ) = n ∧
      S ⊆ T ∧ x ∉ S ∧ y ∉ S ∧ x ∈ T ∧ y ∈ T := by
  have hc : m.toNat ≤ ((Finset.univ.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem (by simp [hxy.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    omega
  obtain ⟨S,_,hs,hsc⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _)
    (by simp) hc
  have hx : x ∉ S := fun h => by simpa using hs h
  have hy : y ∉ S := fun h => by simpa using hs h
  obtain ⟨T,ht,_,htc⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (insert x (insert y S)))
    (n := n.toNat) (by rw [Finset.card_insert_of_notMem (by simp [hxy,hx]),
       Finset.card_insert_of_notMem hy]; omega) (by rw [Finset.card_univ]; omega)
  exact ⟨S,T,by omega,by omega,fun z hz => ht (by simp [hz]),hx,hy,ht (by simp),ht (by simp)⟩

end Occupations

variable {t μ : ℝ} {L : ℕ} {ψ φ v : Wave (Site L)} {m : ℤ}

theorem Ground.zero_sector (hg : Ground t μ L ψ) (ht : 0 < t)
    (hv : AtEnergy t μ (energy t μ L ψ) L v) {σ τ : Config (Site L)}
    (he : countBits σ = countBits τ) (hz : v σ = 0) : v τ = 0 := by
  obtain ⟨e,rfl⟩ := permute_count he
  exact (show e ∈ preserveZero v from swaps_generate _ (hg.zero_hop ht hv) e) σ hz

theorem Ground.full (hg : Ground t μ L ψ) (ht : 0 < t) (hp : HasCount m ψ)
    {σ : Config (Site L)} (he : countBits σ = m) : ψ σ ≠ 0 := by
  obtain ⟨τ,hτ⟩ := some_wave hg.1
  exact fun hz => hτ (hg.zero_sector ht hg.eigen (he.trans (hp τ hτ).symm) hz)

theorem Ground.simple (hg : Ground t μ L ψ) (ht : 0 < t) (hp : HasCount m ψ)
    (hv : AtEnergy t μ (energy t μ L ψ) L v) (hq : HasCount m v) :
    ∃ z : ℂ, v = z • ψ := by
  obtain ⟨σ,hσ⟩ := some_wave hg.1
  let z := v σ / ψ σ
  have he : AtEnergy t μ (energy t μ L ψ) L (v - z • ψ) := by
    simpa only [one_smul] using hv.combo hg.eigen 1 z
  have hz : (v - z • ψ) σ = 0 := by simp [z, div_mul_cancel₀ _ hσ]
  refine ⟨z,funext fun τ => ?_⟩
  by_cases hτ : countBits τ = m
  · exact sub_eq_zero.mp (hg.zero_sector ht he ((hp σ hσ).trans hτ.symm) hz)
  have h₁ : ψ τ = 0 := by by_contra h; exact hτ (hp τ h)
  have h₂ : v τ = 0 := by by_contra h; exact hτ (hq τ h)
  simp [h₁,h₂]

end CubicXY
