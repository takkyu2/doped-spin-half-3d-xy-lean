module

public import CubicXY.NoSkip

/-! Selection by a longitudinal field for every finite box. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

variable {t μ η : ℝ} {L : ℕ} {m n : ℤ} {ψ φ : Wave (Site L)}

theorem HasCount.sum_number (hp : HasCount m ψ) (hu : mass ψ = 1) :
    ∑ x, pair (pureMoments ψ) x x = (m : ℝ) := by
  have he : ev ψ (numOp _) = m := by
    rw [← br_ev,hp.eigen,br_smul,br_self,hu,Complex.ofReal_one,mul_one]
  rw [numOp,ev_sum] at he
  simpa only [pair_pure,Complex.re_sum,Complex.intCast_re] using congrArg Complex.re he

theorem HasCount.density (hp : HasCount m ψ) (hu : mass ψ = 1) :
    rho (averaged L ψ) = (m:ℝ) / volume L := by
  change pair (averaged L ψ) 0 0 = _
  simp only [pair_averaged,project_zero,add_zero,hp.sum_number hu]

theorem HasCount.energy_field (hp : HasCount m ψ) (hu : mass ψ = 1) (t μ : ℝ) :
    energy t μ L ψ = energy t 0 L ψ - μ * (m : ℝ) := by
  simp only [← total_pure,total,Finset.sum_sub_distrib,← Finset.mul_sum,
    hp.sum_number hu,zero_mul,sub_zero]

theorem Ground.count_mono (hg : Ground t μ L ψ) (hp : HasCount m ψ)
    (hf : Ground t η L φ) (hq : HasCount n φ) (hl : μ < η) : m ≤ n := by
  have ha := hg.2 _ hf.1
  have hb := hf.2 _ hg.1
  rw [hp.energy_field hg.1,hq.energy_field hf.1] at ha hb
  have hc : 0 ≤ (η-μ)*((n:ℝ)-m) := by linarith
  exact_mod_cast le_of_sub_nonneg (nonneg_of_mul_nonneg_right hc (sub_pos.mpr hl))

def selects (t : ℝ) (L : ℕ) (m : ℤ) := {μ | ∃ v, Ground t μ L v ∧ HasCount m v}

theorem closed_selects (t : ℝ) (L : ℕ) (m : ℤ) : IsClosed (selects t L m) := by
  rcases (selects t L m).eq_empty_or_nonempty with h|⟨η,ψ,hg,hp⟩
  · rw [h]; exact isClosed_empty
  have he : selects t L m =
      ⋂ (v : Wave (Site L)) (_ : mass v = 1), {μ | energy t μ L ψ ≤ energy t μ L v} := by
    ext μ
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨φ,hf,hq⟩ v hv
      apply le_trans _ (hf.2 v hv)
      have hk := hg.2 _ hf.1
      rw [hp.energy_field hg.1,hq.energy_field hf.1] at hk ⊢
      linarith
    · exact fun h => ⟨ψ,⟨hg.1,h⟩,hp⟩
  have hc (u : Wave (Site L)) : Continuous (fun μ => energy t μ L u) := by
    simp only [← total_pure,total]
    fun_prop
  rw [he]
  exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_le (hc ψ) (hc v)

theorem extreme_fields (t : ℝ) (L : ℕ) :
    (selects t L 0).Nonempty ∧ (selects t L (Fintype.card (Site L))).Nonempty := by
  obtain ⟨v,hv⟩ := exists_ground t 0 L
  let E := energy t 0 L v
  have hE : E ≤ 0 := by
    have h := hv.2 _ (product_mass _ (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp))
    rw [product_energy _ _ _ (by simp)] at h
    simpa [E] using h
  constructor
  · obtain ⟨ψ,m,hg,hp⟩ := sector_ground t (E-1) L
    have h := hg.2 _ (product_mass _ (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp))
    rw [hp.energy_field hg.1,product_energy _ _ _ (by simp)] at h
    have hm : m = 0 := by
      by_contra hn
      have he : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from by have := hp.bounds hg.1; omega)
      have hw : E ≤ energy t 0 L ψ := hv.2 _ hg.1
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show E - 1 ≤ 0 by linarith) (sub_nonneg.mpr he)]
    exact ⟨_,ψ,hg,hm ▸ hp⟩
  · obtain ⟨ψ,m,hg,hp⟩ := sector_ground t (1-E) L
    have h := hg.2 _ (product_mass _ (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp))
    rw [hp.energy_field hg.1,product_energy _ _ _ (by simp)] at h
    have hm : m = Fintype.card (Site L) := by
      by_contra hn
      have he : (m:ℝ)+1 ≤ volume L := by
        unfold volume
        exact_mod_cast (show m + 1 ≤ Fintype.card (Site L) from by have := hp.bounds hg.1; omega)
      have hw : E ≤ energy t 0 L ψ := hv.2 _ hg.1
      nlinarith [mul_nonneg (show 0 ≤ 1 - E by linarith) (sub_nonneg.mpr he)]
    exact ⟨_,ψ,hg,hm ▸ hp⟩

theorem field_for_count (ht : 0 < t) (L : ℕ) (m : ℤ)
    (hm : 0 ≤ m) (hv : m ≤ Fintype.card (Site L)) : (selects t L m).Nonempty := by
  let V : ℤ := Fintype.card (Site L)
  let A := ⋃ i ∈ Set.Icc 0 m, selects t L i
  let B := ⋃ i ∈ Set.Icc m V, selects t L i
  have ha : IsClosed A := (Set.finite_Icc _ _).isClosed_biUnion fun i _ => closed_selects t L i
  have hb : IsClosed B := (Set.finite_Icc _ _).isClosed_biUnion fun i _ => closed_selects t L i
  have hu : (Set.univ : Set ℝ) ⊆ A ∪ B := by
    intro μ _
    obtain ⟨ψ,i,hg,hp⟩ := sector_ground t μ L
    have hi := hp.bounds hg.1
    rcases le_total i m with h|h
    · exact .inl (Set.mem_iUnion₂.mpr ⟨i,⟨hi.1,h⟩,ψ,hg,hp⟩)
    · exact .inr (Set.mem_iUnion₂.mpr ⟨i,⟨h,hi.2⟩,ψ,hg,hp⟩)
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := extreme_fields t L
  obtain ⟨μ,_,h₁,h₂⟩ := isPreconnected_closed_iff.mp isPreconnected_univ A B ha hb hu
    ⟨x,Set.mem_univ _,Set.mem_iUnion₂.mpr ⟨0,⟨le_rfl,hm⟩,hx⟩⟩
    ⟨y,Set.mem_univ _,Set.mem_iUnion₂.mpr ⟨V,⟨hv,le_rfl⟩,hy⟩⟩
  obtain ⟨i,⟨_,hi⟩,ψ,hg,hp⟩ := Set.mem_iUnion₂.mp h₁
  obtain ⟨j,⟨hj,_⟩,φ,hf,hq⟩ := Set.mem_iUnion₂.mp h₂
  have := hg.count_gap ht hp hf hq
  rcases (show i = m ∨ j = m by omega) with rfl|rfl
  · exact ⟨μ,ψ,hg,hp⟩
  · exact ⟨μ,φ,hf,hq⟩

end CubicXY
