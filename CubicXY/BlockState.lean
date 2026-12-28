module

public import CubicXY.Far
public import CubicXY.CanonicalClaims

/-! Removing coherence between different total numbers keeps the whole neutral algebra. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

def blocks (ψ : Wave X) : Table X :=
  family fun n : ↥(allCounts X) => sector n.val ψ

theorem blocks_ensemble (ψ : Wave X) (h : mass ψ = 1) : blocks ψ ∈ ensembles X := by
  apply family_normal
  rw [family_empty,← Finset.attach_eq_univ,Finset.sum_attach (allCounts X) (fun n => mass (sector n ψ)),
    sector_mass,h,Complex.ofReal_one]

theorem word_block (w : Word X) (hw : diff w = 0) (i j : Config X)
    (h : countBits i ≠ countBits j) : wordOp w i j = 0 := by
  have he := comm_num_word w
  rw [hw,Int.cast_zero,zero_smul,sub_eq_zero,num_diag] at he
  have hh := congrArg (fun M : Op X => M i j) he
  simp only [diagonal_mul,mul_diagonal] at hh
  by_contra hn
  rw [mul_comm (wordOp w i j)] at hh
  exact h (by exact_mod_cast mul_right_cancel₀ hn hh)

theorem blocks_apply (ψ : Wave X) (w : Word X) :
    blocks ψ w = if diff w = 0 then pureMoments ψ w else 0 := by
  rw [blocks,family_apply]
  split
  · rename_i hw
    rw [← attach_eq_univ,Finset.sum_attach (allCounts X) (fun n => ev (sector n ψ) (wordOp w))]
    unfold pureMoments ev
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [sum_eq_single_of_mem (countBits σ) (count_mem σ)]
    · rw [show sector (countBits σ) ψ σ = ψ σ by simp [sector]]
      apply congrArg
      refine sum_congr rfl fun τ _ => ?_
      by_cases he : countBits σ = countBits τ
      · simp [sector,he]
      dsimp only
      rw [word_block w hw _ _ he,zero_mul,zero_mul]
    intro m _ he
    simp [sector,Ne.symm he]
  rename_i hw
  exact sum_eq_zero fun n _ => (sector_count n.val ψ).neutral w hw

theorem blocks_single (ψ : Wave X) : NoSingle (blocks ψ) := by
  intro x b
  cases b <;> simp [blocks_apply,diff]

variable {ψ : Wave (Site L)} {ω : State} {u : ℕ → ℝ}

theorem blocks_uniform (h : mass ψ = 1) (hi : UniformWave ψ) : Homogeneous (blocks ψ) := by
  refine ⟨blocks_ensemble _ h,fun x w => ?_⟩
  rw [blocks_apply,diff_relabel,hi.word,blocks_apply]

theorem blocks_pair (x : Site L) : boxPair (blocks ψ) x = cBox ψ x := by
  have hr : Rep (blocks ψ) := rep_family (fun n : ↥(allCounts (Site L)) => sector n.val ψ)
  rw [boxPair,← hop_word,hr.word,blocks_apply,ite_eq_left (by rfl),pureMoments,hop_word,cBox]

theorem blocks_spectrum (hi : UniformWave ψ) : SpectrumAt (blocks ψ) (finiteOrder L ψ) := by
  rw [hi.order_eq]
  exact remove_atom (occP ψ) (occ_nonneg ψ) (fun x => by rw [blocks_pair,hi.occ_inv]; rfl)

theorem blocks_limit (ht : 0 < t) (hμ : μ ∈ band t) (h : Minimizes t μ ω) (hs : Symmetric ω)
    (hu : Tendsto u atTop (𝓝 μ)) (w : Word Cell) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ ψ, Ground t (u L) L ψ → dist (periodic (blocks ψ) w) (ω w) < ε := by
  by_cases hw : charge w = 0
  · filter_upwards [moving_neutral ht hμ h hu w hw ε hε] with L hL φ hf
    rw [periodic,blocks_apply,diff_relabel,ite_eq_left (show diff w = 0 from hw)]
    exact hL _ hf
  refine Eventually.of_forall fun L φ _ => ?_
  rw [periodic,blocks_apply,diff_relabel,ite_eq_right (show diff w ≠ 0 from hw),hs w hw,dist_self]
  exact hε

theorem block_phase (h : Ground t μ L ψ) (ht : 0 < t) {σ τ : Config (Site L)}
    (he : countBits σ = countBits τ) : 0 ≤ conj (ψ σ) * ψ τ := by
  by_cases hz : ψ σ = 0
  · simp [hz]
  have hc := h.eigen.combo (h.modulus_eigen ht h.eigen) (‖ψ σ‖:ℂ) (ψ σ)
  have hv := h.zero_sector ht hc he (by simp [modulus,mul_comm])
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,modulus,sub_eq_zero] at hv
  have hn : (‖ψ σ‖:ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  have hi : conj (ψ σ) * ψ τ = (‖ψ σ‖:ℂ) * (‖ψ τ‖:ℂ) := by
    apply mul_left_cancel₀ hn
    rw [mul_left_comm,hv,← mul_assoc,Complex.conj_mul',sq,mul_assoc]
  rw [hi]
  exact mul_nonneg (by positivity) (by positivity)

theorem block_positive (h : Ground t μ L ψ) (ht : 0 < t) (x y : Site L) :
    0 ≤ ev ψ (hop x y) := by
  refine sum_nonneg fun σ _ => ?_
  by_cases he : x = y
  · subst y
    rw [number_action]
    split
    · exact block_phase h ht rfl
    simp
  rw [hop_action he]
  split
  · exact block_phase h ht (count_perm _ _).symm
  simp

end CubicXY.Heat
