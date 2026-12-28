module

public import CubicXY.HotState

/-! Particle-hole symmetry and axis permutations preserve entropy. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset
open scoped ComplexOrder

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X ↪ Cell} {t T μ : ℝ}
  {ω η : State} {r : Table Layers} {a b : Row X}

def reflectBits (X : Type) : Op X :=
  Matrix.of fun σ τ => if flipC σ = τ then 1 else 0

omit [Fintype X] in
theorem flip_both (σ : Config X) : flipC (flipC σ) = σ := by
  funext x
  change (!(!(σ x))) = _
  simp

theorem reflect_act (ψ : Wave X) : reflectBits X *ᵥ ψ = holeWave ψ := by
  funext σ
  simp [Matrix.mulVec,reflectBits,dotProduct,holeWave]

theorem reflect_adj (X : Type) : (reflectBits X)ᴴ = reflectBits X := by
  ext σ τ
  have he : flipC τ = σ ↔ flipC σ = τ := by
    constructor <;> rintro rfl <;> rw [flip_both]
  simp [Matrix.conjTranspose_apply,reflectBits,he]

theorem reflect_unit (X : Type) [Fintype X] : IsGate (reflectBits X) := by
  rw [IsGate,reflect_adj]
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [← Matrix.mulVec_mulVec,reflect_act,reflect_act,Matrix.one_mulVec]
  funext σ
  simp [holeWave,flip_both]

theorem reflect_word (w : Word X) : act (reflectBits X) (wordOp w) = wordOp (flipW w) := by
  rw [act,reflect_adj]
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [← Matrix.mulVec_mulVec,reflect_act,← Matrix.mulVec_mulVec,reflect_act]
  funext σ
  change (wordOp w *ᵥ holeWave ψ) (flipC σ) = _
  rw [hole_action,flip_both]

theorem holes_entropy_le {m : Table X} (hm : m ∈ ensembles X) :
    entropy m ≤ entropy (holes m) := by
  have he : basisChange m (reflectBits X) = holes m := by
    funext w
    rw [basisChange,reflect_word,(show Rep m from ensemble_family hm).word]
    rfl
  rw [← he]
  exact entropy_act_le hm (reflect_unit _)

theorem holes_s (h : TI ω) : s (holes ω) = s ω := by
  unfold s
  congr 1
  funext L
  have he : pull (liftSite L) (holes ω) = holes (pull (liftSite L) ω) := by
    funext w
    simp only [pull_apply,holes,flipW_relabel]
  have hm : pull (liftSite L) ω ∈ ensembles (Site L) := h.1 _ _
  have hh := holes_entropy_le (ensemble_holes hm)
  rw [holes_twice] at hh
  rw [rate,rate,he,le_antisymm hh (holes_entropy_le hm)]

theorem Equilibrium.holes (h : Equilibrium t T μ ω) :
    Equilibrium t T (-μ) (CubicXY.holes ω) := by
  refine ⟨h.1.holes,fun η he => ?_⟩
  have hv := h.2 _ he.holes
  have hη := energy_holes t (-μ) he.1
  rw [neg_neg] at hη
  rw [score,holes_s he,hη,score] at hv
  rw [score,score,holes_s h.1,energy_holes t μ h.1.1]
  linarith

theorem transfer_adj (e : Equiv.Perm X) : (transfer e)ᴴ = transfer e.symm := by
  ext σ τ
  have h : τ ∘ e = σ ↔ σ ∘ e.symm = τ := by
    constructor <;> rintro rfl <;> simp [Function.comp_def]
  simp [transfer,Matrix.conjTranspose_apply,h]

theorem transfer_gate (e : Equiv.Perm X) : IsGate (transfer e) := by
  rw [IsGate,transfer_adj]
  exact transfer_inverse e.symm

theorem relabel_entropy_le {m : Table X} (hm : m ∈ ensembles X) (e : Equiv.Perm X) :
    entropy m ≤ entropy (pull e.toEmbedding m) := by
  have he : basisChange m (transfer e)ᴴ = pull e.toEmbedding m := by
    funext w
    rw [basisChange,act,conjTranspose_conjTranspose,(transfer_word e w).eq,mul_assoc,
      (transfer_gate e).rev,mul_one,(show Rep m from ensemble_family hm).word]
    rfl
  rw [← he]
  exact entropy_act_le hm (transfer_gate _).adj

theorem transpose_s (h : TI ω) (k : Axis) : s ω ≤ s (pull (transposeCell k) ω) := by
  refine le_ciInf fun L => (s_le h L).trans ?_
  have he : pull (liftSite L) (pull (transposeCell k) ω) =
      pull (switchAxis k).toEmbedding (pull (liftSite L) ω) := by
    rw [pull_comp,pull_comp]
    fin_cases k <;> rfl
  rw [rate,rate,he]
  exact div_le_div_of_nonneg_right (relabel_entropy_le (h.1 _ _) _) (volume_pos _).le

theorem Equilibrium.transpose (h : Equilibrium t T μ ω) (hT : 0 < T) (k : Axis) :
    Equilibrium t T μ (pull (transposeCell k) ω) := by
  have he : densityEnergy t μ (pull (transposeCell k) ω) = densityEnergy t μ ω := by
    simp only [densityEnergy,corr,rho,pull_apply,relabel_cons,relabel_nil,transposeCell,
      Equiv.toEmbedding_apply,switchAxis_step,switchAxis_zero]
    rw [Equiv.sum_comp (Equiv.swap 0 k) (fun i => (ω [(0,true),(step i,false)]).re)]
  refine ⟨h.1.pull _ (switchAxis_add k),fun η hη => (h.2 _ hη).trans ?_⟩
  rw [score,score,he]
  linarith [mul_le_mul_of_nonneg_left (transpose_s h.1 k) hT.le]

theorem Equilibrium.isotropic (h : Equilibrium t T μ ω) (hT : 0 < T) (ht : T ≤ t) (a : Axis) :
    (corr ω 0 (step a)).re = G ω := by
  have he := agree hT ht h (h.transpose hT a) [(0,true),(step a,false)] (by rfl)
  simp only [pull_apply,relabel_cons,relabel_nil,transposeCell,Equiv.toEmbedding_apply,
    switchAxis_zero,switchAxis_step,Equiv.swap_apply_right] at he
  exact congrArg Complex.re he

theorem Equilibrium.real (h : Equilibrium t T μ ω) (hT : 0 < T) (ht : T ≤ t) (x : Cell) :
    ((corr ω 0 x).re : ℂ) = corr ω 0 x := by
  have he : conj (corr ω 0 x) = corr ω 0 x := mirror hT ht h h _ rfl
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp he
  rw [hr,Complex.ofReal_re]

end CubicXY.Heat
