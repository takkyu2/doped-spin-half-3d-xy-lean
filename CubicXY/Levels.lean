module

public import CubicXY.HeatDensity
public import CubicXY.Block

/-! Simultaneous diagonalization by shifting different particle counts apart. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

theorem occurs (h : H.IsHermitian) (hv : v ≠ 0) (he : H *ᵥ v = (a:ℂ) • v) :
    ∃ i, h.eigenvalues i = a := by
  by_contra! hn
  let f := fun i => ((h.eigenvalues i - a : ℝ) : ℂ)
  have hf (i) : f i ≠ 0 := by unfold f; exact_mod_cast sub_ne_zero.mpr (hn i)
  have hz : resolve h f *ᵥ v = 0 := by
    rw [show resolve h f = _ from (resolve_shift h a).symm,Matrix.sub_mulVec,
      Matrix.smul_mulVec,Matrix.one_mulVec,he,sub_self]
  have hw := congrArg ((resolve h (fun i => (f i)⁻¹)).mulVec) hz
  rw [Matrix.mulVec_mulVec,resolve_mul,Matrix.mulVec_zero] at hw
  exact hv (by simpa only [fun i => inv_mul_cancel₀ (hf i),resolve_one,Matrix.one_mulVec] using hw)

theorem bias_comm (hc : Commute (numOp X) H) (c : ℝ) : Commute (numOp X) (bias H c) :=
  hc.add_right ((Commute.refl _).smul_right _)

theorem bias_sector (hh : H.IsHermitian) (hc : Commute (numOp X) H)
    (he : bias H c *ᵥ v = (a:ℂ) • v) (m : ℤ) :
    H *ᵥ sector m v = ((a - c*m:ℝ):ℂ) • sector m v := by
  have hf := congrArg (sector m) he
  rw [sector_mulVec (bias_comm hc c) (bias_herm hh c),bias,Matrix.add_mulVec,
    Matrix.smul_mulVec,(sector_count _ _).eigen,smul_smul,sector_smul] at hf
  rw [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_intCast,sub_smul]
  exact eq_sub_of_add_eq hf

def scaleBound (h : H.IsHermitian) := ∑ i, |h.eigenvalues i|

theorem bias_bound (hh : H.IsHermitian) (hc : Commute (numOp X) H)
    (he : bias H c *ᵥ v = (a:ℂ) • v) (i : Config X) (hi : v i ≠ 0) :
    |a-c*countBits i| ≤ scaleBound hh := by
  have hv : sector (countBits i) v ≠ 0 := fun h => hi (by simpa [sector] using congrFun h i)
  obtain ⟨j,hj⟩ := occurs hh hv (bias_sector hh hc he (countBits i))
  rw [← hj]
  exact single_le_sum (f := fun j => |hh.eigenvalues j|) (fun _ _ => abs_nonneg _) (mem_univ j)

theorem too_far {C : ℝ} {m n : ℤ}
    (hm : |a-(2*C+1)*m| ≤ C) (hn : |a-(2*C+1)*n| ≤ C) : m = n := by
  have hc := (abs_nonneg _).trans hm
  have h (i j : ℤ) (hl : i < j) : (2*C+1) * (i:ℝ) + (2*C+1) ≤ (2*C+1) * (j:ℝ) := by
    have hh : (i:ℝ) + 1 ≤ (j:ℝ) := by exact_mod_cast (show i+1 ≤ j by omega)
    nlinarith
  rcases lt_trichotomy m n with he|he|he
  · linarith [h _ _ he,(abs_le.mp hm).2,(abs_le.mp hn).1]
  · exact he
  · linarith [h _ _ he,(abs_le.mp hn).2,(abs_le.mp hm).1]

structure Levels (H : Op X) where
  aux : Op X
  herm : aux.IsHermitian
  E : Config X → ℝ
  N : Config X → ℕ
  fixed : ∀ i, HasCount (N i) (mode herm i)
  eig : ∀ i, H *ᵥ mode herm i = (E i:ℂ) • mode herm i

theorem levels_exist (hh : H.IsHermitian) (hc : Commute (numOp X) H) :
    Nonempty (Levels H) := by
  let c := 2*scaleBound hh+1
  let g := bias_herm hh c
  have hu (i : Config X) : ∃ σ, mode g i σ ≠ 0 := by
    by_contra! hz
    have h := mode_unit g i
    simp [mass,hz] at h
  choose σ hσ using hu
  let n (i : Config X) := (occupied (σ i)).card
  have hf (i) : HasCount (n i) (mode g i) := by
    intro τ hτ
    rw [show (n i:ℤ) = countBits (σ i) from (count_card _).symm]
    exact too_far (bias_bound hh hc (mode_vector g i) τ hτ)
      (bias_bound hh hc (mode_vector g i) (σ i) (hσ i))
  refine ⟨⟨bias H c,g,fun i => g.eigenvalues i - c * (n i:ℤ),n,hf,fun i => ?_⟩⟩
  have hv := bias_sector hh hc (mode_vector g i) (n i)
  rwa [(hf i).fixed] at hv

end CubicXY.Heat
