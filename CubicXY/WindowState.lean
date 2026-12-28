module

public import CubicXY.SlabBound

/-! Normalized number-projected waves and positivity for the central transfer. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

def rootFactor (t T μ : ℝ) (L : ℕ) (q : Option ℕ) := (√(Z (gen t T μ L) q))⁻¹

def windowWave (t T μ : ℝ) (q : Option ℕ) (k : Axis) (z : Site L) (a : ℝ) :=
  (rootFactor t T μ L q : ℂ) • (flow (lift2 (twisted t T μ L k a)) (1/4) *ᵥ
    boundary (inversion z) q)

def windowAmp (t T μ : ℝ) (q : Option ℕ) (k : Axis) (z : Site L) (D : Two L) : Phases :=
  fun a d => ev (windowWave t T μ q k z a)
    (inserted (lift2 (twisted t T μ L k a)) (colorCurrent t T L k a)
      (waveBond (sameHop t T L k) a) D (spanTime (sizeRate t T μ)) d)

theorem levels_twisted (t T μ : ℝ) (L : ℕ) (k : Axis) (a : ℝ) :
    Nonempty (Levels (twisted t T μ L k a)) := arc_levels _ _ _ _ _ _

theorem twisted_herm (t T μ : ℝ) (L : ℕ) (k : Axis) (a : ℝ) :
    (twisted t T μ L k a).IsHermitian :=
  (Classical.choice (levels_twisted t T μ L k a)).selfadjoint

theorem gen_positive (t T μ : ℝ) (hq : admissible (Site L) q) :
    0 < Z (gen t T μ L) q := by
  rw [← twisted_zero _ _ _ _ 0]
  exact (Classical.choice (levels_twisted _ _ _ _ _ _)).positive q hq

theorem root_square (t T μ : ℝ) (hq : admissible (Site L) q) :
    ‖(rootFactor t T μ L q:ℂ)‖^2 = (Z (gen t T μ L) q)⁻¹ := by
  rw [rootFactor,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt (gen_positive t T μ hq).le]

theorem window_mass (t T μ : ℝ) (hq : admissible (Site L) q)
    (k : Axis) (z : Site L) (a : ℝ) :
    mass (windowWave t T μ q k z a) = (Z (gen t T μ L) q)⁻¹ * Z (twisted t T μ L k a) q := by
  rw [windowWave,mass_smul,root_square _ _ _ hq,(reflected_trace z t T μ q k a).2.2]

theorem window_max (h : 0 ≤ t/T) (μ : ℝ) (hq : admissible (Site L) q)
    (k : Axis) (z : Site L) (a : ℝ) : mass (windowWave t T μ q k z a) ≤ 1 := by
  rw [window_mass _ _ _ hq,inv_mul_le_iff₀ (gen_positive _ _ _ hq),mul_one]
  exact (arc_under h μ L k q a).trace

theorem window_one (t T μ : ℝ) (hq : admissible (Site L) q) (k : Axis) (z : Site L) :
    mass (windowWave t T μ q k z 0) = 1 := by
  rw [window_mass _ _ _ hq,twisted_zero,inv_mul_cancel₀ (gen_positive t T μ hq).ne']

theorem windowAmp_plain (t T μ : ℝ) (q : Option ℕ) (k : Axis) (z : Site L) (a : ℝ) :
    (windowAmp t T μ q k z 1 a 0).re = mass (windowWave t T μ q k z a) := by
  rw [windowAmp,insert_one,slab_zero,ev_one,Complex.ofReal_re]

theorem windowAmp_pos (h : 0 ≤ t/T) (μ : ℝ) (q : Option ℕ) (k : Axis)
    (z : Site L) {D : Two L} (hd : EntryPos (foldOp D)) : PhasePos (windowAmp t T μ q k z D) := by
  have hh := size_min t T μ
  have ho := outer_kernel h μ L k (sub_nonneg.mpr (span_le hh))
  have hi := color_kernel h μ L k (span_pos hh).le
  have hf := ((((ho.mul hi).mul (SpectralSign.const hd)).mul hi).mul ho).ev
    (boundary_nonneg _ (mirror_twice z) q)
  simp only [← fold_mul,flat_ev] at hf
  have hg := PhasePos.scale _ (sq_nonneg ‖(rootFactor t T μ L q:ℂ)‖) hf
  convert hg using 1
  funext a d
  rw [windowAmp,windowWave,ev_scale,insert_outside (lift_herm (twisted_herm _ _ _ _ _ _)),
    Complex.real_smul]
  rfl

theorem tag_herm (L : ℕ) : (tagMean L).IsHermitian := by
  simp [IsHermitian,tagMean,conjTranspose_sum,crossover_adj]

theorem tag_unit (x : X) : EntryPos (1 + foldOp (crossover x x)) ∧
    EntryPos (1 - foldOp (crossover x x)) := by
  have he (i j : Config (X × Bool)) : 0 ≤ (1 + foldOp (crossover x x)) i j ∧
      0 ≤ (1 - foldOp (crossover x x)) i j := by
    obtain ⟨σ,rfl⟩ := (bits X).surjective i
    obtain ⟨τ,rfl⟩ := (bits X).surjective j
    rw [diagonal_transfer,Matrix.add_apply,Matrix.sub_apply,diag_bits,Matrix.one_apply]
    by_cases he : σ = τ
    · subst τ
      cases σ x <;> norm_num
    simp [he]
  exact ⟨fun i j => (he i j).1,fun i j => (he i j).2⟩

theorem tag_sign (L : ℕ) : EntryPos (foldOp (1 + tagMean L)) ∧
    EntryPos (foldOp (1 - tagMean L)) := by
  have hz : 0 ≤ (volume L)⁻¹ := (inv_pos.mpr (volume_pos L)).le
  have he : (volume L)⁻¹ • (∑ _ : Site L, (1 : Two L)) = 1 := by
    rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      show (Fintype.card (Site L):ℝ) = volume L from rfl,inv_mul_cancel₀ (volume_pos L).ne',one_smul]
  have hp := scale_pos hz (sum_pos_entries (u:=univ) (fun x _ => (tag_unit (X:=Site L) x).1))
  have hm := scale_pos hz (sum_pos_entries (u:=univ) (fun x _ => (tag_unit (X:=Site L) x).2))
  simp only [sum_add_distrib,sum_sub_distrib,smul_add,smul_sub,he] at hp hm
  rw [fold_add,fold_sub,fold_one,tagMean,← Complex.coe_smul,fold_smul,fold_sum,Complex.coe_smul]
  exact ⟨hp,hm⟩

end CubicXY.Heat
