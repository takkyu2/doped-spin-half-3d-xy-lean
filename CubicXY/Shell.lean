module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import CubicXY.Moments

/- Adapted from takkyu2/square-xy-bec-lean (XY/Condensation.lean). -/

/-!
# Integrable inverse square singularity at all eight corners, including on even tori
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

section Radius

open Real

variable {L : ℕ}

def indexDist (x : Coord L) : ℕ :=
  if 4*x.val ≤ L+4 then 2*x.val
  else if 2*x.val ≤ L+4 then L+4-2*x.val
  else if 4*x.val ≤ 3*(L+4) then 2*x.val-(L+4) else 2*(L+4)-2*x.val

def quarter (x : Coord L) : Fin 4 :=
  if 4*x.val ≤ L+4 then 0
  else if 2*x.val ≤ L+4 then 1
  else if 4*x.val ≤ 3*(L+4) then 2 else 3

theorem indexDist_small (x : Coord L) : 2*indexDist x ≤ L+4 := by
  have := x.val_lt
  unfold indexDist
  split_ifs <;> omega

theorem indexDist_zero (ho : Odd (L+4)) (x : Coord L) : indexDist x = 0 ↔ x = 0 := by
  obtain ⟨k,hk⟩ := ho
  have := x.val_lt
  rw [← ZMod.val_eq_zero]
  unfold indexDist
  split_ifs <;> omega

theorem indexDist_injective {x y : Coord L} (hq : quarter x = quarter y)
    (hd : indexDist x = indexDist y) : x = y := by
  have hx := x.val_lt
  have hy := y.val_lt
  apply ZMod.val_injective
  unfold quarter at hq
  unfold indexDist at hd
  split_ifs at * <;> first | contradiction | omega

def smallCoords (L : ℕ) (r : ℝ) :=
  Finset.univ.filter fun x : Coord L => (indexDist x : ℝ) ≤ r

theorem card_coords (L : ℕ) (r : ℝ) (hr : 1 ≤ r) :
    ((smallCoords L r).card:ℝ) ≤ 8*r := by
  let f (i : smallCoords L r) : Fin 4 × Fin (⌊r⌋₊+1) :=
    (quarter i.val,⟨indexDist i.val,Nat.lt_succ_of_le
      (Nat.le_floor ((Finset.mem_filter.mp i.property).2))⟩)
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (indexDist_injective (congrArg Prod.fst he)
      (congrArg (fun z => z.2.val) he))
  have he := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at he
  have hh : ((smallCoords L r).card:ℝ) ≤ 4*((⌊r⌋₊:ℝ)+1) := by exact_mod_cast he
  linarith [Nat.floor_le (show 0 ≤ r by linarith)]

theorem angle_short (x : Coord L) :
    |sin (angle x)| = |sin (π * (indexDist x : ℝ) / (L+4:ℝ))| := by
  have hv := x.val_lt
  rw [angle,indexDist]
  split_ifs
  · push_cast; congr 2; ring
  · rw [Nat.cast_sub (by omega : 2*x.val ≤ L+4)]
    push_cast
    rw [show π * (L+4-2*(x.val:ℝ)) / (L+4:ℝ) =
        π - 2*π*(x.val:ℝ)/(L+4:ℝ) by field_simp,sin_pi_sub]
  · rw [Nat.cast_sub (by omega : L+4 ≤ 2*x.val)]
    push_cast
    rw [show π * (2*(x.val:ℝ)-(L+4)) / (L+4:ℝ) =
        2*π*(x.val:ℝ)/(L+4:ℝ) - π by field_simp,sin_sub_pi,abs_neg]
  · rw [Nat.cast_sub (by omega : 2*x.val ≤ 2*(L+4))]
    push_cast
    rw [show π * (2*(L+4:ℝ)-2*(x.val:ℝ)) / (L+4:ℝ) =
        2*π - 2*π*(x.val:ℝ)/(L+4:ℝ) by field_simp,sin_two_pi_sub,abs_neg]

theorem angle_lower (x : Coord L) :
    2 * (indexDist x : ℝ) / (L+4:ℝ) ≤ |sin (angle x)| := by
  have he : 2*(indexDist x : ℝ) ≤ L+4 := by exact_mod_cast indexDist_small x
  have hu : π * (indexDist x : ℝ)/(L+4:ℝ) ≤ π/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left he pi_pos.le]
  rw [angle_short]
  refine le_trans (le_of_eq ?_) ((mul_le_sin (by positivity) hu).trans (le_abs_self _))
  field_simp

theorem dist_weight (p : Site L) (k : Axis) :
    2 * (indexDist (component p k) : ℝ) / (L+4:ℝ) ≤ √(weightP p) := by
  have he := angle_lower (component p k)
  rw [← sinP_eq] at he
  refine he.trans (Real.le_sqrt_of_sq_le ?_)
  rw [sq_abs,weightP]
  fin_cases k <;> simp <;> nlinarith [sq_nonneg (sinP p 0),sq_nonneg (sinP p 1),sq_nonneg (sinP p 2)]

theorem weightP_zero (p : Site L) : weightP p = 0 ↔
    indexDist p.1 = 0 ∧ indexDist p.2.1 = 0 ∧ indexDist p.2.2 = 0 := by
  constructor
  · intro hz
    have hh (k) : indexDist (component p k) = 0 := by
      have he := dist_weight p k
      rw [hz,sqrt_zero,div_le_iff₀ (by positivity),zero_mul] at he
      exact_mod_cast (show (indexDist (component p k):ℝ) = 0 by
        linarith [Nat.cast_nonneg (α := ℝ) (indexDist (component p k))])
    exact ⟨hh 0,hh 1,hh 2⟩
  rintro ⟨hx,hy,hz⟩
  have he (k : Axis) (h : indexDist (component p k) = 0) : sinP p k = 0 := by
    rw [sinP_eq,← abs_eq_zero,angle_short,h]
    simp
  rw [weightP,he 0 hx,he 1 hy,he 2 hz]
  norm_num

theorem weightP_pos (ho : Odd (L+4)) {p : Site L} (hp : p ≠ 0) : 0 < weightP p := by
  refine lt_of_le_of_ne (weightP_nonneg _) ?_
  intro h
  obtain ⟨hx,hy,hz⟩ := (weightP_zero p).mp h.symm
  simp only [indexDist_zero ho] at hx hy hz
  exact hp (Prod.ext hx (Prod.ext hy hz))

end Radius

section Shell

open Finset Real

variable {L : ℕ}

def wing (s : ℝ) (x y z : Coord L) :=
  if 0 < indexDist x ∧ (indexDist x:ℝ) ≤ s*(L+4) ∧
      indexDist y ≤ indexDist x ∧ indexDist z ≤ indexDist x
    then ((L+4:ℝ) / indexDist x)^2 else 0

theorem wing_nonneg (s : ℝ) (x y z : Coord L) : 0 ≤ wing s x y z := by
  unfold wing; split <;> positivity

theorem wing_row (s : ℝ) (x : Coord L) :
    ∑ y, ∑ z, wing s x y z ≤ 64*(L+4:ℝ)^2 := by
  by_cases h : 0 < indexDist x ∧ (indexDist x:ℝ) ≤ s*(L+4)
  · have hd : 1 ≤ (indexDist x : ℝ) := by exact_mod_cast h.1
    let C := (L+4:ℝ) / indexDist x
    let m := ((smallCoords L (indexDist x)).card:ℝ)
    have he (y : Coord L) : ∑ z, wing s x y z =
        if indexDist y ≤ indexDist x then m*C^2 else 0 := by
      split
      · rename_i hy
        simp [wing,h.1,h.2,hy,C,m,smallCoords,← sum_filter]
      · rename_i hy
        simp [wing,h.1,h.2,hy]
    have eq : ∑ y, ∑ z, wing s x y z = m*(m*C^2) := by
      simp_rw [he]
      simp [← sum_filter,m,smallCoords]
    rw [eq,← mul_assoc,← sq]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (card_coords L _ hd) 2) (sq_nonneg C)).trans_eq ?_
    have hx : 0 < (indexDist x : ℝ) := by linarith
    unfold C
    field_simp
    ring
  have he (y z : Coord L) : wing s x y z = 0 := by
    unfold wing
    exact ite_eq_right (fun hh => h ⟨hh.1,hh.2.1⟩)
  simp only [he,sum_const_zero]
  positivity

theorem wing_sum {s : ℝ} (hs : 0 ≤ s) (L : ℕ) :
    ∑ x : Coord L, ∑ y, ∑ z, wing s x y z ≤ 512*s*volume L := by
  let r := s*(L+4)
  by_cases hr : 1 ≤ r
  · have he : ∑ x : Coord L, ∑ y, ∑ z, wing s x y z =
        ∑ x ∈ smallCoords L r, ∑ y, ∑ z, wing s x y z := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro x _ hx
      have hh : ¬ (indexDist x : ℝ) ≤ r :=
        fun hh => hx (mem_filter.mpr ⟨mem_univ _,hh⟩)
      simp [wing,show ¬(indexDist x : ℝ) ≤ s*(L+4) from hh]
    rw [he]
    refine (sum_le_sum fun x _ => wing_row s x).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (card_coords L r hr) (by positivity)).trans_eq ?_
    rw [volume_eq]
    unfold r
    ring
  have he (x y z : Coord L) : wing s x y z = 0 := by
    unfold wing
    exact ite_eq_right (fun h => hr (le_trans (by exact_mod_cast h.1) h.2.1))
  simp only [he,sum_const_zero,volume_eq]
  positivity

def singularPart (s : ℝ) (p : Site L) :=
  if √(weightP p) ≤ s then (weightP p)⁻¹ else 0

theorem singularPart_nonneg (s : ℝ) (p : Site L) : 0 ≤ singularPart s p := by
  unfold singularPart
  split
  · exact inv_nonneg.mpr (weightP_nonneg p)
  exact le_rfl

theorem singularPart_wings (s : ℝ) (p : Site L) :
    singularPart s p ≤ wing s p.1 p.2.1 p.2.2 +
      wing s p.2.1 p.1 p.2.2 + wing s p.2.2 p.1 p.2.1 := by
  have h₁ := wing_nonneg s p.1 p.2.1 p.2.2
  have h₂ := wing_nonneg s p.2.1 p.1 p.2.2
  have h₃ := wing_nonneg s p.2.2 p.1 p.2.1
  rw [singularPart]
  split
  · rename_i h
    rcases (weightP_nonneg p).eq_or_lt with hz|hw
    · rw [← hz,inv_zero]; linarith
    have hn : ¬(indexDist p.1 = 0 ∧ indexDist p.2.1 = 0 ∧ indexDist p.2.2 = 0) :=
      fun e => hw.ne ((weightP_zero _).mpr e).symm
    have ha (x y z : Coord L) (hx : 0 < indexDist x)
        (he : 2*(indexDist x:ℝ) / (L+4) ≤ √(weightP p))
        (hxy : indexDist y ≤ indexDist x) (hxz : indexDist z ≤ indexDist x) :
        (weightP p)⁻¹ ≤ wing s x y z := by
      have hr : 0 < (indexDist x:ℝ) := by exact_mod_cast hx
      have ht := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (L+4:ℝ))
      rw [div_le_iff₀ (by positivity)] at he
      rw [wing,ite_eq_left ⟨hx,by linarith,hxy,hxz⟩,← sq_sqrt hw.le,← inv_pow]
      apply pow_le_pow_left₀ (by positivity)
      rw [← one_div,div_le_div_iff₀ (sqrt_pos.mpr hw) hr]
      linarith
    rcases le_total (indexDist p.2.1) (indexDist p.1) with hxy|hyx
    · rcases le_total (indexDist p.2.2) (indexDist p.1) with hxz|hzx
      · linarith [ha p.1 _ _ (by omega) (dist_weight p 0) hxy hxz]
      linarith [ha p.2.2 p.1 p.2.1 (by omega) (dist_weight p 2) hzx (by omega)]
    rcases le_total (indexDist p.2.2) (indexDist p.2.1) with hyz|hzy
    · linarith [ha p.2.1 _ _ (by omega) (dist_weight p 1) hyx hyz]
    linarith [ha p.2.2 p.1 p.2.1 (by omega) (dist_weight p 2) (by omega) hzy]
  linarith

theorem singularPart_sum {s : ℝ} (hs : 0 ≤ s) (L : ℕ) :
    ∑ p : Site L, singularPart s p ≤ 1536*s*volume L := by
  refine (sum_le_sum fun p _ => singularPart_wings s p).trans ?_
  simp only [sum_add_distrib,Fintype.sum_prod_type]
  have h₂ : (∑ x : Coord L, ∑ y, ∑ z, wing s y x z) ≤ 512*s*volume L := by
    rw [sum_comm]
    exact wing_sum hs L
  have h₃ : (∑ x : Coord L, ∑ y, ∑ z, wing s z x y) ≤ 512*s*volume L := by
    simp_rw [show ∀ x : Coord L, (∑ y, ∑ z, wing s z x y) =
      ∑ z, ∑ y, wing s z x y from fun _ => sum_comm]
    rw [sum_comm]
    exact wing_sum hs L
  linarith only [wing_sum hs L,h₂,h₃]

theorem singularPart_bound {s : ℝ} (hs : 0 ≤ s) (L : ℕ) :
    block L (singularPart s) ≤ 1536*s :=
  by rw [block_formula,div_le_iff₀ (volume_pos _)]; exact singularPart_sum hs L

end Shell
end CubicXY
