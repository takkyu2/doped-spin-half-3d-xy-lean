module

public import CubicXY.PoleProbe

/-! The signed colour response on the axial sine-zero planes and its complement. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {H U : Op (Site L)} {x m ε : ℝ}

def onPlane (k : Axis) (p : Site L) := if sinP p k = 0 then -(volume L)⁻¹ else 0
def offPlane (k : Axis) (p : Site L) := if sinP p k = 0 then 0 else (volume L)⁻¹

theorem plane_split (t T μ : ℝ) (L : ℕ) (q : Option ℕ) (k : Axis) (a : ℝ) :
    colourTest (L:=L) t T μ q k a (fun _ => (volume L)⁻¹) +
      colourTest (L:=L) t T μ q k a (onPlane k) =
      colourTest (L:=L) t T μ q k a (offPlane k) := by
  have he : offPlane (L:=L) k = fun p => (volume L)⁻¹ + onPlane k p := by
    funext p
    unfold offPlane onPlane
    split <;> simp
  rw [he]
  simp only [colour_repr,weightedLinks,Complex.ofReal_add,add_smul,sum_add_distrib,
    Matrix.add_mulVec,add_br,Complex.add_re,centre_add]

theorem plane_form (H U : Op (Site L)) (t T : ℝ) (k : Axis) (a s : ℝ) :
    ∑ p, onPlane k p * flowWeight t T k a p * overlapEven H U p s =
      (2*(t/T)*sin a/volume L) * poleSum H U k s := by
  rw [poleSum,Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : sinP p k = 0
  · simp only [onPlane,poleSign,flowWeight,h,ite_true,zero_mul]
    ring
  simp [onPlane,poleSign,h]

theorem phase_sine (hx : 0 < x) (hx' : x ≤ 1) (L : ℕ) :
    phaseStep x L ≤ 2*sin (phaseStep x L) := by
  have hp := phase_pos hx L
  have hs : phaseStep x L ≤ 1 := (le_mul_of_one_le_left hp.le
    (show 1 ≤ (L+4:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) L])).trans (phase_small hx' L)
  have hc := pow_le_pow_left₀ hp.le hs 2
  linarith only [hp,sin_ge_sub_cube hp.le,mul_le_mul_of_nonneg_right hc hp.le]

theorem plane_floor (ht : 0 < t) (hT : 0 < T) (μ : ℝ) (q : Option ℕ) (k : Axis)
    (hx : 0 < x) (hx' : x ≤ 1)
    (hb : ∀ s : ℝ, |s| ≤ spanTime (sizeRate t T μ) →
      m^2/2 * volume L^2 ≤ poleSum (twisted t T μ L k (phaseStep x L))
        (plate t T μ L q k (phaseStep x L)) k s) :
    2*spanTime (sizeRate t T μ)*((t/T)*x*(m^2/2))*√(volume L) ≤
      colourTest (L:=L) t T μ q k (phaseStep x L) (onPlane k) := by
  rw [mul_assoc (2*spanTime _)]
  refine test_floor t T μ q k _ _ (fun s hs => ?_)
  rw [plane_form]
  have hv := volume_pos L
  have hV := Real.sqrt_pos.mpr hv
  have hh : 0 < sin (phaseStep x L) := by linarith [phase_sine hx hx' L,phase_pos hx L]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb s hs) (by positivity))
  calc
    _ = phaseStep x L * ((t/T)*(m^2/2)*volume L) := by
      rw [phaseStep]
      field_simp
      rw [Real.sq_sqrt hv.le]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (phase_sine hx hx' L)
        (show 0 ≤ (t/T)*(m^2/2)*volume L by positivity)).trans_eq (by field_simp)

theorem outside_budget (ht : 0 < t) (hT : 0 < T) (μ : ℝ) (hq : admissible (Site L) q)
    (k : Axis) (hx : 0 < x) (hx' : x ≤ 1) :
    let U := plate t T μ L q k (phaseStep x L)
    ∑ p, offPlane k p ^ 2 * hsSq (ribbon U p) ≤ infraredPrice t T μ / (L+4:ℝ) := by
  intro U
  let a := phaseStep x L
  have hp := volume_pos L
  calc
    _ ≤ (volume L)⁻¹^2 * ((L+4:ℝ)^2 *
        ∑ p, slopeWeight k a p ^ 2 * content U p) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      refine sum_le_sum fun p _ => ?_
      by_cases h : sinP p k = 0
      · rw [offPlane,ite_eq_left h,zero_pow (by decide : 2 ≠ 0),zero_mul]
        have := content_nn U p
        positivity
      rw [offPlane,ite_eq_right h]
      exact mul_le_mul_of_nonneg_left (ribbon_gap U p (slope_gap hx hx' h)) (sq_nonneg _)
    _ ≤ (volume L)⁻¹^2 * ((L+4:ℝ)^2 * (infraredPrice t T μ * volume L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sector_infrared ht hT μ hq k a) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by rw [volume_eq]; field_simp


theorem outside_small (ht : 0 < t) (hT : 0 < T) (μ : ℝ) (hx : 0 < x) (hx' : x ≤ 1)
    (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ q, admissible (Site L) q → ∀ k : Axis,
      colourTest (L:=L) t T μ q k (phaseStep x L) (offPlane k) ≤ ε*√(volume L) := by
  let C := slabCost (sizeRate t T μ)
  obtain ⟨y,hy'⟩ := exists_gt ((|C|+1)/ε)
  have hy : 0 < y := lt_trans (by positivity) hy'
  have hc : 1+C ≤ y*ε := by linarith [(div_lt_iff₀ hε).mp hy',le_abs_self C]
  have he : Tendsto (fun L : ℕ => y^2*infraredPrice t T μ / (L+4:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop)
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one)] with L hL
  intro q hq k
  have hp := volume_pos L
  have hv := Real.sqrt_pos.mpr hp
  have hi := colour_test_bound (div_pos ht hT).le μ hq k (phaseStep x L)
    (y*√(volume L)) (offPlane k)
  simp only [rising_zero] at hi
  apply le_of_mul_le_mul_left _ (mul_pos hy hv)
  refine hi.trans ((add_le_add (mul_le_mul_of_nonneg_left (outside_budget ht hT μ hq k hx hx')
    (sq_nonneg _)) le_rfl).trans ?_)
  rw [mul_pow,Real.sq_sqrt hp.le,mul_mul_mul_comm y (√(volume L)) ε,
    ← pow_two (√(volume L)),Real.sq_sqrt hp.le]
  have hh : y^2*(infraredPrice t T μ / (L+4:ℝ)) < 1 := by rw [← mul_div_assoc]; exact hL
  change _ + C * volume L ≤ _
  linarith only [mul_le_mul_of_nonneg_right (add_le_add hh.le (le_refl C) |>.trans hc) hp.le]

theorem ThermalSeq.mixed {Q : ℕ → Option ℕ} (hs : ThermalSeq t T μ Q (hotState t T ν))
    (hT : 0 < T) (ht : T ≤ t) (hb : 0 < condensate (hotState t T ν)) :
    ∃ x ε : ℝ, 0 < x ∧ 0 < ε ∧ ∀ᶠ L : ℕ in atTop, ∀ k : Axis,
      colourTest (L:=L) t T μ (Q L) k (phaseStep x L) (fun _ => (volume L)⁻¹)
        ≤ -(ε*√(volume L)) := by
  let m := condensate (hotState t T ν)/8
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨x,hx,hx',hh⟩ := hs.pole hT ht hm (by unfold m; linarith)
  let ε := spanTime (sizeRate t T μ)*((t/T)*x*(m^2/2))
  have hp := hT.trans_le ht
  have he : 0 < ε := mul_pos (span_pos (size_min _ _ _)) (by positivity)
  refine ⟨x,ε,hx,he,?_⟩
  filter_upwards [hh,outside_small hp hT μ hx hx' he] with L h₁ h₂
  intro k
  have hi := h₂ (Q L) (hs.1 L) k
  have hj := plane_floor hp hT μ (Q L) k hx hx' (h₁ k)
  unfold ε at hi ⊢
  linarith only [hi,hj,plane_split t T μ L (Q L) k (phaseStep x L)]

end CubicXY.Heat
