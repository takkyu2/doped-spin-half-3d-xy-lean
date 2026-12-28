module

public import CubicXY.FaceColour
public import CubicXY.GroundStiffness
public import CubicXY.FixedBEC

/-! Strict positivity of the periodic stiffness and the volume-first optical weight. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {Q : ℕ → Option ℕ} {x y ε D : ℝ}

theorem twist_from_mixed (hT : 0 < T) (ht : 0 ≤ t) (μ : ℝ) (hq : admissible (Site L) q)
    (k : Axis) (hx : 0 < x) (hy : 0 < y) (hc : slabCost (sizeRate t T μ)+2 ≤ 2*y*ε)
    (hv : (2*y*tagCost (sizeRate t T μ))^2 ≤ volume L)
    (hm : colourTest (L:=L) t T μ q k (phaseStep x L) (fun _ => (volume L)⁻¹)
        ≤ -(ε*√(volume L))) :
    1/(y^2*x^2/T) ≤ helicity L (hotFree t T μ L q k) := by
  let V := volume L
  let Y := helicity L (hotFree t T μ L q k)
  let C := slabCost (sizeRate t T μ)
  let G := tagCost (sizeRate t T μ)
  let f := colourTest (L:=L) t T μ q k (phaseStep x L) (fun _ => (volume L)⁻¹)
  have hp : 0 < V := volume_pos L
  have hs := Real.sq_sqrt hp.le
  have hh : 2*(-(y*√V))*f ≤
      (-(y*√V))^2*(V*Y/T*phaseStep x L^2)+C*V+2*|-(y*√V)| * G :=
    colour_to_twist hT ht μ hq k (phase_pos hx L) _
  have he : V*Y/T*phaseStep x L^2 = x^2*Y/T := by
    rw [show V*Y/T*phaseStep x L^2 = (V*phaseStep x L^2)*Y/T by ring,phase_sq]
  rw [he,neg_sq,mul_pow,hs,abs_neg,abs_of_pos (by positivity)] at hh
  have hi : 2*y*G ≤ √V := Real.le_sqrt_of_sq_le hv
  have hj : 2*y*√V*G ≤ V := by
    linarith only [hs,mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg V)]
  have hk : 2*y*ε*V ≤ 2*(-(y*√V))*f := by
    change f ≤ -(ε*√V) at hm
    have hu := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*y*√V by positivity)
    have he := congrArg (fun s => 2*y*ε*s) hs
    linarith only [hu,he]
  change C+2 ≤ 2*y*ε at hc
  have hb : V ≤ y^2*V*(x^2*Y/T) := by
    linarith only [hk,hh,hj,mul_le_mul_of_nonneg_right hc hp.le]
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one]
  exact hb.trans_eq (by unfold Y; ring)

theorem ThermalSeq.stiff_lower (hs : ThermalSeq t T μ Q (hotState t T ν))
    (hT : 0 < T) (ht : T ≤ t) (hb : 0 < condensate (hotState t T ν)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop, ∀ k : Axis,
      c ≤ helicity L (hotFree t T μ L (Q L) k) := by
  obtain ⟨x,ε,hx,hε,hh⟩ := hs.mixed hT ht hb
  let C := slabCost (sizeRate t T μ)
  obtain ⟨y,hy'⟩ := exists_gt ((|C|+2)/(2*ε))
  have hy : 0 < y := lt_trans (by positivity) hy'
  have hc : C+2 ≤ 2*y*ε := by
    linarith only [(div_lt_iff₀ (by positivity)).mp hy',le_abs_self C]
  refine ⟨1/(y^2*x^2/T),by positivity,?_⟩
  filter_upwards [hh,volume_atTop.eventually (eventually_ge_atTop
    ((2*y*tagCost (sizeRate t T μ))^2))] with L hm hv
  exact fun k => twist_from_mixed hT (hT.le.trans ht) μ (hs.1 L) k hx hy hc hv (hm k)

theorem ThermalSeq.rigid (hs : ThermalSeq t T μ Q (hotState t T ν))
    (hT : 0 < T) (ht : T ≤ t) (hb : 0 < condensate (hotState t T ν))
    (ho : HotOptical t T μ Q k D) :
    Stiffness (fun L => hotFree t T μ L (Q L) k) D := by
  obtain ⟨f,hf,hd⟩ := ho
  obtain ⟨c,hc,hl⟩ := hs.stiff_lower hT ht hb
  exact (squeeze_stiffness (fun L => hotFree t T μ L (Q L) k)
    (fun w L => hotKubo t T μ (Q L) k w L) f
    (fun L => (static_response hT (hT.le.trans ht) (hs.1 L) μ k).1) hf hd
    (fun _ hw L => kubo_static hT (hT.le.trans ht) hw (hs.1 L) μ k) hc
    (hl.mono fun _ h => h k)).1

theorem low_transport (hT : 0 < T) (ht : T ≤ t) (hb : 0 < condensate (hotState t T μ)) :
    ∃ D, 0 < D ∧ D ≤ 2*t*G (hotState t T μ) ∧
      (∀ k, HotOptical t T μ (fun _ => none) k D ∧
        Stiffness (fun L => hotFree t T μ L none k) D) ∧
      ∀ N, DensitySeq N (hotFilling t T μ) → ∀ k,
        HotOptical t T 0 (fun L => some (N L)) k D ∧
        Stiffness (fun L => hotFree t T 0 L (some (N L)) k) D := by
  obtain ⟨D,_,hu,hf,hn⟩ := optical hT ht μ
  have hg (k : Axis) := (full_seq hT ht μ).rigid hT ht hb (hf k)
  have hh := (hg 0).2
  exact ⟨D,hh.1.trans_le (hh.2.1.trans hh.2.2),hu,fun k => ⟨hf k,hg k⟩,fun N h k =>
    ⟨hn N h k,(fixed_seq hT ht h).rigid hT ht hb (hn N h k)⟩⟩

end CubicXY.Heat
