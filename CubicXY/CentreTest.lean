module

public import CubicXY.CentreGram

/-! Linear tests of the current at the middle of the strip. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

theorem wave_test (u v : Wave X) (c : ℝ) :
    2*c*(br u v).re ≤ c^2*mass u + mass v := by
  have h := mass_nonneg ((c:ℂ) • u - v)
  rw [← Complex.ofReal_re (mass _),← br_self,sub_br,br_sub,br_sub,smul_br,
    smul_br,br_smul,br_smul,br_self,br_self,Complex.conj_ofReal,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,real_mul_re,real_mul_re,real_mul_re,
    real_mul_re,Complex.ofReal_re,Complex.ofReal_re,br_re_flip v u] at h
  linarith

def centreMap (v : Site L → Wave (Site L × Bool)) (D : Two L) : Two L →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun A => centreMean fun z => (br (D *ᵥ v z) (A *ᵥ v z)).re
    map_add' := by
      intro A B
      simp only [Matrix.add_mulVec,br_add,Complex.add_re,centre_add]
    map_smul' := by
      intro c A
      simp only [RingHom.id_apply,← Complex.coe_smul c A,Matrix.smul_mulVec,br_smul,
        real_mul_re,centre_scale,smul_eq_mul]
  } : Two L →ₗ[ℝ] ℝ)

section
variable {H U : Op (Site L)}

def overlapAt (H U : Op (Site L)) (p : Site L) (s : ℝ) :=
  hsPair (rising H U p 0) (rising H U p s)

def overlapEven (H U : Op (Site L)) (p : Site L) (s : ℝ) :=
  overlapAt H U p s + overlapAt H U p (-s)

def mixedTest (H U : Op (Site L)) (f g : Site L → ℝ) (e : ℝ) :=
  centreMean fun z =>
    (br (weightedLinks f *ᵥ bend (inversion z) U)
      (integrated (lift2 H) (weightedLinks g) (-e) e *ᵥ bend (inversion z) U)).re

theorem test_integral (hh : H.IsHermitian) (hu : U.IsHermitian)
    (hc : Commute (numOp _) H) (hd : Commute (numOp _) U)
    (hm : ∀ z, reverseOp (inversion z) H = H) (f g : Site L → ℝ) (e : ℝ) :
    mixedTest H U f g e =
      ∫ s in -e..e, ∑ p, f p * g p * overlapEven H U p s := by
  let M := centreMap (fun z => bend (inversion z) U) (weightedLinks f)
  let F s := evolve (lift2 H) s (weightedLinks g)
  let G s := ∑ p, f p * g p * overlapAt H U p s
  have hF : Continuous F := by unfold F; fun_prop
  have he (s) : M (F s) = 2*G s := by
    simpa only [ray,evolve_zero] using! centre_gram hh hu hc hd hm f g 0 s
  have hG : Continuous G := by
    have hj : G = fun s => (M (F s))/2 := by funext s; rw [he]; ring
    rw [hj]
    fun_prop
  change M (∫ s in -e..e, F s) = _
  rw [← M.intervalIntegral_comp_comm (hF.intervalIntegrable _ _)]
  simp only [he,overlapEven,mul_add,sum_add_distrib]
  change (∫ s in -e..e, 2*G s) = ∫ s in -e..e, G s + G (-s)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hG.intervalIntegrable _ _)
      ((show Continuous (fun s => G (-s)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg,neg_neg,two_mul]

theorem ray_square (hh : H.IsHermitian) (hu : U.IsHermitian)
    (hc : Commute (numOp _) H) (hd : Commute (numOp _) U)
    (hm : ∀ z, reverseOp (inversion z) H = H) (f : Site L → ℝ) :
    centreMean (fun z => mass (weightedLinks f *ᵥ bend (inversion z) U)) =
      2 * ∑ p, f p ^ 2 * hsSq (rising H U p 0) := by
  simpa only [br_self,Complex.ofReal_re,ray,evolve_zero,pow_two,hsSq] using!
    centre_gram hh hu hc hd hm f f 0 0

end

def colourTest (t T μ : ℝ) (q : Option ℕ) (k : Axis) (a : ℝ) (f : Site L → ℝ) :=
  mixedTest (twisted t T μ L k a) (plate t T μ L q k a) f (flowWeight t T k a)
    (spanTime (sizeRate t T μ))

theorem colour_repr (t T μ : ℝ) (q : Option ℕ) (k : Axis) (a : ℝ) (f : Site L → ℝ) :
    colourTest t T μ q k a f =
      centreMean (fun z : Site L => (br (weightedLinks f *ᵥ windowWave t T μ q k z a)
        (windowB t T μ L k a *ᵥ windowWave t T μ q k z a)).re) := by
  simp only [colourTest,mixedTest,window_bend,windowB,current_weight]

theorem colour_integral (t T μ : ℝ) (q : Option ℕ) (k : Axis) (a : ℝ) (f : Site L → ℝ) :
    let e := spanTime (sizeRate t T μ)
    colourTest t T μ q k a f =
      ∫ s in -e..e, ∑ p, f p * flowWeight t T k a p *
        overlapEven (twisted t T μ L k a) (plate t T μ L q k a) p s := by
  obtain ⟨S⟩ := levels_twisted t T μ L k a
  exact test_integral S.selfadjoint (S.half_herm _ _) S.num_move (S.half_number _ _)
    (fun z => mirror_twisted z _ _ _ _ _) _ _ _

theorem colour_test_bound (h : 0 ≤ t/T) (μ : ℝ) (hq : admissible (Site L) q)
    (k : Axis) (a c : ℝ) (f : Site L → ℝ) :
    c*colourTest t T μ q k a f ≤
      c^2*(∑ p, f p ^ 2 * hsSq (rising (twisted t T μ L k a) (plate t T μ L q k a) p 0)) +
        slabCost (sizeRate t T μ) * volume L := by
  obtain ⟨S⟩ := levels_twisted t T μ L k a
  have hu := ray_square S.selfadjoint (S.half_herm q (rootFactor t T μ L q)) S.num_move
    (S.half_number _ _) (fun z => mirror_twisted z _ _ _ _ _) f
  let v := fun z : Site L => windowWave t T μ q k z a
  have hv (z) := (wave_test (weightedLinks f *ᵥ v z) (windowB t T μ L k a *ᵥ v z) c).trans
    (add_le_add le_rfl (window_bound h μ hq k z a))
  have hw := centre_mono hv
  rw [centre_scale,centre_add,centre_scale,centre_const] at hw
  rw [colour_repr]
  simp only [v,window_bend,plate,hu] at hw ⊢
  linarith

theorem colour_to_twist (hT : 0 < T) (ht : 0 ≤ t) (μ : ℝ) (hq : admissible (Site L) q)
    (k : Axis) (ha : 0 < a) (s : ℝ) :
    2*s*colourTest (L:=L) t T μ q k a (fun _ => (volume L)⁻¹) ≤
      s^2*(volume L * helicity L (hotFree t T μ L q k) / T * a^2) +
        slabCost (sizeRate t T μ) * volume L + 2*|s| * tagCost (sizeRate t T μ) := by
  have hh := centre_mono (fun z => signal_to_twist hT ht μ hq k z ha s)
  rw [centre_scale,centre_const] at hh
  rw [colour_repr,← mean_weight]
  exact hh

end CubicXY.Heat
