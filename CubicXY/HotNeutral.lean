module

public import CubicXY.HotReality
public import CubicXY.Agreement

/-! All invariant thermal maximizers agree on the full neutral algebra. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset
open scoped ComplexOrder

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X ↪ Cell} {t T μ : ℝ}
  {ω η : State} {r : Table Layers} {a b : Row X}

theorem Paired.amp_peak (hr : Paired t T μ r) (hT : 0 < T) (w : ℂ) (f : X ↪ Cell)
    (a b : Row X) :
    ∃ p, Paired t T μ p ∧ ErgodicTable layers p ∧ weak r w f a b ≤ weak p w f a b := by
  let F (p : Table Layers) := weak p w f a b
  have hc : Continuous F := by
    unfold F weak localAmp panel face folded basisChange moment pull
    fun_prop
  have ha (p q u) (hm : Mid u p q) : F u = (F p + F q)/2 := by
    unfold F weak localAmp panel face folded basisChange moment pull
    unfold Mid at hm
    simp only [hm,← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib]
    simp
  obtain ⟨p,hp,he,hm⟩ := peak (compact_pair hT t μ) hr hc ha
  refine ⟨p,hp,⟨hp.1,?_⟩,he⟩
  intro u v hu hv hmid
  obtain ⟨hu',hv'⟩ := Paired.split hp hT hu hv hmid
  exact hm _ hu' _ hv' hmid

theorem Paired.even_nonneg (hr : Paired t T μ r) (hT : 0 < T) (ht : T ≤ t)
    (f : X ↪ Cell) (a b : Row X) (hn : totalN a = totalN b) (hp : parity a = parity b) :
    0 ≤ (localAmp r f a b).re := by
  obtain ⟨p,hp',her,he⟩ := hr.amp_peak hT (-1) f a b
  simpa [weak] using he.trans (hp'.nonpos hT ht her (by simp) (by simp) f
    ⟨hn,iff_of_true hp rfl⟩)

theorem Paired.real_all (hr : Paired t T μ r) (hT : 0 < T) (ht : T ≤ t)
    (f : X ↪ Cell) (hn : totalN a = totalN b) : conj (localAmp r f a b) = localAmp r f a b := by
  have hh (w : ℂ) (hw : w.re = 0) : weak r w f a b ≤ 0 := by
    obtain ⟨p,hp,her,he⟩ := hr.amp_peak hT w f a b
    have hl := congrArg Complex.im (hp.real hT ht her f hn)
    rw [Complex.conj_im] at hl
    refine he.trans ?_
    simp [weak,Complex.mul_re,hw,show (localAmp p f a b).im = 0 from by linarith]
  have h₁ := hh Complex.I rfl
  have h₂ := hh (-Complex.I) (by simp)
  simp [weak,Complex.mul_re] at h₁ h₂
  exact Complex.ext rfl (by rw [Complex.conj_im]; linarith)

def Twin (A B : Op X) := ∀ i j, conj (A i j) = B i j

theorem Twin.mul {A B C D : Op X} (h : Twin A B) (g : Twin C D) : Twin (A*C) (B*D) := by
  intro i j
  simp only [Matrix.mul_apply,map_sum,map_mul,h _,g _]

omit [Fintype X] in
theorem Twin.adj {A B : Op X} (h : Twin A B) : Twin Aᴴ Bᴴ := by
  intro i j
  simp only [Matrix.conjTranspose_apply,Complex.star_def]
  rw [h]

theorem twin_ladder (x : X) (b : Bool) :
    Twin (foldOp (ladder (x,false) b)) (foldOp (ladder (x,true) b)) := by
  have hd : Twin (foldOp (ladder (x,false) false)) (foldOp (ladder (x,true) false)) := by
    intro i j
    have he (a : Tile) : conj (pipeAt x a i j) = pipeAt x a i j := by
      rw [Complex.eq_coe_norm_of_nonneg (entry_pipe x a i j),Complex.conj_ofReal]
    simp only [fold_destroy,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,modeSign,
      Bool.false_eq_true,ite_false,ite_true,map_mul,map_add,he,rt_conj,Complex.conj_I]
  cases b
  · exact hd
  · simpa only [← fold_adj,ladder_adj,Bool.not_false] using hd.adj

theorem twin_word (w : Word X) : Twin (layerOp w false) (layerOp w true) := by
  induction w with
  | nil =>
    intro i j
    simp [layerOp,fold_one,Matrix.one_apply]
  | cons q w ih =>
    obtain ⟨x,b⟩ := q
    simp only [layerOp,relabel_cons,layer_apply,wordOp_cons,fold_mul]
    exact (twin_ladder x b).mul ih

theorem Paired.mirror (hr : Paired t T μ r) (hT : 0 < T) (ht : T ≤ t)
    (w : Word Cell) (hw : diff w = 0) : conj (marginal r false w) = marginal r true w := by
  obtain ⟨v,hv⟩ := local_word (F := sites w) (w := w) (Finset.Subset.refl _)
  have hd : diff v = 0 := by rw [← diff_relabel (inPatch (sites w)) v,hv]; exact hw
  rw [← hv,← layer_moment hr.1.1,← layer_moment hr.1.1,moment_panel,
    moment_panel _ (layerOp v true),map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hn : totalN i = totalN j
  · rw [map_mul,twin_word v,show conj (panel (face r _) i j) = panel (face r _) i j
      from hr.real_all hT ht _ hn]
  · rw [layer_number v hd _ _ _ hn,layer_number v hd _ _ _ hn,zero_mul,map_zero]

theorem mirror (hT : 0 < T) (ht : T ≤ t) (h : Equilibrium t T μ ω) (k : Equilibrium t T μ η)
    (w : Word Cell) (hw : diff w = 0) : conj (ω w) = η w := by
  simpa only [marginal,product_layer h.1.1.valid k.1.1.valid,ite_true,Bool.false_eq_true,ite_false]
    using (product_pair hT h k).mirror hT ht w hw

theorem agree (hT : 0 < T) (ht : T ≤ t) (h : Equilibrium t T μ ω) (k : Equilibrium t T μ η)
    (w : Word Cell) (hw : diff w = 0) : ω w = η w :=
  (mirror hT ht h h w hw).symm.trans (mirror hT ht h k w hw)

theorem same_density (hT : 0 < T) (ht : T ≤ t) (h : Equilibrium t T μ ω)
    (k : Equilibrium t T μ η) : rho ω = rho η :=
  congrArg Complex.re (agree hT ht h k [(0,true),(0,false)] rfl)

end CubicXY.Heat
