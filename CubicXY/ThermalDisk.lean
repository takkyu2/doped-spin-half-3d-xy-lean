module

public import CubicXY.TraceTangent
public import CubicXY.Tag

/-! Peierls phases in a nonnegative heat kernel. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

omit [Fintype X] in
theorem under_sum {ι : Type} (S : Finset ι) (F G : ι → Op X)
    (h : ∀ i ∈ S, Under (F i) (G i)) : Under (∑ i ∈ S, F i) (∑ i ∈ S, G i) := by
  refine ⟨sum_pos_entries fun i hi => (h i hi).1,fun i j => ?_⟩
  rw [Matrix.sum_apply,Matrix.sum_apply,Complex.re_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun k hk => (h k hk).2 _ _)

theorem Under.heat (h : Under A B) : Under (NormedSpace.exp A) (NormedSpace.exp B) := by
  have ha := flow_series A 1
  have hb := flow_series B 1
  simp only [flow,one_smul] at ha hb
  refine ⟨closed_pos.mem_of_tendsto hb (.of_forall fun S => sum_pos_entries
    fun n _ => scale_pos (by positivity) (h.pow n).1),fun i j => ?_⟩
  have he (S : Finset ℕ) := under_sum S _ _ fun n _ =>
    (h.pow n).scale (show 0 ≤ (n.factorial:ℝ)⁻¹ by positivity)
  have hc : Continuous (fun P : Op X => P i j) := by fun_prop
  exact le_of_tendsto_of_tendsto' (hc.continuousAt.tendsto.comp ha).norm
    (Complex.continuous_re.continuousAt.tendsto.comp (hc.continuousAt.tendsto.comp hb)) (fun S => (he S).2 i j)

omit [Fintype X] in
theorem Under.adj (h : Under A B) : Under Aᴴ Bᴴ := by
  refine ⟨h.1.adj,fun i j => ?_⟩
  simpa only [Matrix.conjTranspose_apply,Complex.star_def,Complex.norm_conj,
    Complex.conj_re] using h.2 j i

omit [Fintype X] in
theorem Under.scaleC (h : Under A B) (ha : 0 ≤ a) :
    Under ((a:ℂ) • A) ((a:ℂ) • B) := by
  simpa only [Complex.coe_smul] using h.scale ha

omit [Fintype X] in
theorem spin_under (h : EntryPos A) (x : ℝ) :
    Under (((cos x:ℂ) + (sin x:ℂ)*Complex.I) • A) A := by
  refine ⟨h,fun i j => ?_⟩
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.ofReal_cos,Complex.ofReal_sin,
    ← Complex.exp_mul_I,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact (under_self h).2 i j

def waveBond (A : Op X) (x : ℝ) := (cos x:ℂ) • evenPart A + (sin x:ℂ) • oddPart A

omit [Fintype X] in
theorem wave_under (h : EntryPos A) (x : ℝ) : Under (waveBond A x) (evenPart A) := by
  have he := (spin_under h x).add (spin_under h x).adj
  unfold waveBond evenPart oddPart
  rw [Matrix.conjTranspose_smul,Complex.star_def,map_add,map_mul,Complex.conj_ofReal,
    Complex.conj_ofReal,Complex.conj_I,mul_neg] at he
  simp only [add_smul,smul_add,smul_sub,smul_smul,neg_smul] at he ⊢
  convert he using 1
  abel

theorem mask_pos (X : Type) [Fintype X] (q : Option ℕ) : EntryPos (mask X q) := by
  cases q with
  | none => exact one_pos _
  | some n => intro i j; simp only [mask,diagonal_apply]; split_ifs <;> simp

theorem Under.restrict (h : Under A B) (hA : Commute (numOp X) A)
    (hB : Commute (numOp X) B) (a : ℝ) (q : Option ℕ) :
    Under (restricted (bias A a) q) (restricted (bias B a) q) := by
  have hd : EntryPos (diagonal (fun i : Config X => (exp (a*countBits i):ℂ))) := by
    intro i j
    rw [diagonal_apply]
    split
    · exact_mod_cast (exp_pos _).le
    · exact le_rfl
  rw [restricted,restricted,bias_exp hA,bias_exp hB]
  exact (under_self (mask_pos X q)).mul (h.heat.mul (under_self hd))

end CubicXY.Heat
