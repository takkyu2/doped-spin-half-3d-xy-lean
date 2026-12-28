module

public import CubicXY.Peierls

/-! Near-optimal test matrices, including singular states. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Real Finset
open scoped ComplexOrder

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {m n : Table X} {H A B : Op X}

def functional (k : H.IsHermitian) (f : Config X → ℝ) :=
  resolve k fun i => (f i : ℂ)

theorem functional_herm (k : H.IsHermitian) (f : Config X → ℝ) :
    (functional k f).IsHermitian := by
  unfold IsHermitian functional resolve
  have he : star (fun i => (f i : ℂ)) = fun i => (f i : ℂ) := by funext i; simp
  simp [Matrix.mul_assoc,he]

theorem functional_mul (k : H.IsHermitian) (f g : Config X → ℝ) :
    functional k f * functional k g = functional k (fun i => f i * g i) := by
  simp only [functional,resolve_mul,Complex.ofReal_mul]

theorem functional_exp (k : H.IsHermitian) (f : Config X → ℝ) :
    NormedSpace.exp (functional k f) = functional k (fun i => Real.exp (f i)) := by
  let U : Op X := k.eigenvectorUnitary
  let d : Config X → ℂ := fun i => f i
  have hu : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv k.eigenvectorUnitary.property.1
  change NormedSpace.exp (U * diagonal d * Uᴴ) = U * diagonal _ * Uᴴ
  rw [← hu, Matrix.exp_conj _ _ (show IsUnit U from Unitary.isUnit_coe), Matrix.exp_diagonal]
  congr 3
  ext i
  simp only [Pi.coe_exp, d, Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]

theorem functional_part (k : H.IsHermitian) (f : Config X → ℝ) :
    part (functional k f) = ∑ i, Real.exp (f i) := by
  rw [part,functional_exp,functional,trace_resolve_one,Complex.re_sum]
  simp only [Complex.ofReal_re]

theorem functional_moment (k : (data m).IsHermitian) (f : Config X → ℝ) :
    (moment m (functional k f)).re = ∑ i, k.eigenvalues i * f i := by
  rw [moment_eq]
  conv_lhs => enter [1,1,1]; rw [← show functional k k.eigenvalues = data m from resolve_eq k]
  rw [functional_mul,functional,trace_resolve_one,Complex.re_sum]
  simp only [Complex.ofReal_re]

theorem near (h : m ∈ ensembles X) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Op X, A.IsHermitian ∧ Real.log (part A) ≤ entropy m + (moment m A).re + ε := by
  let k := (data_pos (ensemble_family h)).isHermitian
  let p := k.eigenvalues
  have hw : Mixture m p (mode k) := own_mixture h
  let d : ℝ := Fintype.card (Config X)
  have hd : 0 < d := by unfold d; positivity
  let δ := ε / d
  have hp (i) : 0 < p i + δ := add_pos_of_nonneg_of_pos (hw.2.1 i) (div_pos he hd)
  let f (i) := Real.log (p i + δ)
  refine ⟨functional k f,functional_herm _ _,?_⟩
  rw [functional_part,functional_moment,entropy_eq h]
  have hz : ∑ i, Real.exp (f i) = 1 + ε := by
    simp only [f,Real.exp_log (hp _),Finset.sum_add_distrib,hw.2.2.1,Finset.sum_const,
      card_univ,nsmul_eq_mul]
    change 1+d*(ε/d) = _
    field_simp
  rw [hz]
  have hb : 0 ≤ ent p + ∑ i, p i * f i := by
    rw [ent,← Finset.sum_add_distrib]
    refine sum_nonneg fun i _ => ?_
    rcases (hw.2.1 i).eq_or_lt with hi|hi
    · simp [← hi]
    have hlog := Real.log_le_log hi (show p i ≤ p i + δ from
      le_add_of_nonneg_right (div_pos he hd).le)
    unfold f negMulLog
    linarith [mul_le_mul_of_nonneg_left hlog hi.le]
  exact (Real.log_le_sub_one_of_pos (show 0 < 1+ε by positivity)).trans
    (show 1+ε-1 ≤ ent p + (∑ i, p i * f i) + ε by linarith)

theorem dual (h : m ∈ ensembles X) {c : ℝ}
    (hc : ∀ A : Op X, A.IsHermitian → c + (moment m A).re ≤ Real.log (part A)) :
    c ≤ entropy m := by
  by_contra! hh
  obtain ⟨A,ha,hb⟩ := near h (half_pos (sub_pos.mpr hh))
  linarith [hc A ha]

theorem Mixture.le {ψ : ι → Wave X} {p : ι → ℝ} (hm : Mixture m p ψ)
    (h : m ∈ ensembles X) : ent p ≤ entropy m :=
  dual h fun _ k => hm.upper k

theorem entropy_bound (h : m ∈ ensembles X) :
    entropy m ≤ (Fintype.card X : ℝ) * Real.log 2 := by
  have hi := upper h (show (0 : Op X).IsHermitian from isHermitian_zero)
  rw [part,NormedSpace.exp_zero,moment_eq,Matrix.mul_zero,trace_zero,Complex.zero_re,
    add_zero,trace_one,Complex.natCast_re,show Fintype.card (Config X) = 2 ^ Fintype.card X by simp [Config], Nat.cast_pow,Real.log_pow] at hi
  simpa using hi

theorem continuous_moment (A : Op X) : Continuous (fun m : Table X => moment m A) := by
  simp only [moment]
  fun_prop

end CubicXY.Heat
