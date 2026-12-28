module

public import CubicXY.Block
public import CubicXY.AnalyticRoot

/-! Analytic continuation of a simple sector eigenvector. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

open scoped ContDiff

variable {X : Type} [Fintype X] {m : ℤ} {ψ v : Wave X} {A : ℝ → Op X}

def chargeEnergy (A : ℝ → Op X) (m : ℤ) (ψ : Wave X) (s : ℝ) (v : Wave X) :=
  br ψ (A s *ᵥ sector m v)

def residualEq (A : ℝ → Op X) (m : ℤ) (ψ : Wave X) (p : ℝ × Wave X) :=
  A p.1 *ᵥ sector m p.2 + (p.2 - sector m p.2) + (br ψ p.2 - 1) • ψ -
    chargeEnergy A m ψ p.1 p.2 • p.2

structure SimpleLevel (A : ℝ → Op X) (m : ℤ) (ψ : Wave X) : Prop where
  smooth : ∀ i j, ContDiff ℝ ⊤ (fun s => A s i j)
  self : ∀ s, (A s).IsHermitian
  conserves : ∀ s, Commute (numOp X) (A s)
  count : HasCount m ψ
  unit : mass ψ = 1
  zero : A 0 *ᵥ ψ = 0
  simple : ∀ v, HasCount m v → A 0 *ᵥ v = 0 → ∃ z : ℂ, v = z • ψ

namespace SimpleLevel

variable (h : SimpleLevel A m ψ)
include h

theorem regular : ContDiff ℝ ⊤ (residualEq A m ψ) := by
  have hs : ContDiff ℝ ⊤ (fun p : ℝ × Wave X => sector m p.2) := by
    apply contDiff_pi.mpr
    intro i
    by_cases he : countBits i = m <;> simp only [sector,he,ite_true,ite_false] <;> fun_prop
  have ht : ContDiff ℝ ⊤ (fun p : ℝ × Wave X => A p.1 *ᵥ sector m p.2) := by
    apply contDiff_pi.mpr
    intro i
    simp only [Matrix.mulVec,dotProduct]
    apply ContDiff.sum
    intro j _
    exact ((h.smooth i j).comp contDiff_fst).mul (contDiff_pi.mp hs j)
  have hb (u : ℝ × Wave X → Wave X) (hu : ContDiff ℝ ⊤ u) :
      ContDiff ℝ ⊤ (fun p => br ψ (u p)) := by
    unfold br
    apply ContDiff.sum
    intro i _
    exact contDiff_const.mul (contDiff_pi.mp hu i)
  exact ((ht.add (contDiff_snd.sub hs)).add (((hb _ contDiff_snd).sub contDiff_const).smul
    contDiff_const)).sub ((hb _ ht).smul contDiff_snd)

theorem charge_zero (v : Wave X) : chargeEnergy A m ψ 0 v = 0 := by
  have he := br_adj (A 0) ψ (sector m v)
  rw [(h.self 0).eq,h.zero,zero_br] at he
  exact he.symm

theorem section_eq (v : Wave X) :
    residualEq A m ψ (0,ψ + v) = A 0 *ᵥ sector m v + (v - sector m v) + br ψ v • ψ := by
  simp only [residualEq,h.charge_zero,sector_add,h.count.fixed,Matrix.mulVec_add,h.zero,
    zero_add,add_sub_add_left_eq_sub,br_add,br_self,h.unit,Complex.ofReal_one,zero_smul,sub_zero]
  rw [add_comm (1:ℂ),add_sub_cancel_right]

theorem section_base : residualEq A m ψ (0,ψ) = 0 := by
  simp [residualEq,h.charge_zero,h.count.fixed,h.zero,br_self,h.unit]

theorem section_linear (v : Wave X) (s : ℝ) :
    residualEq A m ψ (0,ψ + s • v) = s • residualEq A m ψ (0,ψ + v) := by
  rw [h.section_eq,h.section_eq,← Complex.coe_smul,← Complex.coe_smul,sector_smul,
    Matrix.mulVec_smul,br_smul,smul_add,smul_add,smul_sub,smul_smul]

theorem section_injective (v : Wave X) (he : residualEq A m ψ (0,ψ + v) = 0) : v = 0 := by
  rw [h.section_eq] at he
  have hb := congrArg (br ψ) he
  simp only [br_add,br_sub,h.count.br_sector,br_smul,br_self,h.unit,Complex.ofReal_one,
    mul_one,br_zero,sub_self,add_zero] at hb
  have hz : br ψ (A 0 *ᵥ sector m v) = 0 := h.charge_zero _
  rw [hz,zero_add] at hb
  rw [hb,zero_smul,add_zero] at he
  have hp := congrArg (sector m) he
  have hp' : A 0 *ᵥ sector m v = 0 := by
    rw [sector_add,sector_sub,((sector_count m v).act (h.conserves 0)).fixed,
      (sector_count m v).fixed,sub_self,add_zero] at hp
    exact hp.trans (by ext i; simp [sector])
  rw [hp',zero_add,sub_eq_zero] at he
  obtain ⟨z,hz'⟩ := h.simple _ (sector_count m v) hp'
  have hc := h.count.br_sector v
  rw [hz',br_smul,br_self,h.unit,Complex.ofReal_one,mul_one,hb] at hc
  rw [he,hz',hc,zero_smul]

theorem solution :
    ∃ u : ℝ → Wave X, u 0 = ψ ∧ ContDiffAt ℝ ⊤ u 0 ∧
      ∀ᶠ s in 𝓝 0, residualEq A m ψ (s,u s) = 0 := by
  apply regular_fiber h.regular.contDiffAt h.section_base _ h.section_injective
  intro v
  simp_rw [h.section_linear]
  simpa using (hasDerivAt_id' (0:ℝ)).smul_const (residualEq A m ψ (0,ψ + v))

theorem analytic_charge :
    ContDiff ℝ ⊤ (fun p : ℝ × Wave X => chargeEnergy A m ψ p.1 p.2) := by
  unfold chargeEnergy br
  apply ContDiff.sum
  intro i _
  apply contDiff_const.mul
  simp only [Matrix.mulVec,dotProduct]
  apply ContDiff.sum
  intro j _
  apply ((h.smooth i j).comp contDiff_fst).mul
  by_cases he : countBits j = m <;> simp only [sector,he,ite_true,ite_false] <;> fun_prop

theorem eigen {s : ℝ} (he : residualEq A m ψ (s,v) = 0) (hn : chargeEnergy A m ψ s v ≠ 1) :
    br ψ v = 1 ∧ HasCount m v ∧ A s *ᵥ v = chargeEnergy A m ψ s v • v := by
  let z := chargeEnergy A m ψ s v
  change A s *ᵥ sector m v + (v - sector m v) + (br ψ v - 1) • ψ - z • v = 0 at he
  have hb := congrArg (br ψ) he
  simp only [br_sub,br_add,h.count.br_sector,br_smul,br_self,h.unit,Complex.ofReal_one,
    mul_one,br_zero,sub_self,add_zero] at hb
  change z + (br ψ v - 1) - z * br ψ v = 0 at hb
  have h1 : br ψ v = 1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (z - 1) * (br ψ v - 1) = 0 by linear_combination -hb)).resolve_left
    exact sub_ne_zero.mpr hn
  rw [h1,sub_self,zero_smul,add_zero] at he
  have hp := congrArg (sector m) he
  have h0 : sector m (0:Wave X) = 0 := by funext i; simp [sector]
  rw [sector_sub,sector_add,sector_sub,sector_smul,
    ((sector_count m v).act (h.conserves s)).fixed,(sector_count m v).fixed,
    sub_self,add_zero,h0,sub_eq_zero] at hp
  rw [hp] at he
  have hv : sector m v = v := by
    apply sub_eq_zero.mp
    refine (smul_eq_zero.mp (show (z-1) • (sector m v - v) = 0 by
      rw [sub_smul,one_smul,smul_sub]
      exact (by convert he using 1; abel))).resolve_left (sub_ne_zero.mpr hn)
  exact ⟨h1,HasCount.of_fixed hv,by rw [hv] at hp; exact hp⟩

theorem continuation :
    ∃ (u : ℝ → Wave X) (e : ℝ → ℝ), u 0 = ψ ∧ e 0 = 0 ∧
      ContDiffAt ℝ ⊤ u 0 ∧ ContDiffAt ℝ ⊤ e 0 ∧
      ∀ᶠ s in 𝓝 0, br ψ (u s) = 1 ∧ HasCount m (u s) ∧
        A s *ᵥ u s = (e s:ℂ) • u s := by
  obtain ⟨u,hu,hc,he⟩ := h.solution
  let z (s : ℝ) := chargeEnergy A m ψ s (u s)
  have h0 : z 0 = 0 := h.charge_zero _
  have hz : ContDiffAt ℝ ⊤ z 0 := h.analytic_charge.contDiffAt.comp 0 (contDiffAt_id.prodMk hc)
  have hn : ∀ᶠ s in 𝓝 0, z s ≠ 1 :=
    hz.continuousAt.eventually_ne (by rw [h0]; exact zero_ne_one)
  refine ⟨u,fun s => (z s).re,hu,by simp [h0],hc,?_,?_⟩
  · exact Complex.reCLM.contDiff.contDiffAt.comp 0 hz
  filter_upwards [he,hn] with s hs hn
  obtain ⟨ha,hb,hd⟩ := h.eigen hs hn
  have hm : 0 < mass (u s) := by
    by_contra! hw
    have hu' : u s = 0 := by funext i; by_contra hi; exact (mass_pos_at hi).not_ge hw
    simp [hu'] at ha
  have hr := congrArg Complex.im (ev_real (h.self s) (u s))
  rw [← br_ev,hd,br_smul,br_self] at hr
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add] at hr
  have hi : (z s).im = 0 := (mul_eq_zero.mp hr).resolve_right hm.ne'
  have hreal : ((z s).re:ℂ) = z s := Complex.ext rfl (by rw [Complex.ofReal_im,hi])
  exact ⟨ha,hb,by rw [hreal]; exact hd⟩

end SimpleLevel

theorem Ground.simpleLevel {t μ : ℝ} {L : ℕ} {φ : Wave (Site L)} (hg : Ground t μ L φ)
    (ht : 0 < t) (hp : HasCount m φ) (k : Axis) :
    SimpleLevel (phaseGap t μ (energy t μ L φ) L k) m φ := by
  refine ⟨?_,phaseGap_hermitian _ _ _ _ _,number_phaseGap _ _ _ _ _,hp,hg.1,?_,?_⟩
  · intro i j
    simp only [phaseGap,phaseH,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact ((contDiff_const.add ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.sub Real.contDiff_cos)).mul contDiff_const)).sub
      ((Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).mul contDiff_const)).sub contDiff_const
  · rw [phaseGap_zero,← gap_zero_field]
    exact hg.toField.zero
  · intro v hv he
    rw [phaseGap_zero,shifted,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      sub_eq_zero] at he
    exact hg.simple ht hp he hv

end CubicXY
