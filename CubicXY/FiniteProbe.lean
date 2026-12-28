module

public import CubicXY.ThermalLines
public import CubicXY.CurrentBounds

/-! Local current moments in a homogeneous thermal state. Adapted from CurrentBounds. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

namespace Interaction

variable {L : ℕ} {m : Table (Site L)}

def reading (m : Table (Site L)) : Dual L where
  toFun := moment m
  map_add' := moment_add m
  map_smul' := moment_smul m

theorem read_heat (h : Heat.Homogeneous m) (x : Site L) :
    readAt x (reading m) = Heat.periodic m := by
  funext w
  have hi := h.2 x (relabel (project L) w)
  rw [relabel_comp] at hi
  change moment m (atSite x w) = _
  rw [atSite,(show Rep m from ensemble_family h.1).word]
  exact hi

theorem probe_eqm (h : Heat.Homogeneous m) (c d : Weights) (n : ℕ) :
    probe c d n (Heat.periodic m) =
      (moment m (adOp (total d L) ((adOp (total c L))^[n] (total d L)))).re / (2*volume L) := by
  let F := (pull (reading m) (total d L)).comp (nested (total c L) n)
  have he (x : Site L) (i : Index) :
      F (atSite x (shape i)) = (layer c)^[n] (layer d (Heat.periodic m)) (shape i) := by
    rw [← read_heat h x,layer_eq,layer_iter]
    simp only [F,LinearMap.comp_apply,nested_apply]
  have hm : moment m (adOp (total d L) ((adOp (total c L))^[n] (total d L))) = F (total d L) := by
    simp only [F,LinearMap.comp_apply,nested_apply]
    rfl
  rw [hm]
  simp only [total,map_sum,map_smul,smul_eq_mul,he,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  unfold probe volume
  have hv : 0 < (Fintype.card (Site L):ℝ) := volume_pos L
  field_simp

end Interaction

namespace Heat

open Matrix Finset Interaction
open scoped Matrix.Norms.Operator

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ} {m : Table (Site L)}

def signal (ω : State) (k : Axis) := (corr ω 0 (step k)).re

theorem Homogeneous.bond_ev (h : Homogeneous m) (x : Site L) (k : Axis) :
    (moment m (bond L x k)).re = signal (periodic m) k := by
  rw [bond,← hop_word,(show Rep m from ensemble_family h.1).word]
  simpa [signal,corr,periodic] using congrArg Complex.re
    (h.2 x [(0,true),(project L (step k),false)])

theorem contact_eq (hq : admissible (Site L) q) (t T μ : ℝ) (k : Axis) :
    contact t T μ L q k / volume L = 2*t*signal (periodic (torusState t T μ L q)) k := by
  have hm := hom hq t T μ
  have hr : Rep (torusState t T μ L q) := ensemble_family hm.1
  rw [div_eq_iff (volume_pos L).ne']
  simp only [contact,stress,moment_smul,real_mul_re,moment_sum,moment_add,hr.adj,
    Complex.re_sum,Complex.add_re,Complex.conj_re,hm.bond_ev,Finset.sum_const,card_univ,
    nsmul_eq_mul,volume]
  ring

def localMoment (t : ℝ) (k : Axis) (n : ℕ) (ω : State) :=
   probe (Interaction.field t 0 0) (Interaction.flux t k) n ω

theorem local_eq (hT : 0 < T) (hq : admissible (Site L) q) (t μ : ℝ) (k : Axis)
    {n : ℕ} (hn : Odd n) :
    localMoment t k n (periodic (torusState t T μ L q)) =
    (levels t T μ L).average q T (current t L k) (fun x => x^n) / volume L := by
  rw [localMoment,probe_eqm (hom hq t T μ),field_total,flux_total,
    show fieldOp t 0 0 L = hamiltonian t 0 L by simp [fieldOp],
    (number_ad t 0 μ L k n).2,torusState,
    (levels t T μ L).nested_odd hq (physical_gen hT t μ L) (hamiltonian_hermitian t μ L)
      (current_hermitian _ _ _) hn,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem finite_probe (hT : 0 < T) (hq : admissible (Site L) q) (t μ : ℝ) (k : Axis) :
    ∃ l : Lines, (∀ n, Odd n → l.moment n = localMoment t k n (periodic (torusState t T μ L q))) ∧
      ∀ ν, 0 < ν → hotKubo t T μ q k ν L =
        2*t*signal (periodic (torusState t T μ L q)) k - 2*l.response ν := by
  obtain ⟨l,hl⟩ := (levels t T μ L).spectral hT hq (current_hermitian t L k)
    (number_current _ _ _) (volume_pos L)
  refine ⟨l,fun n hn => (hl (fun x => x^n) hn.neg_pow).trans (local_eq hT hq t μ k hn).symm,
    fun ν hν => ?_⟩
  rw [kubo_eq hT hν hq,sub_div,contact_eq hq,mul_div_assoc,Lines.response,
    hl _ (Levels.odd_kernel ν)]

end Heat

end CubicXY
