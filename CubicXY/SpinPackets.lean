module

public import CubicXY.Radius

/-! Uniform estimates for the microscopic hopping, current and single-mode fields. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

variable {F : Chart L X} {w : Site L → ℝ} {m : ℕ}

theorem Packet.realScale (h : Packet F w n a A) (c : ℝ) :
    Packet F w n (|c| * a) (c • A) := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,Complex.coe_smul] using h.scale (c:ℂ)

theorem Packet.even (h : Packet F w n a A) : Packet F w n (a+a) (evenPart A) :=
  h.add h.adj

theorem Packet.odd (h : Packet F w n a A) : Packet F w n (a+a) (oddPart A) := by
  simpa [oddPart] using (h.sub h.adj).scale Complex.I

theorem Packet.layered {A : Op (Site L)} (h : Packet (plane L) w n a A) (b : Bool) :
    Packet (duplexPlane L) w n a (extendOp (layer (Site L) b) A) := by
  induction h with
  | zero => rw [extend_zero]; exact .zero
  | @seed a g v ha hg hv =>
    have he : extendOp (layer (Site L) b) ((plane L).orbit g v) =
        (duplexPlane L).orbit g (relabel (layer (Site L) b) v) := by
      simp only [Chart.orbit,extend_sum,extend_smul,extend_word,relabel_comp]
      rfl
    rw [he]
    exact .seed ha hg (by simpa [relabel] using hv)
  | add _ _ ih jh => rw [extend_add]; exact ih.add jh
  | inc _ k ih => exact ih.inc k

theorem Packet.double {A : Op (Site L)} (h : Packet (plane L) w n a A) :
    Packet (duplexPlane L) w n (2*a) (lift2 A) := by
  rw [two_mul,lift2,Fintype.sum_bool]
  exact (h.layered _).add (h.layered _)

theorem packet_mode (p : Site L) :
    Packet (plane L) 1 1 (√(volume L))⁻¹ (bMode p) := by
  have he : bMode p = (plane L).orbit (coeffP p) [(0,false)] := by
    simp [plane,Chart.orbit,bMode,transform]
  rw [he]
  exact .seed (by positivity) (fun x => by
    simp only [coeffP,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),norm_tone,Pi.one_apply,le_refl]) (by simp)

def deltaSite (x y : Site L) : ℝ := if x = y then 1 else 0

theorem packet_site (x : Site L) (b : Bool) :
    Packet (plane L) (deltaSite x) 1 1 (ladder x b) := by
  have he : ladder x b = (plane L).orbit (fun y => (deltaSite x y:ℂ)) [(0,b)] := by
    simp [Chart.orbit,plane,deltaSite,ite_smul]
  rw [he]
  exact .seed (by norm_num) (fun y => by simp [deltaSite]; split <;> simp) (by simp)

theorem packet_hopping (L : ℕ) (k : Axis) :
    Packet (plane L) 1 2 1 (directed L k) := by
  have he : directed L k = (plane L).orbit 1 [(0,true),(project L (step k),false)] := by
    simp [Chart.orbit,plane,directed,bond,hop]
  rw [he]
  exact .seed zero_le_one (by simp) (by simp)

theorem packet_number (L : ℕ) :
    Packet (plane L) 1 2 1 (numOp (Site L)) := by
  have he : numOp (Site L) = (plane L).orbit 1 [(0,true),(0,false)] := by
    simp [Chart.orbit,plane,numOp,hop]
  rw [he]
  exact .seed zero_le_one (by simp) (by simp)

theorem packet_swap (u : Site L) :
    Packet (duplexPlane L) 1 2 2 (∑ x, crossover x (x+u)) := by
  have he (b : Bool) : (∑ x, hop (x,b) (x+u,!b)) =
      (duplexPlane L).orbit 1 [((0,b),true),((u,!b),false)] := by
    simp [Chart.orbit,duplexPlane,hop]
  simp only [crossover,Fintype.sum_bool,sum_add_distrib]
  rw [he,he,show (2:ℝ) = 1+1 by norm_num]
  exact (Packet.seed zero_le_one (by simp) (by simp)).add (.seed zero_le_one (by simp) (by simp))

def tagMean (L : ℕ) := (volume L)⁻¹ • ∑ x : Site L, crossover x x

theorem packet_tag (L : ℕ) : Packet (duplexPlane L) 1 2 ((volume L)⁻¹*2) (tagMean L) := by
  simpa only [add_zero,tagMean,abs_of_pos (inv_pos.mpr (volume_pos L))] using
    (packet_swap (0 : Site L)).realScale (volume L)⁻¹

theorem axis_generator (t T μ : ℝ) (L : ℕ) :
    gen t T μ L = (t/T) • (∑ i, evenPart (directed L i)) + (μ/T) • numOp (Site L) := by
  rw [gen,hamiltonian_directed,smul_sub,smul_smul,smul_smul,← Complex.coe_smul (t/T),
    ← Complex.coe_smul (μ/T),Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_inv]
  rw [show -(↑T)⁻¹ * -(t:ℂ) = (t:ℂ)/↑T by ring,
    show -(↑T)⁻¹ * (μ:ℂ) = -((μ:ℂ)/↑T) by ring,neg_smul,sub_neg_eq_add]
  rfl

theorem axial_stress (t T : ℝ) (L : ℕ) (k : Axis) :
    T⁻¹ • stress t L k = (t/T) • evenPart (directed L k) := by
  rw [thermo_stress,← Finset.smul_sum,Complex.coe_smul]
  simp only [directed,evenPart,conjTranspose_sum,sum_add_distrib]

theorem axial_current (t T : ℝ) (L : ℕ) (k : Axis) :
    T⁻¹ • current t L k = (t/T) • oddPart (directed L k) := by
  rw [thermo_current,← Finset.smul_sum,Complex.coe_smul]
  simp only [directed,oddPart,conjTranspose_sum,← Finset.smul_sum,sum_sub_distrib]

def sizeRate (t T μ : ℝ) := 64*(|t/T| + |μ/T| + 1)

theorem size_min (t T μ : ℝ) : 1 ≤ sizeRate t T μ := by
  unfold sizeRate
  linarith [abs_nonneg (t/T),abs_nonneg (μ/T)]

theorem packet_twist (t T μ : ℝ) (L : ℕ) (k : Axis) (a : ℝ) :
    Packet (plane L) 1 2 (sizeRate t T μ / 2) (twisted t T μ L k a) := by
  have hh := Packet.sum_const (s:=univ) fun i _ => (packet_hopping L i).even
  rw [twisted,arc,axis_generator,axial_current,axial_stress]
  refine (((hh.realScale (t/T)).add ((packet_number L).realScale (μ/T))).add
    (((packet_hopping L k).odd.realScale (t/T)).realScale (sin a))).add
      (((packet_hopping L k).even.realScale (t/T)).realScale (cos a - 1)) |>.inc ?_
  have hs := mul_le_mul_of_nonneg_right (abs_sin_le_one a) (abs_nonneg (t/T))
  have hc := mul_le_mul_of_nonneg_right (show |cos a-1| ≤ 2 by
    rw [abs_le]; constructor <;> linarith [neg_one_le_cos a,cos_le_one a]) (abs_nonneg (t/T))
  simp only [sizeRate,Axis,card_univ,Fintype.card_fin,Nat.cast_ofNat]
  linarith [abs_nonneg (t/T),abs_nonneg (μ/T)]

theorem packet_pair (t T μ : ℝ) (L : ℕ) (k : Axis) (a : ℝ) :
    Packet (duplexPlane L) 1 2 (sizeRate t T μ) (lift2 (twisted t T μ L k a)) := by
  rw [← show 2*(sizeRate t T μ/2) = sizeRate t T μ by ring]
  exact (packet_twist t T μ L k a).double

end CubicXY.Heat
