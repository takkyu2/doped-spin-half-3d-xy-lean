module

public import CubicXY.Bending

/-! Inversion keeps the physical Peierls phase, including on odd periodic boxes. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset Real
open scoped ComplexOrder Matrix.Norms.Operator

variable {X : Type} [Fintype X] {H A B : Op X} {u v : Wave X} {a b c d : ℝ}

variable {t T μ ν : ℝ} {L n : ℕ} {k : Axis} {q : Option ℕ}

theorem reverse_mul (r : Equiv.Perm X) (A B : Op X) :
    reverseOp r (A * B) = reverseOp r B * reverseOp r A := by
  simp only [reverseOp,transpose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (transfer r)ᴴ,show (transfer r)ᴴ * transfer r = 1 from transfer_gate r,
    one_mul]

theorem reverse_add (r : Equiv.Perm X) (A B : Op X) :
    reverseOp r (A+B) = reverseOp r A + reverseOp r B := by
  simp only [reverseOp,transpose_add,add_mul,mul_add]

theorem reverse_sub (r : Equiv.Perm X) (A B : Op X) :
    reverseOp r (A-B) = reverseOp r A - reverseOp r B := by
  simp only [reverseOp,transpose_sub,sub_mul,mul_sub]

theorem reverse_sum {ι : Type} (r : Equiv.Perm X) (S : Finset ι) (f : ι → Op X) :
    reverseOp r (∑ i ∈ S, f i) = ∑ i ∈ S, reverseOp r (f i) := by
  simp only [reverseOp,transpose_sum,Finset.sum_mul,Finset.mul_sum]

theorem reverse_smul (r : Equiv.Perm X) (z : ℂ) (A : Op X) :
    reverseOp r (z • A) = z • reverseOp r A := by
  rw [reverseOp,transpose_smul,Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem reverse_adj (r : Equiv.Perm X) (A : Op X) :
    reverseOp r Aᴴ = (reverseOp r A)ᴴ := by
  simp only [reverseOp,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rfl

theorem reverse_ladder (r : Equiv.Perm X) (x : X) (b : Bool) :
    reverseOp r (ladder x b) = ladder (r x) (!b) := by
  have he : (ladder x b)ᵀ = (ladder x b)ᴴ := by
    ext i j : 1
    simp [ladder,conjTranspose_apply]
  have hw := (transfer_word r [(x,!b)]).eq
  simp only [wordOp_cons,wordOp_nil,mul_one,relabel_cons,relabel_nil] at hw
  rw [reverseOp,he,ladder_adj,hw,Matrix.mul_assoc,(transfer_gate _).rev,mul_one]

theorem reverse_hop (r : Equiv.Perm X) (x y : X) :
    reverseOp r (hop x y) = hop (r y) (r x) := by
  rw [hop,reverse_mul,reverse_ladder,reverse_ladder]
  rfl

def inversion (z : Site L) : Equiv.Perm (Site L) := Equiv.subLeft z

@[simp] theorem mirror_apply (z x : Site L) : inversion z x = z-x := rfl

theorem mirror_twice (z : Site L) : Function.Involutive (inversion z) := by
  intro x; simp

theorem mirror_bond (z x : Site L) (k : Axis) :
    reverseOp (inversion z) (bond L x k) = bond L (inversion (z - project L (step k)) x) k := by
  rw [bond,bond,reverse_hop,mirror_apply,mirror_apply,mirror_apply]
  congr 1 <;> abel

def directed (L : ℕ) (k : Axis) := ∑ x, bond L x k

theorem mirror_directed (z : Site L) (k : Axis) :
    reverseOp (inversion z) (directed L k) = directed L k := by
  simp only [directed,reverse_sum,mirror_bond]
  exact Equiv.sum_comp (inversion (z - project L (step k))) (fun x => bond L x k)

theorem mirror_number (z : Site L) :
    reverseOp (inversion z) (numOp (Site L)) = numOp (Site L) := by
  simp only [numOp,reverse_sum,reverse_hop]
  exact Equiv.sum_comp (inversion z) (fun x => hop x x)

theorem hamiltonian_directed (t μ : ℝ) (L : ℕ) :
    hamiltonian t μ L =
      (-(t:ℂ)) • (∑ i, (directed L i + (directed L i)ᴴ)) - (μ:ℂ) • numOp (Site L) := by
  rw [hamiltonian,Finset.sum_sub_distrib,← Finset.smul_sum,← Finset.smul_sum,sum_comm]
  simp only [numOp,directed,conjTranspose_sum,sum_add_distrib]

def twisted (t T μ : ℝ) (L : ℕ) (k : Axis) :=
  arc (gen t T μ L) (T⁻¹ • current t L k) (T⁻¹ • stress t L k)

@[simp] theorem twisted_zero (t T μ : ℝ) (L : ℕ) (k : Axis) :
    twisted t T μ L k 0 = gen t T μ L := arc_zero _ _ _

theorem mirror_twisted (z : Site L) (t T μ : ℝ) (k : Axis) (a : ℝ) :
    reverseOp (inversion z) (twisted t T μ L k a) = twisted t T μ L k a := by
  have hc : current t L k = (Complex.I * (t:ℂ)) • (directed L k - (directed L k)ᴴ) := by
    rw [current,Finset.sum_sub_distrib,directed,conjTranspose_sum]
  have hs : stress t L k = (t:ℂ) • (directed L k + (directed L k)ᴴ) := by
    rw [stress,Finset.sum_add_distrib,directed,conjTranspose_sum]
  rw [twisted,arc_eq,phaseH,hamiltonian_directed,hc,hs]
  simp only [reverse_smul,reverse_sum,reverse_adj,reverse_add,reverse_sub,
    mirror_number,mirror_directed]

theorem mirror_gen (z : Site L) (t T μ : ℝ) :
    reverseOp (inversion z) (gen t T μ L) = gen t T μ L := by
  simpa only [twisted_zero] using mirror_twisted z t T μ 0 0

theorem reflected_trace (z : Site L) (t T μ : ℝ) (q : Option ℕ) (k : Axis) (a : ℝ) :
    let w := flatten (boundary (inversion z) q)
    (∀ i, 0 ≤ w i) ∧
    ev w (foldOp (flow (lift2 (twisted t T μ L k a)) (1/2))) =
      (Z (twisted t T μ L k a) q : ℂ) ∧
    mass (flow (lift2 (twisted t T μ L k a)) (1/4) *ᵥ boundary (inversion z) q) =
      Z (twisted t T μ L k a) q := by
  obtain ⟨s⟩ := arc_levels t T μ L k a
  have he := mirror_twisted z t T μ k a
  refine ⟨boundary_nonneg _ (mirror_twice _) _,?_,strip_mass s _ he _⟩
  rw [flat_ev]
  exact strip_trace s _ he q

end CubicXY.Heat
