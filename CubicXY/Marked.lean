module

public import CubicXY.Majorant

/-! Positive finite differences for prescribed boundary events. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset

variable {X : Type} [Fintype X] {A B C : Op X} {a b c : ℝ} {n : ℕ}

open scoped ComplexOrder

abbrev Inc (X : Type) := List (Op X)
abbrev Kernel (X : Type) := Op X → Op X

def delta (f : Kernel X) (B : Op X) : Kernel X := fun A => f (A+B) - f A

def chain (f : Kernel X) : Inc X → Kernel X
  | [] => f
  | B :: D => delta (chain f D) B

inductive PosPoly : Kernel X → Prop
  | atom : PosPoly id
  | const (A : Op X) (h : EntryPos A) : PosPoly (fun _ => A)
  | mul {f g : Kernel X} : PosPoly f → PosPoly g → PosPoly (fun A => f A * g A)
  | add {f g : Kernel X} : PosPoly f → PosPoly g → PosPoly (fun A => f A + g A)
  | scale {f : Kernel X} (a : ℝ) (h : 0 ≤ a) : PosPoly f → PosPoly (fun A => a • f A)

variable {f g : Kernel X} {D : Inc X}

theorem PosPoly.pos (h : PosPoly f) (ha : EntryPos A) : EntryPos (f A) := by
  induction h with
  | atom => exact ha
  | const B h => exact h
  | mul _ _ hi hj => exact hi.mul hj
  | add _ _ hi hj => exact hi.add hj
  | scale c hc _ hi => exact scale_pos hc hi

theorem PosPoly.shift (h : PosPoly f) (hb : EntryPos B) : PosPoly (fun A => f (A+B)) := by
  induction h with
  | atom => exact atom.add (const B hb)
  | const C h => exact const C h
  | mul _ _ hi hj => exact hi.mul hj
  | add _ _ hi hj => exact hi.add hj
  | scale c hc _ hi => exact scale c hc hi

theorem PosPoly.diff (h : PosPoly f) (hb : EntryPos B) : PosPoly (delta f B) := by
  induction h with
  | atom =>
    have he : delta (X := X) id B = fun _ => B := by funext A; simp [delta]
    rw [he]
    exact const B hb
  | const C h =>
    have he : delta (fun _ => C) B = fun _ => 0 := by funext A; simp [delta]
    rw [he]
    exact const _ (zero_pos _)
  | @mul f g hf hg hi hj =>
    have he : delta (fun A => f A * g A) B =
        fun A => delta f B A * g (A+B) + f A * delta g B A := by
      funext A
      simp only [delta,Matrix.sub_mul,Matrix.mul_sub]
      abel
    rw [he]
    exact (hi.mul (hg.shift hb)).add (hf.mul hj)
  | @add f g hf hg hi hj =>
    have he : delta (fun A => f A + g A) B =
        fun A => delta f B A + delta g B A := by
      funext A
      simp only [delta]
      abel
    rw [he]
    exact hi.add hj
  | @scale f c hc hf hi =>
    have he : delta (fun A => c • f A) B = fun A => c • delta f B A := by
      funext A; rw [delta,delta,smul_sub]
    rw [he]
    exact scale _ hc hi

def Positive (D : Inc X) := ∀ B ∈ D, EntryPos B

theorem chain_pos (hf : PosPoly f) (h : Positive D) : PosPoly (chain f D) := by
  induction D with
  | nil => exact hf
  | cons B D ih =>
    exact (ih fun _ h' => h _ (List.mem_cons_of_mem _ h')).diff (h B List.mem_cons_self)

theorem power_poly (ha : 0 ≤ a) (n : ℕ) : PosPoly (fun A : Op X => (a • A)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _ (one_pos _)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul (.scale a ha .atom)

omit [Fintype X] in
theorem chain_tendsto {ι : Type} {l : Filter ι} {F : ι → Kernel X}
    (h : ∀ A, Tendsto (fun i => F i A) l (𝓝 (f A))) (D : Inc X) (A : Op X) :
    Tendsto (fun i => chain (F i) D A) l (𝓝 (chain f D A)) := by
  induction D generalizing A with
  | nil => exact h A
  | cons B D ih => exact (ih (A+B)).sub (ih A)

def marked (a : ℝ) (D : Inc X) := chain (fun A => flow A a) D

theorem marked_pos (ha : 0 ≤ a) (h : Positive D) (hA : EntryPos A) :
    EntryPos (marked a D A) := by
  let F : Finset ℕ → Kernel X := fun u A =>
    ∑ i ∈ u, ((i.factorial:ℝ)⁻¹) • (a • A)^i
  have he (u) : PosPoly (F u) := by
    induction u using Finset.induction_on with
    | empty => simp only [F,sum_empty]; exact .const _ (zero_pos _)
    | @insert i u hi ih =>
      simp only [F,sum_insert hi]
      exact (PosPoly.scale _ (by positivity) (power_poly ha i)).add ih
  have ht : ∀ A : Op X, Tendsto (fun u => F u A) atTop (𝓝 (flow A a)) := fun A => flow_series _ _
  exact closed_pos.mem_of_tendsto (chain_tendsto ht D A)
    (.of_forall fun u => (chain_pos (he u) h).pos hA)

theorem marked_cons (B : Op X) (D : Inc X) (A : Op X) :
    marked a (B :: D) A = marked a D (A+B) - marked a D A := rfl

omit [Fintype X] in
theorem Positive.cons (h : Positive D) (hb : EntryPos B) : Positive (B::D) := by
  intro C hc
  rcases List.mem_cons.mp hc with rfl|he
  · exact hb
  · exact h _ he

omit [Fintype X] in
theorem nsmul_pos_entries (h : EntryPos A) (n : ℕ) : EntryPos (n • A) := by
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact scale_pos (by positivity) h

theorem boost (ha : 0 ≤ a) (hd : Positive D) (hk : EntryPos A) (hb : EntryPos B) (n : ℕ) :
    EntryPos (marked a D (A + n • B) - marked a D A - n • marked a (B::D) A) := by
  induction n generalizing A with
  | zero => simp; exact zero_pos _
  | succ n ih =>
    have hh := (ih (hk.add hb)).add
      (nsmul_pos_entries (marked_pos ha ((hd.cons hb).cons hb) hk) n)
    rw [marked_cons B (B::D) A,smul_sub] at hh
    rw [succ_nsmul,succ_nsmul,add_comm (n • B),← add_assoc]
    convert hh using 1
    rw [marked_cons B D A,marked_cons B D (A+B)]
    abel

theorem boost_bound (ha : 0 ≤ a) (hd : Positive D) (hk : EntryPos A)
    (hb : EntryPos B) {n : ℕ} (hn : 0 < n) :
    EntryPos ((n:ℝ)⁻¹ • marked a D (A + n • B) - marked a (B::D) A) := by
  have hh := (boost ha hd hk hb n).add (marked_pos ha hd hk)
  rw [show ∀ x y z : Op X, x - y - z + y = x - z from fun _ _ _ => by abel,
    ← Nat.cast_smul_eq_nsmul ℝ n (marked a (B::D) A)] at hh
  have hp := scale_pos (inv_pos.mpr (Nat.cast_pos.mpr hn : (0:ℝ) < n)).le hh
  rw [smul_sub,inv_smul_smul₀ (by positivity : (n:ℝ) ≠ 0)] at hp
  exact hp

end CubicXY.Heat
