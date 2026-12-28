module

public import CubicXY.Events

/-! Uniform cost of a rim and commutation off its support. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY.Heat

open Matrix Finset
open scoped ComplexOrder

variable {X Y : Type} [Fintype X] [Fintype Y] {L k : ℕ}
  {f : X ↪ Cell} {j : X ↪ Site k} {z : Cell} {t T μ : ℝ} {r : Table Layers}

theorem conduct_ev {ψ : Wave (X × Bool)} (h : mass ψ = 1) (x y : X) :
    |(ev ψ (conduct x y)).re| ≤ 2 := by
  rw [← moment_pure,← layer_conduct,Fintype.sum_bool]
  have hb (b) : |pair (pull (layer X b) (physical (pureMoments ψ))) x y| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans
      (ensemble_bound (pull_ensemble (physical_ensemble (pure_ensemble h)) (layer X b)) _)
  exact (abs_add_le _ _).trans ((add_le_add (hb true) (hb false)).trans (by norm_num))

theorem event_bound {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (e : Event L)
    (ψ : Wave (Site L × Bool)) (h : mass ψ = 1) :
    (ev ψ (event a b e)).re ≤ 4*a + 4*|b| := by
  rcases e with ⟨x,_|d⟩
  · simp only [event,field,ev_add,ev_smul,ev_one,h,Complex.ofReal_one,mul_one,
      Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hb := mul_le_mul_of_nonneg_left (conduct_ev h x x) (abs_nonneg b)
    rw [← abs_mul] at hb
    linarith [(le_abs_self _).trans hb]
  · simp only [event,link,ev_smul,ev_add,ev_adjoint,Complex.add_re,Complex.conj_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hb := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (conduct_ev h x (x+project L (step d)))) ha
    linarith [abs_nonneg b]

theorem off_conduct (g : X ↪ Y) (M : Op (X × Bool))
    {x y : Y} (hx : x ∉ Set.range g) (hy : y ∉ Set.range g) :
    Commute (extendOp (both g) M) (conduct x y) := by
  have site (u : Y) (hu : u ∉ Set.range g) (A : Op Bool) :
      Commute (extendOp (both g) M) (onSite u A) :=
    disjoint_commute _ _ _ _ fun i _ h => hu ⟨i.1,congrArg Prod.fst h⟩
  simp only [conduct,pipeAt,show ∀ A, (onSite x A)ᴴ = onSite x Aᴴ from
    fun A => (extend_adj _ A).symm]
  exact ((site _ hx _).mul_right (site _ hy _)).add_right
    ((site _ hx _).mul_right (site _ hy _))

theorem off_event (g : X ↪ Site L) (a b : ℝ) (e : Event L)
    (he : e ∉ hits g) (M : Op (X × Bool)) :
    Commute (extendOp (both g) M) (event a b e) := by
  rw [hits_iff,not_or] at he
  rcases e with ⟨x,_|d⟩
  · exact ((off_conduct g M he.1 he.1).smul_right _).add_right
      ((Commute.one_right _).smul_right _)
  · simp only [event,link,conduct_adj]
    exact ((off_conduct g M he.1 he.2).add_right (off_conduct g M he.2 he.1)).smul_right _

theorem Buffer.build (h : Buffer f j z) (hs : Stationary layers r)
    (ht : 0 < t) (hT : 0 < T) (μ : ℝ) (L : ℕ) :
    ∃ K R, Placement (face r f) (folded (pairBox L r)) (core f (t/T)) (twice t T μ L)
      (8 * Fintype.card X * (4*(t/T) + 4*|μ/T|))
      (fun i : Tiles L k => both (j.trans (tile i))) K R := by
  have ha := (div_pos ht hT).le
  exact divide (folded_ensemble (pair_mem hs.1 L)) (twice_events t T μ L)
    (event_pos ha _) (event_herm _ _) (by positivity)
    (event_bound ha _) h.disjoint (fun _ => wire_hits f _) (apart_frames _)
    (fun i => h.local_state i hs) (fun i => h.core_image i _ _)
    (fun _ => off_event _ _ _) (fun _ => hits_card _)

end CubicXY.Heat
