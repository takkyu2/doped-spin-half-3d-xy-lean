module

public import Mathlib
public import CubicXY.GroundClaims
public import CubicXY.OpticalResponse
public import CubicXY.CanonicalClaims
public import CubicXY.StaticProbe
public import CubicXY.GroundStiffness
public import CubicXY.ThermalPressure
public import CubicXY.TensorEntropy
public import CubicXY.HotSign
public import CubicXY.HeatDensity
public import CubicXY.LocalEquivalence
public import CubicXY.HotOptics
public import CubicXY.AuxThermal
public import CubicXY.GrandWidth
public import CubicXY.ThermalOrder
public import CubicXY.HotRigidity
public import CubicXY.Spatial

/-! Ground-state wrappers adapted from takkyu2/square-xy-bec-lean (Solution.lean). -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace CubicXY

/-- Polynomial decay of simple-cubic return fractions in squared form. -/
theorem walk_decay (n : ℕ) (hn : 2 ≤ n) :
    9 * (n:ℝ)^3 * walkMoment n ^ 2 < 1 :=
  Walk.decay n hn

/-- Uniform control of all truncated Green sums. -/
theorem walk_tail (N : ℕ) :
    (∑ n ∈ Finset.range N, walkMoment n) ≤ 27413/20736+3/10 ∧ Summable walkMoment :=
  ⟨Walk.plain_bound N, Walk.moment_summable⟩

/-- Exact harmonic moments on every side above the degree threshold. -/
theorem dispersion_returns (L d n : ℕ) (hd : 0 < d) (hL : 2*n*d < L+4) :
    (∑ p : Site L, (((ZMod.stdAddChar ((d:Coord L)*p.1)).re +
      (ZMod.stdAddChar ((d:Coord L)*p.2.1)).re +
      (ZMod.stdAddChar ((d:Coord L)*p.2.2)).re)/3)^(2*n)) / volume L = walkMoment n := by
  have he := Grid.harmonic_even hd hL
  rw [block_formula] at he
  exact he

/-- Scalar Young-type thermal duality bound (with weight w absorbed into B). -/
theorem thermal_dual (a B k w C θ f v : ℝ)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hk : 0 < k) (hw : 0 < w) (hC : 0 < C)
    (ht : 0 ≤ θ) (hf : 0 ≤ f) (hv : 0 ≤ v)
    (hc : (w*a^2)^2 ≤ C*a*w*B+4*θ^2*B^2) (hm : 4*f^3*C ≤ 27*k*v^2) :
    f*a ≤ k*B + v/Real.sqrt w + θ*f^2/(2*k*w) :=
  Test.dual ha hB hk hw hC ht hf hv hc hm

/-- Existence of periodic ground vectors and a thermodynamic cluster state. -/
theorem nonvacuity (t μ : ℝ) :
    (∀ L, ∃ ψ, Ground t μ L ψ) ∧ (∃ ω, Bulk t μ ω) :=
  ⟨exists_ground t μ, exists_bulk t μ⟩

/-- Variational pressure and its torus limit. -/
theorem thermodynamic (t μ : ℝ) :
    Tendsto (boxPressure t μ) atTop (𝓝 (pressure t μ)) ∧
    (∃ ω, Minimizes t μ ω) ∧
    (∀ ω, Minimizes t μ ω → densityEnergy t μ ω = -pressure t μ) :=
  ⟨box_pressure_limit t μ, ti_exists t μ, fun _ h => h.pressure⟩

/-- All periodic ground cluster states minimize the energy density. -/
theorem periodic (t μ : ℝ) (ht : 0 < t) (ω : State) (h : Bulk t μ ω) :
    Minimizes t μ ω :=
  bulk_minimizes ht h

/-- Exclusion of saturation inside the open band. -/
theorem interior (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t) :
    (∀ L ψ, Ground t μ L ψ →
      0 < rho (inBox L ψ) ∧ rho (inBox L ψ) < 1 ∧ 0 < minority (inBox L ψ)) ∧
    ∀ ω, Minimizes t μ ω → 0 < rho ω ∧ rho ω < 1 ∧ 0 < minority ω :=
  ⟨fun _ _ hg => Ground.density_interior hg ht hμ, fun _ h => interior_density ht hμ h⟩

/-- Agreement and uniform convergence on all neutral local words. -/
theorem neutral (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    ∀ w, charge w = 0 →
      (∀ η, Minimizes t μ η → ω w = η w) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ ψ, Ground t μ L ψ → dist (inBox L ψ w) (ω w) < ε :=
  fun w hw => ⟨fun η k => neutral_agreement ht hμ ω η h k w hw,
    box_neutral ht (neutral_agreement ht hμ) h w hw⟩

/-- Local Gibbs moments at zero temperature including fixed-box cooling first. -/
theorem cooling (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t) :
    ∃ ω : State, Minimizes t μ ω ∧ Symmetric ω ∧
      (∀ η, Minimizes t μ η → Symmetric η → η = ω) ∧
      Tendsto (fun p : ℝ × ℕ => gibbs t μ p.1 p.2) atTop (𝓝 ω) ∧
      ∃ g : ℕ → State, (∀ L, Tendsto (fun β => gibbs t μ β L) atTop (𝓝 (g L))) ∧
        Tendsto g atTop (𝓝 ω) := by
  let ha := neutral_agreement ht hμ
  obtain ⟨ω,h,hs,hg⟩ := ha.cool
  exact ⟨ω,h,hs,fun _ k ks => ha.unique k h ks hs,hg⟩

/-- Continuous equation of state at zero temperature and the band edges. -/
theorem smooth_pressure (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ 1 (pressure t) ∧
    (∀ μ ω, Minimizes t μ ω → HasDerivAt (pressure t) (rho ω) μ) ∧
    Continuous (filling t) ∧
    Tendsto (filling t) (𝓝[>] (-6 * t)) (𝓝 0) ∧
    Tendsto (filling t) (𝓝[<] (6 * t)) (𝓝 1) :=
  let h := unique_density ht
  ⟨h.smooth, fun _ _ hw => h.deriv_at hw, h.continuous, h.edges ht⟩

/-- Volume then frequency, uniformly over ground vectors, with a common value in all axes. -/
theorem optical_limit (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    (∀ a, corr ω 0 (step a) = (G ω : ℂ)) ∧ 0 < G ω ∧ G ω ≤ minority ω ∧
    ∃ D, (∀ a, ∀ E, Optical t μ a E ↔ E = D) ∧
      2*t*condensate ω^2/G ω ≤ D ∧ D ≤ 2*t*G ω := by
  obtain ⟨D,hd,hl,hu⟩ := h.optical ht hμ
  exact ⟨fun a => (h.real ht hμ _).symm.trans (congrArg Complex.ofReal (h.isotropic ht hμ a)),
    h.G_pos ht hμ,G_le_minority h.1,D,fun a E => by rw [(hd a).iff_eq E, (hd a).drude_eq],hl,hu⟩

/-- Strict ground equation of state, including every interior density. -/
theorem equation_of_state (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ 1 (pressure t) ∧
    (∀ μ ω, Minimizes t μ ω → HasDerivAt (pressure t) (rho ω) μ) ∧
    Continuous (filling t) ∧ StrictMonoOn (filling t) (band t) ∧
    Set.BijOn (filling t) (band t) (Set.Ioo 0 1) :=
  let h := unique_density ht
  ⟨h.smooth, fun _ _ hw => h.deriv_at hw, h.continuous,
    h.strict (separate_band ht), h.bij ht (separate_band ht)⟩

/-- Longitudinal magnetization follows the sign of the field. -/
theorem longitudinal_sign (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    filling t μ = rho ω ∧ (μ < 0 → rho ω < 1/2) ∧ (μ = 0 → rho ω = 1/2) ∧
      (0 < μ → 1/2 < rho ω) :=
  ⟨h.filling_eq ht,h.sign ht hμ⟩

/-- Ground-state BEC and pointwise transverse order, including all ground vectors at crossings. -/
theorem ground_order (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    0 < minority ω/300 ∧ minority ω/300 < condensate ω ∧
    (1-|μ|/(6*t))/1200 < condensate ω ∧
    Tendsto (corr ω 0) cofinite (𝓝 (condensate ω:ℂ)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∀ ψ, Ground t μ L ψ →
      |(∑ x, (ev ψ (hop 0 x)).re)/volume L - condensate ω| < ε :=
  ⟨div_pos (interior_density ht hμ h).2.2 (by norm_num),h.bec ht hμ,
    by linarith [h.xi_bound ht hμ,h.bec ht hμ],h.long_range ht hμ,h.order_uniform ht hμ⟩

/-- Strict optical lower bound with the specified order of limits. -/
theorem ground_drude (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    0 < 2*t*minority ω/300^2 ∧
    2*t*minority ω/300^2 < 2*t*condensate ω^2/G ω ∧
    ∃ D, (∀ a, ∀ E, Optical t μ a E ↔ E = D) ∧
      2*t*condensate ω^2/G ω ≤ D ∧ D ≤ 2*t*G ω :=
  ⟨(h.strict_D ht hμ).1,(h.strict_D ht hμ).2,(optical_limit t μ ht hμ ω h).2.2.2⟩

/-- Finite-volume supporting fields for all counts and no skipped crossings. -/
theorem ground_sectors (t : ℝ) (ht : 0 < t) (L : ℕ) :
    (∀ n, n ≤ Fintype.card (Site L) → (∃ ψ, Canonical t L n ψ) ∧
      ∃ μ, ∀ ψ, Canonical t L n ψ ↔ Fixed n ψ ∧ Ground t μ L ψ) ∧
    ∀ μ m n ψ φ, Ground t μ L ψ → Fixed m ψ →
      Ground t μ L φ → Fixed n φ → n ≤ m + 1 := by
  constructor
  · intro n hn
    obtain ⟨μ,hμ⟩ := field_for_count ht L n (by positivity) (by exact_mod_cast hn)
    exact ⟨canonical_exists ht L n hn,μ,fun ψ =>
      ⟨fun hc => ⟨hc.1,hc.ground hμ⟩,fun h => h.2.canonical h.1.count⟩⟩
  · intro μ m n ψ φ hg hp hf hq
    exact_mod_cast hg.count_gap ht hp.count hf hq.count

/-- Reality of the finite row sum at every field, including a supporting field. -/
theorem real_finite_order (t μ : ℝ) (ht : 0 < t) (L : ℕ)
    (ψ : Wave (Site L)) (h : Ground t μ L ψ) :
    (∑ x, ev ψ (hop 0 x)) / (volume L:ℂ) =
      (((∑ x, (ev ψ (hop 0 x)).re) / volume L : ℝ) : ℂ) :=
  UniformWave.row_sum (h.invariant ht)

/-- Every canonical sequence at zero temperature, with the same optical limit as at fixed field. -/
theorem canonical_ground (t ρ : ℝ) (ht : 0 < t) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1)
    (N : ℕ → ℕ) (hN : DensitySeq N ρ) :
    ∃ μ ω D, μ ∈ band t ∧ filling t μ = ρ ∧ Minimizes t μ ω ∧ Symmetric ω ∧ rho ω = ρ ∧
      (∀ w ε, 0 < ε → ∀ᶠ L in atTop, ∀ ψ, Canonical t L (N L) ψ →
        dist (inBox L ψ w) (ω w) < ε) ∧
      0 < min ρ (1-ρ)/300 ∧ min ρ (1-ρ)/300 < condensate ω ∧
      Tendsto (corr ω 0) cofinite (𝓝 (condensate ω:ℂ)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ ψ, Canonical t L (N L) ψ →
        |(∑ x, (ev ψ (hop 0 x)).re)/volume L - condensate ω| < ε) ∧
      0 < 2*t*min ρ (1-ρ)/300^2 ∧ 2*t*min ρ (1-ρ)/300^2 < D ∧
      2*t*condensate ω^2/G ω ≤ D ∧ D ≤ 2*t*G ω ∧
      ∀ a E, (Optical t μ a E ↔ E = D) ∧ (FixedOptical t N a E ↔ E = D) := by
  obtain ⟨μ,hμ,rfl⟩ := (unique_density ht).onto ht hρ
  obtain ⟨ω,h,hs⟩ := symmetric_exists t μ
  obtain ⟨D,hD,hl,hu⟩ := h.optical ht hμ
  have he : min (filling t μ) (1-filling t μ) = minority ω := by rw [h.filling_eq ht]; rfl
  rw [he]
  refine ⟨μ,ω,D,hμ,rfl,h,hs,(h.filling_eq ht).symm,hN.local ht hμ h hs,
    div_pos (interior_density ht hμ h).2.2 (by norm_num),h.bec ht hμ,h.long_range ht hμ,
    hN.order ht hμ h,(h.strict_D ht hμ).1,(h.strict_D ht hμ).2.trans_le hl,hl,hu,?_⟩
  intro a E
  have hc := (hD a).fixed ht hμ hN
  exact ⟨⟨fun e => e.unique (hD a),fun he => he.symm ▸ hD a⟩,
    ⟨fun e => e.unique hc ht hN.1,fun he => he.symm ▸ hc⟩⟩

/-- Ordinary finite-box twist derivatives in both ensembles and their optical upper bounds. -/
theorem finite_twist (t μ : ℝ) (ht : 0 < t) (L : ℕ) (k : Axis) :
    (TwistRegular L (groundFree t μ L none k) ∧
      ∃ ψ, Ground t μ L ψ ∧ (∃ n, Fixed n ψ) ∧
        0 ≤ helicity L (groundFree t μ L none k) ∧
        ∀ ν, 0 < ν → helicity L (groundFree t μ L none k) ≤ kubo t μ k ν L ψ) ∧
    ∀ n ψ, Canonical t L n ψ →
      TwistRegular L (groundFree t 0 L (some n) k) ∧
      0 ≤ helicity L (groundFree t 0 L (some n) k) ∧
      ∀ ν, 0 < ν → helicity L (groundFree t 0 L (some n) k) ≤ kubo t 0 k ν L ψ := by
  obtain ⟨v,w,h⟩ := full_probe ht μ L k
  obtain ⟨m,hm,_⟩ := h.count
  have hn : Fixed m.toNat v := by
    change HasCount m.toNat v
    rwa [Int.toNat_of_nonneg (hm.bounds h.ground.1).1]
  refine ⟨⟨h.regular,v,h.ground,⟨_,hn⟩,h.nonneg ht,fun _ hν => h.kubo hν⟩,?_⟩
  intro n ψ hψ
  obtain ⟨η,hη⟩ := field_for_count ht L n (by positivity) (hψ.1.count.bounds hψ.2.1).2
  obtain ⟨u,hu⟩ := (hψ.ground hη).static ht hψ.1 k 0
  refine ⟨hu.regular,hu.nonneg ht,?_⟩
  intro ν hν
  rw [← hψ.1.count.kubo_bare hψ.2.1 t η k hν]
  exact hu.kubo hν

/-- Periodic ground-state stiffness at fixed field, bounded above by the optical limit. -/
theorem ground_stiffness (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) (k : Axis) :
    Optical t μ k (drude t μ k) ∧ Stiffness (fun L => groundFree t μ L none k) (drude t μ k) ∧
    2*t*(condensate ω/6)^4 ≤ liminf (fun L => helicity L (groundFree t μ L none k)) atTop := by
  obtain ⟨D,hD,_⟩ := h.optical ht hμ
  rw [(hD k).drude_eq]
  exact ⟨hD k,(hD k).grand_stiff ht hμ h⟩

/-- Strictly positive periodic ground-state stiffness for every prescribed sequence, in all axes. -/
theorem canonical_stiffness (t ρ : ℝ) (ht : 0 < t) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1)
    (N : ℕ → ℕ) (hN : DensitySeq N ρ) :
    ∃ μ ω D, μ ∈ band t ∧ filling t μ = ρ ∧ Minimizes t μ ω ∧ rho ω = ρ ∧
      ∀ k, Optical t μ k D ∧ FixedOptical t N k D ∧
        Stiffness (fun L => groundFree t 0 L (some (N L)) k) D ∧
        2*t*(condensate ω/6)^4 ≤
          liminf (fun L => helicity L (groundFree t 0 L (some (N L)) k)) atTop := by
  obtain ⟨μ,hμ,rfl⟩ := (unique_density ht).onto ht hρ
  obtain ⟨ω,h⟩ := ti_exists t μ
  obtain ⟨D,hD,_⟩ := h.optical ht hμ
  exact ⟨μ,ω,D,hμ,rfl,h,(h.filling_eq ht).symm,fun k =>
    ⟨hD k,(hD k).fixed ht hμ hN,(hD k).canonical_stiff ht hμ h hN⟩⟩

/-- The periodic pressure at every fixed positive temperature and field, with uniform bounds from the ground pressure. -/
theorem thermal_pressure (t T μ : ℝ) (hT : 0 < T) :
    Tendsto (hotBox t T μ) atTop (𝓝 (hotPressure t T μ)) ∧
      pressure t μ ≤ hotPressure t T μ ∧ hotPressure t T μ ≤ pressure t μ + T * Real.log 2 := by
  obtain ⟨ω,hw⟩ := Heat.exists_eqm hT t μ
  obtain ⟨η,he⟩ := ti_exists t μ
  refine ⟨Heat.hot_limit hT t μ,?_,?_⟩
  · have hs := Heat.variational hT t μ he.1
    unfold Heat.score at hs
    linarith [he.pressure,mul_nonneg hT.le (Heat.s_nonneg he.1)]
  · rw [hw.pressure hT,Heat.score]
    linarith [he.pressure,he.2 _ hw.1,mul_le_mul_of_nonneg_left (Heat.s_bound hw.1) hT.le]

/-- At 0 < T ≤ t the thermal equation of state is continuous and strictly increasing onto (0,1), with the prescribed sign at every field. -/
theorem thermal_equation (t T : ℝ) (hT : 0 < T) (ht : T ≤ t) :
    ContDiff ℝ 1 (hotPressure t T) ∧ Continuous (hotFilling t T) ∧
    StrictMono (hotFilling t T) ∧ Set.BijOn (hotFilling t T) Set.univ (Set.Ioo (0:ℝ) 1) ∧
    Continuous (hotState t T) ∧ ∀ μ, Tendsto (gibbs t μ T⁻¹) atTop (𝓝 (hotState t T μ)) ∧
      TI (hotState t T μ) ∧ Symmetric (hotState t T μ) ∧
      HasDerivAt (hotPressure t T) (rho (hotState t T μ)) μ ∧
      (μ < 0 → rho (hotState t T μ) < 1/2) ∧ (μ = 0 → rho (hotState t T μ) = 1/2) ∧
      (0 < μ → 1/2 < rho (hotState t T μ)) :=
  ⟨Heat.smooth_pressure hT ht,Heat.filling_cont hT ht,Heat.increasing hT ht,
    Heat.filling_bij hT ht,Heat.state_cont hT ht,fun μ => ⟨Heat.periodic_limit hT ht μ,
      (Heat.hot_eqm hT ht μ).1,Heat.hot_sym hT ht μ,Heat.density_deriv hT ht μ,
      Heat.sign hT ht μ⟩⟩

/-- For each interior density at 0 < T ≤ t, every prescribed sequence of single number sectors converges locally and has the Legendre pressure. -/
theorem thermal_canonical (t T ρ : ℝ) (hT : 0 < T) (ht : T ≤ t)
    (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) :
    ∃ μ, hotFilling t T μ = ρ ∧ ∀ N, DensitySeq N ρ →
      Tendsto (fun L => fixedHeat t T L (N L)) atTop (𝓝 (hotState t T μ)) ∧
      Tendsto (fun L => T * Real.log (hotWeight t T 0 L (some (N L))).trace.re / volume L)
        atTop (𝓝 (hotPressure t T μ - μ * ρ)) := by
  obtain ⟨μ,_,rfl⟩ := Heat.filling_onto hT ht hρ
  exact ⟨μ,rfl,fun _ hn => ⟨Heat.prescribed_state hT ht hn,Heat.prescribed_pressure hT ht hn⟩⟩

/-- Exact derivatives in a bond phase and in total twist, with comparison to the current kernel for every positive frequency. -/
theorem thermal_twist (t T μ : ℝ) (L : ℕ) (q : Option ℕ) (k : Axis)
    (ht : 0 < t) (hT : 0 < T) (hq : ∀ n, q = some n → n ≤ Fintype.card (Site L)) :
    TwistRegular L (hotFree t T μ L q k) ∧ 0 ≤ helicity L (hotFree t T μ L q k) ∧
      ∀ ν, 0 < ν → helicity L (hotFree t T μ L q k) ≤ hotKubo t T μ q k ν L := by
  obtain ⟨hr,hy,_⟩ := Heat.static_response hT ht.le (q:=q) hq μ k
  exact ⟨hr,hy,fun _ hν => Heat.kubo_static hT ht.le hν hq μ k⟩

/-- A common iterated optical limit in the three directions, including every matching canonical sequence at 0 < T ≤ t. -/
theorem thermal_optics (t T μ : ℝ) (hT : 0 < T) (ht : T ≤ t) :
    ∃ D, 0 ≤ D ∧ D ≤ 2*t*G (hotState t T μ) ∧
      (∀ k, HotOptical t T μ (fun _ => none) k D) ∧
      ∀ N, DensitySeq N (hotFilling t T μ) →
        ∀ k, HotOptical t T 0 (fun L => some (N L)) k D :=
  Heat.optical hT ht μ

/-- The full thermal trace has a unique atom, strictly positive in the density-dependent range. -/
theorem thermal_order (t T μ : ℝ) (hT : 0 < T) (ht : T ≤ t) :
    Tendsto (corr (hotState t T μ) 0) cofinite (𝓝 (condensate (hotState t T μ):ℂ)) ∧
    Tendsto (fun L => hotRowMean L (gibbs t μ T⁻¹ L)) atTop
      (𝓝 (condensate (hotState t T μ):ℂ)) ∧
    (T/t ≤ minority (hotState t T μ)^2/1000 →
      0 < minority (hotState t T μ)/300 ∧
        minority (hotState t T μ)/300 < condensate (hotState t T μ)) := by
  refine ⟨Heat.long_range hT ht μ,Heat.grand_atom hT ht μ,fun hw => ?_⟩
  have hr := Heat.minority_pos hT ht μ
  exact ⟨by positivity,by linarith [Heat.bec hT ht hw]⟩

/-- An explicit positive low-temperature interval at each unsaturated field. -/
theorem thermal_field_order (t T μ : ℝ) (ht : 0 < t) (hT : 0 < T) (hμ : μ ∈ band t)
    (hw : T/t ≤ (1-|μ|/(6*t))^2/25000) :
    T ≤ t ∧ (1-|μ|/(6*t))/5 ≤ minority (hotState t T μ) ∧
    T/t ≤ minority (hotState t T μ)^2/1000 ∧
    0 < (1-|μ|/(6*t))/1200 ∧ (1-|μ|/(6*t))/1200 < condensate (hotState t T μ) := by
  obtain ⟨ha,hb,hc⟩ := Heat.width hT ht hμ hw
  exact ⟨ha,hb,hc,div_pos (Heat.xi_mem ht hμ).1 (by norm_num),by linarith [Heat.bec hT ha hc]⟩

/-- One complex thermal row limit and the same spatial limit for every sequence at the specified density. -/
theorem thermal_fixed_order (t T ρ : ℝ) (ht : 0 < t) (hT : 0 < T)
    (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hw : T/t ≤ (min ρ (1-ρ))^2/1000) :
    ∃ μ, hotFilling t T μ = ρ ∧
      0 < min ρ (1-ρ)/300 ∧ min ρ (1-ρ)/300 < condensate (hotState t T μ) ∧
      Tendsto (corr (hotState t T μ) 0) cofinite (𝓝 (condensate (hotState t T μ):ℂ)) ∧
      ∀ N, DensitySeq N ρ →
        Tendsto (fun L => fixedHeat t T L (N L)) atTop (𝓝 (hotState t T μ)) ∧
        Tendsto (fun L => hotRowMean L (fixedHeat t T L (N L))) atTop
          (𝓝 (condensate (hotState t T μ):ℂ)) :=
  Heat.fixed_low_order ht hT hρ hw

/-- Strict periodic stiffness at each unsaturated field and one positive Drude weight across axes and matching sectors. -/
theorem thermal_field_stiffness (t T μ : ℝ) (ht : 0 < t) (hT : 0 < T) (hμ : μ ∈ band t)
    (hw : T/t ≤ (1-|μ|/(6*t))^2/25000) :
    ∃ D, 0 < D ∧ D ≤ 2*t*G (hotState t T μ) ∧
      (∀ k, HotOptical t T μ (fun _ => none) k D ∧
        Stiffness (fun L => hotFree t T μ L none k) D) ∧
      ∀ N, DensitySeq N (hotFilling t T μ) → ∀ k,
        HotOptical t T 0 (fun L => some (N L)) k D ∧
        Stiffness (fun L => hotFree t T 0 L (some (N L)) k) D := by
  obtain ⟨ha,_,_,hb,hc⟩ := thermal_field_order t T μ ht hT hμ hw
  exact Heat.low_transport hT ha (hb.trans hc)

/-- Strict periodic stiffness and a common positive Drude weight for every prescribed single-sector sequence. -/
theorem thermal_fixed_stiffness (t T ρ : ℝ) (ht : 0 < t) (hT : 0 < T)
    (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hw : T/t ≤ (min ρ (1-ρ))^2/1000) :
    ∃ μ D, hotFilling t T μ = ρ ∧ 0 < D ∧ D ≤ 2*t*G (hotState t T μ) ∧
      (∀ k, HotOptical t T μ (fun _ => none) k D ∧
        Stiffness (fun L => hotFree t T μ L none k) D) ∧
      ∀ N, DensitySeq N ρ → ∀ k,
        HotOptical t T 0 (fun L => some (N L)) k D ∧
        Stiffness (fun L => hotFree t T 0 L (some (N L)) k) D := by
  obtain ⟨μ,he,hp,hb,_⟩ := thermal_fixed_order t T ρ ht hT hρ hw
  obtain ⟨D,hD,hu,hg,hc⟩ :=
    Heat.low_transport hT (Heat.temperature_le ht hρ hw) (hp.trans hb)
  rw [he] at hc
  exact ⟨μ,D,he,hD,hu,hg,hc⟩

/-- Distant pairs, off-diagonal minimum and uniqueness of the macroscopic mode at fixed field. -/
theorem ground_distances (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    ∀ ε : ℝ, 0 < ε → ∃ F : Finset Cell, ∀ᶠ L in atTop, ∀ ψ, Ground t μ L ψ →
      SpatialAt L (fun x y => ev ψ (hop x y)) (condensate ω) ε F :=
  fun _ hε => Heat.cold_spatial (u:=fun _ => μ) ht hμ h tendsto_const_nhds hε

/-- The same spatial conclusions along every prescribed number sequence at zero temperature. -/
theorem canonical_distances (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) (N : ℕ → ℕ) (hn : DensitySeq N (filling t μ)) :
    ∀ ε : ℝ, 0 < ε → ∃ F : Finset Cell, ∀ᶠ L in atTop, ∀ ψ, Canonical t L (N L) ψ →
      SpatialAt L (fun x y => ev ψ (hop x y)) (condensate ω) ε F := by
  obtain ⟨u,hu,hs⟩ := supporting_fields ht hμ hn
  intro ε hε
  obtain ⟨F,hF⟩ := Heat.cold_spatial ht hμ h hu hε
  refine ⟨F,?_⟩
  filter_upwards [hF] with L hL ψ hg
  exact hL ψ (hg.ground (hs L))

/-- Moving pairs, minimum and macroscopic mode in the full Gibbs trace. -/
theorem thermal_distances (t T μ : ℝ) (hT : 0 < T) (ht : T ≤ t) :
    ∀ ε : ℝ, 0 < ε → ∃ F : Finset Cell, ∀ᶠ L in atTop,
      SpatialAt L (hotMatrix L (gibbs t μ T⁻¹ L)) (condensate (hotState t T μ)) ε F := by
  intro ε hε
  simpa only [Heat.sequence,Heat.torus_full] using
    Heat.hot_spatial hT ht (Heat.full_seq hT ht μ) (Heat.full_value hT t μ) hε

/-- Moving pairs, minimum and macroscopic mode in each prescribed single sector. -/
theorem thermal_fixed_distances (t T μ : ℝ) (hT : 0 < T) (ht : T ≤ t)
    (N : ℕ → ℕ) (hn : DensitySeq N (hotFilling t T μ)) :
    ∀ ε : ℝ, 0 < ε → ∃ F : Finset Cell, ∀ᶠ L in atTop,
      SpatialAt L (hotMatrix L (fixedHeat t T L (N L))) (condensate (hotState t T μ)) ε F := by
  intro ε hε
  simpa only [Heat.sequence,Heat.torus_fixed] using
    Heat.hot_spatial hT ht (Heat.fixed_seq hT ht hn) (Heat.selected_value hT ht hn) hε

end CubicXY
