# Module Inventory

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Verification](Verification.md)

This inventory lists all **250 Lean 4 `module` files** (`38,313` physical
lines total; maximum `995` lines in `CubicXY/Paths.lean`). Every proof module
under `CubicXY/` is transitively imported by [`Solution.lean`](../Solution.lean)
(248 modules in the solution closure, zero unused modules, and no dependency
on [`Challenge.lean`](../Challenge.lean)).

## Top-level specification, entry point, and axiom audit (3 files, 1,524 lines)

| File | Lines | Role |
| --- | ---: | --- |
| [`Challenge.lean`](../Challenge.lean) | 903 | Independent Mathlib-only specification and 37 private statement slots. |
| [`Solution.lean`](../Solution.lean) | 402 | Public proof entry point discharging 36 comparison targets (re-exporting `CubicXY.six_returns`). |
| [`Axioms.lean`](../Axioms.lean) | 219 | Signature `#check` on all 37 targets and `#print axioms` on 177 declarations. |

## Public model specification modules (8 files, 445 lines)

| File | Lines | Role |
| --- | ---: | --- |
| [`CubicXY/Statement.lean`](../CubicXY/Statement.lean) | 205 | Core finite lattice, hard-core boson algebra, ground-state, and optical definitions. |
| [`CubicXY/SectorModel.lean`](../CubicXY/SectorModel.lean) | 37 | Canonical ensemble at zero temperature. |
| [`CubicXY/TwistModel.lean`](../CubicXY/TwistModel.lean) | 50 | Physical uniform bond phase and periodic twist response. |
| [`CubicXY/HeatModel.lean`](../CubicXY/HeatModel.lean) | 43 | Positive temperature, with an optional single number sector. |
| [`CubicXY/ThermalState.lean`](../CubicXY/ThermalState.lean) | 23 | Thermodynamic word state and derivative in the field. |
| [`CubicXY/ThermalKernel.lean`](../CubicXY/ThermalKernel.lean) | 35 | Positive-frequency commutator resolvent and the volume-first optical limit. |
| [`CubicXY/ThermalOrder.lean`](../CubicXY/ThermalOrder.lean) | 21 | The complex row sum of the one-body matrix on the torus. |
| [`CubicXY/DistanceModel.lean`](../CubicXY/DistanceModel.lean) | 31 | Finite-volume transverse correlations at moving pairs of sites. |

## Simple-cubic walks, trigonometric envelopes, and scalar thermal duality (18 files, 2,305 lines)

| File | Lines | Role |
| --- | ---: | --- |
| [`CubicXY/Convolution.lean`](../CubicXY/Convolution.lean) | 148 | Binomial convolution in two and three coordinates. |
| [`CubicXY/CharMoments.lean`](../CubicXY/CharMoments.lean) | 118 | Exact trigonometric moments at every sufficiently large side. |
| [`CubicXY/Return.lean`](../CubicXY/Return.lean) | 248 | Cubic lattice returns. A telescoping recurrence replaces the Gaussian estimate. |
| [`CubicXY/Series.lean`](../CubicXY/Series.lean) | 137 | Even coefficients of the two test functions, with certified series remainders. |
| [`CubicXY/Grid.lean`](../CubicXY/Grid.lean) | 124 | Averages on the torus, folded dispersion and even test polynomials. |
| [`CubicXY/Green.lean`](../CubicXY/Green.lean) | 168 | Finite geometric expansion with a uniform bound on each folded corner. |
| [`CubicXY/Envelope.lean`](../CubicXY/Envelope.lean) | 141 | A finite binomial upper envelope controlling the square-root singularity. |
| [`CubicXY/FoldSums.lean`](../CubicXY/FoldSums.lean) | 140 | Collecting the even coefficients for both folded square-root moments. |
| [`CubicXY/Signs.lean`](../CubicXY/Signs.lean) | 144 | Exact sign averaging on the even subfamily of cubic tori. |
| [`CubicXY/Integrals.lean`](../CubicXY/Integrals.lean) | 78 | The three folded cubic trigonometric-moment estimates, directly on the grid. |
| [`CubicXY/Dual.lean`](../CubicXY/Dual.lean) | 85 | Pointwise dual bounds. B in this file includes the factor w. |
| [`CubicXY/Tangent.lean`](../CubicXY/Tangent.lean) | 140 | Positive parts of affine functions suffice for the dual estimates. |
| [`CubicXY/Polynomial.lean`](../CubicXY/Polynomial.lean) | 83 | Polynomial verification of the middle and high minority-density intervals. |
| [`CubicXY/Dilute.lean`](../CubicXY/Dilute.lean) | 98 | Dilute densities by variable-degree tests and a walk tail, without ball integrals. |
| [`CubicXY/Support.lean`](../CubicXY/Support.lean) | 120 | The high-degree bound on the support of the dilute test. |
| [`CubicXY/Corners.lean`](../CubicXY/Corners.lean) | 90 | Corner terms in the affine inequality on even tori. |
| [`CubicXY/Budget.lean`](../CubicXY/Budget.lean) | 148 | Combining the modewise dual with the density-adapted moment bounds. |
| [`CubicXY/Total.lean`](../CubicXY/Total.lean) | 95 | The dual budget summed on actual tori. The finite hypotheses are stated explicitly. |

## Spin algebra, folding, compactness, pressure, and ground-state optical framework (23 files, 13,880 lines)

| File | Lines | Role |
| --- | ---: | --- |
| [`CubicXY/LocalAlgebra.lean`](../CubicXY/LocalAlgebra.lean) | 731 | Adapted from takkyu2/square-xy-bec-lean (XY/LocalAlgebra.lean). |
| [`CubicXY/FiniteState.lean`](../CubicXY/FiniteState.lean) | 850 | Adapted from takkyu2/square-xy-bec-lean (XY/FiniteState.lean). |
| [`CubicXY/Symmetry.lean`](../CubicXY/Symmetry.lean) | 569 | Adapted from takkyu2/square-xy-bec-lean (XY/Symmetry.lean). |
| [`CubicXY/Fold.lean`](../CubicXY/Fold.lean) | 727 | Adapted from takkyu2/square-xy-bec-lean (XY/Fold.lean). |
| [`CubicXY/Exchange.lean`](../CubicXY/Exchange.lean) | 897 | Adapted from takkyu2/square-xy-bec-lean (XY/Exchange.lean). |
| [`CubicXY/Paths.lean`](../CubicXY/Paths.lean) | 995 | Adapted from takkyu2/square-xy-bec-lean (XY/Paths.lean). |
| [`CubicXY/Agreement.lean`](../CubicXY/Agreement.lean) | 322 | Adapted from takkyu2/square-xy-bec-lean (XY/Agreement.lean). |
| [`CubicXY/Characters.lean`](../CubicXY/Characters.lean) | 378 | Adapted from takkyu2/square-xy-bec-lean (XY/Characters.lean). |
| [`CubicXY/Clustering.lean`](../CubicXY/Clustering.lean) | 644 | Adapted from takkyu2/square-xy-bec-lean (XY/Clustering.lean). |
| [`CubicXY/Comparison.lean`](../CubicXY/Comparison.lean) | 767 | Adapted from takkyu2/square-xy-bec-lean (XY/Comparison.lean). |
| [`CubicXY/Condensation.lean`](../CubicXY/Condensation.lean) | 402 | Adapted from takkyu2/square-xy-bec-lean (XY/Condensation.lean). |
| [`CubicXY/Shell.lean`](../CubicXY/Shell.lean) | 266 | Adapted from takkyu2/square-xy-bec-lean (XY/Condensation.lean). |
| [`CubicXY/Fourier.lean`](../CubicXY/Fourier.lean) | 601 | Adapted from takkyu2/square-xy-bec-lean (XY/Fourier.lean). |
| [`CubicXY/Gibbs.lean`](../CubicXY/Gibbs.lean) | 437 | Adapted from takkyu2/square-xy-bec-lean (XY/Gibbs.lean). |
| [`CubicXY/Pressure.lean`](../CubicXY/Pressure.lean) | 538 | Adapted from takkyu2/square-xy-bec-lean (XY/Pressure.lean). |
| [`CubicXY/SectorSigns.lean`](../CubicXY/SectorSigns.lean) | 767 | Adapted from takkyu2/square-xy-bec-lean (XY/SectorSigns.lean). |
| [`CubicXY/Thermodynamics.lean`](../CubicXY/Thermodynamics.lean) | 734 | Adapted from takkyu2/square-xy-bec-lean (XY/Thermodynamics.lean). |
| [`CubicXY/Variation.lean`](../CubicXY/Variation.lean) | 717 | Adapted from takkyu2/square-xy-bec-lean (XY/Variation.lean). |
| [`CubicXY/Moments.lean`](../CubicXY/Moments.lean) | 586 | Adapted from takkyu2/square-xy-bec-lean (XY/Moments.lean). |
| [`CubicXY/CurrentBounds.lean`](../CubicXY/CurrentBounds.lean) | 548 | Adapted from takkyu2/square-xy-bec-lean (XY/CurrentBounds.lean). |
| [`CubicXY/Kubo.lean`](../CubicXY/Kubo.lean) | 508 | Adapted from takkyu2/square-xy-bec-lean (XY/Kubo.lean). |
| [`CubicXY/SpectralLines.lean`](../CubicXY/SpectralLines.lean) | 475 | Adapted from takkyu2/square-xy-bec-lean (XY/SpectralLines.lean). |
| [`CubicXY/OpticalResponse.lean`](../CubicXY/OpticalResponse.lean) | 421 | Adapted from takkyu2/square-xy-bec-lean (XY/OpticalResponse.lean). |

## Zero-temperature BEC, parity removal, and grand-canonical claims (5 files, 637 lines)

| File | Lines | Role |
| --- | ---: | --- |
| [`CubicXY/Atom.lean`](../CubicXY/Atom.lean) | 124 | Separating zero momentum from other exact singular modes on all boxes. |
| [`CubicXY/AtomLimit.lean`](../CubicXY/AtomLimit.lean) | 102 | Uniform zero-mode convergence on both parities via the eight residue classes. |
| [`CubicXY/BEC.lean`](../CubicXY/BEC.lean) | 158 | Zero-temperature order from the microscopic finite Hamiltonian. |
| [`CubicXY/Crossings.lean`](../CubicXY/Crossings.lean) | 154 | One-body observables at crossings and the finite zero-mode normalization. |
| [`CubicXY/GroundClaims.lean`](../CubicXY/GroundClaims.lean) | 99 | Grand-canonical ground-state consequences, including arbitrary ground vectors. |

## Canonical ground sectors, level crossings, and zero-temperature periodic stiffness (27 files, 2,783 lines)

| File | Lines | Role |
| --- | ---: | --- |
| [`CubicXY/Occupied.lean`](../CubicXY/Occupied.lean) | 115 | Particle sectors, full support and simplicity at fixed count. |
| [`CubicXY/FoldKernel.lean`](../CubicXY/FoldKernel.lean) | 89 | One elementary move in a folded ground eigenvector. |
| [`CubicXY/FoldSupport.lean`](../CubicXY/FoldSupport.lean) | 161 | Number constraints in the two-copy basis. |
| [`CubicXY/NoSkip.lean`](../CubicXY/NoSkip.lean) | 93 | Adjacent counts at a ground-state crossing. |
| [`CubicXY/Selection.lean`](../CubicXY/Selection.lean) | 119 | Selection by a longitudinal field for every finite box. |
| [`CubicXY/Moving.lean`](../CubicXY/Moving.lean) | 65 | Moving longitudinal fields and neutral thermodynamic limits. |
| [`CubicXY/MovingResponse.lean`](../CubicXY/MovingResponse.lean) | 115 | Thermodynamic current response for varying supporting fields. |
| [`CubicXY/FieldIndependence.lean`](../CubicXY/FieldIndependence.lean) | 140 | The bare and supporting-field resolvents agree on the prescribed number sector. |
| [`CubicXY/Canonical.lean`](../CubicXY/Canonical.lean) | 92 | Selection of any prescribed sequence and convergence of its supporting fields. |
| [`CubicXY/CanonicalClaims.lean`](../CubicXY/CanonicalClaims.lean) | 83 | Canonical local state, condensate and optical limit. |
| [`CubicXY/Block.lean`](../CubicXY/Block.lean) | 119 | Orthogonal number projections and the phased Hamiltonian. |
| [`CubicXY/AnalyticRoot.lean`](../CubicXY/AnalyticRoot.lean) | 45 | A finite-dimensional analytic form of the implicit-function step. |
| [`CubicXY/Branch.lean`](../CubicXY/Branch.lean) | 190 | Analytic continuation of a simple sector eigenvector. |
| [`CubicXY/GapNear.lean`](../CubicXY/GapNear.lean) | 78 | A compactness argument on the orthogonal complement of a fixed sector ground vector. |
| [`CubicXY/LeastBranch.lean`](../CubicXY/LeastBranch.lean) | 113 | The analytic branch is the exact finite-volume sector minimum. |
| [`CubicXY/EvenTwist.lean`](../CubicXY/EvenTwist.lean) | 47 | Conjugation of the bond phase and parity of the exact ground free energies. |
| [`CubicXY/EvenMin.lean`](../CubicXY/EvenMin.lean) | 116 | An even analytic branch wins throughout a neighborhood of zero. |
| [`CubicXY/MinBranches.lean`](../CubicXY/MinBranches.lean) | 98 | Minimizing over all sectors before differentiating. |
| [`CubicXY/BranchesCalc.lean`](../CubicXY/BranchesCalc.lean) | 144 | First and second derivatives on an analytic eigenvalue branch. |
| [`CubicXY/StaticProbe.lean`](../CubicXY/StaticProbe.lean) | 96 | Static curvature, contact term and comparison with the frequency kernel. |
| [`CubicXY/Tag.lean`](../CubicXY/Tag.lean) | 93 | An anchor transfer in the folded hopping comparison. |
| [`CubicXY/Tagged.lean`](../CubicXY/Tagged.lean) | 120 | A cyclic family of phase comparisons for the curvature. |
| [`CubicXY/Anchor.lean`](../CubicXY/Anchor.lean) | 80 | The auxiliary contact and mixed current reduce to one-body matrix elements. |
| [`CubicXY/AnchorSums.lean`](../CubicXY/AnchorSums.lean) | 109 | Summing translated anchors and choosing the sign of the mixed term. |
| [`CubicXY/ClearLine.lean`](../CubicXY/ClearLine.lean) | 85 | A line avoiding a uniformly bounded collection of displacements. |
| [`CubicXY/ClearLimit.lean`](../CubicXY/ClearLimit.lean) | 92 | Uniform positive stiffness from the Bessel estimate and the condensate. |
| [`CubicXY/GroundStiffness.lean`](../CubicXY/GroundStiffness.lean) | 86 | Positive periodic stiffness and the upper comparison, volume before frequency. |

## Positive-temperature entropy, variational pressure, and local sign rule (35 files, 3,628 lines)

| File | Lines | Role |
| --- | ---: | --- |
| [`CubicXY/Densities.lean`](../CubicXY/Densities.lean) | 103 | Density matrices and complete families of states. |
| [`CubicXY/Peierls.lean`](../CubicXY/Peierls.lean) | 105 | Spectral Jensen inequality and the finite Gibbs bound. |
| [`CubicXY/EntropyDual.lean`](../CubicXY/EntropyDual.lean) | 109 | Near-optimal test matrices, including singular states. |
| [`CubicXY/MixCost.lean`](../CubicXY/MixCost.lean) | 137 | Uniform cost of mixing two states, independent of the dimension. |
| [`CubicXY/FactorTrace.lean`](../CubicXY/FactorTrace.lean) | 99 | Factorization of the normalized trace on disjoint sets of sites. |
| [`CubicXY/Tiling.lean`](../CubicXY/Tiling.lean) | 107 | Cubic tilings with leftover strips for arbitrary torus sizes. |
| [`CubicXY/Buffer.lean`](../CubicXY/Buffer.lean) | 92 | Fitting fixed finite supports strictly inside translated tiles. |
| [`CubicXY/PackingBound.lean`](../CubicXY/PackingBound.lean) | 92 | An entropy test for disjoint translated blocks. |
| [`CubicXY/EntropyRate.lean`](../CubicXY/EntropyRate.lean) | 110 | Existence, affinity and upper bounds for the entropy per site. |
| [`CubicXY/ThermalTorus.lean`](../CubicXY/ThermalTorus.lean) | 127 | The periodic variational principle and restriction back to a cube. |
| [`CubicXY/HeatLaw.lean`](../CubicXY/HeatLaw.lean) | 82 | The Gibbs optimizer and comparison by arbitrary finite test states. |
| [`CubicXY/ThermalPressure.lean`](../CubicXY/ThermalPressure.lean) | 119 | Grand-canonical pressure and all periodic and near-equilibrium limits. |
| [`CubicXY/TwoEntropy.lean`](../CubicXY/TwoEntropy.lean) | 141 | Double-copy entropy density on the full tensor algebra. |
| [`CubicXY/TensorEntropy.lean`](../CubicXY/TensorEntropy.lean) | 87 | Product states attain the entropy bound for two disjoint copies. |
| [`CubicXY/PairFace.lean`](../CubicXY/PairFace.lean) | 125 | The joint equilibrium face without any symmetry restriction. |
| [`CubicXY/Reach.lean`](../CubicXY/Reach.lean) | 95 | The support of a positive-time kernel is the reachability relation. |
| [`CubicXY/CoreReach.lean`](../CubicXY/CoreReach.lean) | 77 | Folded connectivity by matrix elements of the internal generator. |
| [`CubicXY/PulseSlope.lean`](../CubicXY/PulseSlope.lean) | 95 | Small positive-time perturbations of nonzero and zero entries. |
| [`CubicXY/Turn.lean`](../CubicXY/Turn.lean) | 131 | Two-entry Hermitian pulses and their absolute majorants. |
| [`CubicXY/LieStep.lean`](../CubicXY/LieStep.lean) | 87 | Product approximation by first-order agreement at zero. |
| [`CubicXY/DyadicTrace.lean`](../CubicXY/DyadicTrace.lean) | 140 | Dyadic trace estimates from the Hilbert-Schmidt square. |
| [`CubicXY/TraceBall.lean`](../CubicXY/TraceBall.lean) | 61 | Radii of dyadic trace balls add. |
| [`CubicXY/Golden.lean`](../CubicXY/Golden.lean) | 69 | Dyadic upper trace products by repeated reflection. |
| [`CubicXY/Events.lean`](../CubicXY/Events.lean) | 96 | A nonnegative generator on an arbitrary periodic two-layer torus. |
| [`CubicXY/Divide.lean`](../CubicXY/Divide.lean) | 71 | Cutting a positive generator into block terms, rims and a remainder. |
| [`CubicXY/Neighborhood.lean`](../CubicXY/Neighborhood.lean) | 91 | Edge neighborhoods of sparse repeated supports. |
| [`CubicXY/EventBound.lean`](../CubicXY/EventBound.lean) | 77 | Uniform cost of a rim and commutation off its support. |
| [`CubicXY/Marked.lean`](../CubicXY/Marked.lean) | 164 | Positive finite differences for prescribed boundary events. |
| [`CubicXY/Cuts.lean`](../CubicXY/Cuts.lean) | 166 | Separating blocks and propagating boundary costs. |
| [`CubicXY/CutBound.lean`](../CubicXY/CutBound.lean) | 89 | The local comparison, by induction over nonadjacent blocks. |
| [`CubicXY/CutTrace.lean`](../CubicXY/CutTrace.lean) | 107 | Bounding the full partition function after all local perturbations. |
| [`CubicXY/Placement.lean`](../CubicXY/Placement.lean) | 180 | Disjoint copies of a local test in a finite Gibbs variational problem. |
| [`CubicXY/RotateLoss.lean`](../CubicXY/RotateLoss.lean) | 78 | Trace loss under changes of basis, offsets and duplication. |
| [`CubicXY/PositiveEntry.lean`](../CubicXY/PositiveEntry.lean) | 52 | A connected matrix element has nonnegative real expectation. |
| [`CubicXY/HotSign.lean`](../CubicXY/HotSign.lean) | 67 | Local signs for any two-copy equilibrium, with arbitrary magnetic field. |

## Positive-temperature equation of state, canonical equivalence, and thermal optics (44 files, 4,116 lines)

| File | Lines | Role |
| --- | ---: | --- |
| [`CubicXY/ThermalBlank.lean`](../CubicXY/ThermalBlank.lean) | 80 | A mobile letter at low positive temperature from a half-filled trial. |
| [`CubicXY/HotEven.lean`](../CubicXY/HotEven.lean) | 140 | Suppressing the contribution of configurations without a mobile letter. |
| [`CubicXY/HotReality.lean`](../CubicXY/HotReality.lean) | 106 | Squaring an odd matrix unit by clustering of its translates. |
| [`CubicXY/HotNeutral.lean`](../CubicXY/HotNeutral.lean) | 121 | All invariant thermal maximizers agree on the full neutral algebra. |
| [`CubicXY/HotState.lean`](../CubicXY/HotState.lean) | 90 | Uniqueness of the symmetric thermal state and its continuity with the field. |
| [`CubicXY/HotSymmetry.lean`](../CubicXY/HotSymmetry.lean) | 140 | Particle-hole symmetry and axis permutations preserve entropy. |
| [`CubicXY/Bernoulli.lean`](../CubicXY/Bernoulli.lean) | 115 | Bernoulli factors from sites untouched by a hopping word. |
| [`CubicXY/Untouched.lean`](../CubicXY/Untouched.lean) | 97 | Marking physical edges and summing over sites untouched by all marks. |
| [`CubicXY/Unmarked.lean`](../CubicXY/Unmarked.lean) | 127 | A size-independent cost for deleting the bonds at one site. |
| [`CubicXY/TiltPart.lean`](../CubicXY/TiltPart.lean) | 75 | Expansion in the magnetic fugacity and strict finite differences of the log trace. |
| [`CubicXY/StrictHeat.lean`](../CubicXY/StrictHeat.lean) | 78 | Strict increase of equilibrium densities by a uniform midpoint gap. |
| [`CubicXY/HeatDensity.lean`](../CubicXY/HeatDensity.lean) | 121 | The positive-temperature equation of state and sign of longitudinal magnetization. |
| [`CubicXY/Masks.lean`](../CubicXY/Masks.lean) | 116 | Projection onto one particle count and its positive partition function. |
| [`CubicXY/Levels.lean`](../CubicXY/Levels.lean) | 93 | Simultaneous diagonalization by shifting different particle counts apart. |
| [`CubicXY/Entries.lean`](../CubicXY/Entries.lean) | 110 | Matrix elements in a joint eigenbasis of the energy and count. |
| [`CubicXY/OneTransition.lean`](../CubicXY/OneTransition.lean) | 95 | A tangent lower bound between two particle-projected traces. |
| [`CubicXY/JumpCost.lean`](../CubicXY/JumpCost.lean) | 86 | A uniform bound on the energy cost of insertion and removal. |
| [`CubicXY/Ratios.lean`](../CubicXY/Ratios.lean) | 103 | Adjacent projected traces, uniformly in the volume at interior filling. |
| [`CubicXY/SectorSums.lean`](../CubicXY/SectorSums.lean) | 109 | Grand-canonical partition function as the sum of individual sectors. |
| [`CubicXY/SectorThermal.lean`](../CubicXY/SectorThermal.lean) | 99 | Homogeneity, neutrality and density of a projected Gibbs law. |
| [`CubicXY/Restricted.lean`](../CubicXY/Restricted.lean) | 90 | The single-sector variational lower bound, including the endpoints. |
| [`CubicXY/BestSector.lean`](../CubicXY/BestSector.lean) | 99 | A maximizing count has asymptotically full pressure and the correct local limit. |
| [`CubicXY/LocalEquivalence.lean`](../CubicXY/LocalEquivalence.lean) | 63 | Equivalence on every prescribed sequence of single number sectors. |
| [`CubicXY/ExpTangent.lean`](../CubicXY/ExpTangent.lean) | 82 | Tangent map of the exponential on commuting and commutator directions. |
| [`CubicXY/SpectralTangent.lean`](../CubicXY/SpectralTangent.lean) | 107 | Matrix entries of the exponential tangent including coincident eigenvalues. |
| [`CubicXY/TraceTangent.lean`](../CubicXY/TraceTangent.lean) | 66 | First and second derivatives of projected thermal traces. |
| [`CubicXY/GrandCurve.lean`](../CubicXY/GrandCurve.lean) | 64 | Curvature of the unrestricted trace for a general Hermitian path. |
| [`CubicXY/HeatArc.lean`](../CubicXY/HeatArc.lean) | 86 | Sine and cosine paths with the physical current and contact. |
| [`CubicXY/ThermalDisk.lean`](../CubicXY/ThermalDisk.lean) | 88 | Peierls phases in a nonnegative heat kernel. |
| [`CubicXY/Majorant.lean`](../CubicXY/Majorant.lean) | 109 | Entrywise domination of complex matrices by positive kernels. |
| [`CubicXY/ArcUnder.lean`](../CubicXY/ArcUnder.lean) | 72 | Domination for a uniform phase in every single number sector. |
| [`CubicXY/ThermalCurve.lean`](../CubicXY/ThermalCurve.lean) | 76 | Maximum of the partition function and curvature of the total Helmholtz energy. |
| [`CubicXY/FiniteHeat.lean`](../CubicXY/FiniteHeat.lean) | 63 | Exact positive-temperature twist curvature before taking the volume limit. |
| [`CubicXY/FilterEntries.lean`](../CubicXY/FilterEntries.lean) | 90 | The current resolvent has a unique solution at every positive frequency. |
| [`CubicXY/ThermalWeave.lean`](../CubicXY/ThermalWeave.lean) | 122 | Two spectral resolutions, with the sign of the dimensionless generator fixed. |
| [`CubicXY/KernelWeights.lean`](../CubicXY/KernelWeights.lean) | 90 | Thermal transition weights, detailed balance and the diagonal contribution. |
| [`CubicXY/OddKernel.lean`](../CubicXY/OddKernel.lean) | 91 | Positive transition spectrum and a uniform comparison with static response. |
| [`CubicXY/PackLines.lean`](../CubicXY/PackLines.lean) | 49 | Zero extension of any finite transition table into the spectral comparison lemma. |
| [`CubicXY/HotPairs.lean`](../CubicXY/HotPairs.lean) | 102 | Homogeneous thermal moments on finite periodic cubes. |
| [`CubicXY/FiniteProbe.lean`](../CubicXY/FiniteProbe.lean) | 105 | Local current moments in a homogeneous thermal state. Adapted from CurrentBounds. |
| [`CubicXY/ThermalLines.lean`](../CubicXY/ThermalLines.lean) | 81 | Positive frequency and odd moments of the physical current. |
| [`CubicXY/CubicMotion.lean`](../CubicXY/CubicMotion.lean) | 66 | Cubic symmetry of the thermal spectral moments, also for single sectors. |
| [`CubicXY/HotMeasure.lean`](../CubicXY/HotMeasure.lean) | 75 | Control of all odd moments and convergence from the local thermal limit. |
| [`CubicXY/HotOptics.lean`](../CubicXY/HotOptics.lean) | 79 | One optical limit for all axes in both ensembles, with volume before frequency. |

## Positive-temperature grand-canonical BEC and explicit field window (25 files, 2,230 lines)

| File | Lines | Role |
| --- | ---: | --- |
| [`CubicXY/HeatMean.lean`](../CubicXY/HeatMean.lean) | 61 | An exponential secant bound valid also at a repeated level. |
| [`CubicXY/ThermalStrength.lean`](../CubicXY/ThermalStrength.lean) | 92 | Equal-time mass, signed transition moment and static response in the full Gibbs law. |
| [`CubicXY/HeatSchwarz.lean`](../CubicXY/HeatSchwarz.lean) | 67 | A quadratic thermal inequality separating the first moment from temperature. |
| [`CubicXY/Stack.lean`](../CubicXY/Stack.lean) | 81 | Two independent computational layers and trace factorization. |
| [`CubicXY/StackLaw.lean`](../CubicXY/StackLaw.lean) | 87 | Products and first moments of thermal transitions between independent layers. |
| [`CubicXY/HeatFourth.lean`](../CubicXY/HeatFourth.lean) | 59 | Thermal fourth-power inequality for the minority occupation. |
| [`CubicXY/GateResponse.lean`](../CubicXY/GateResponse.lean) | 79 | Orthogonality for distinct characters of a unitary symmetry of the Gibbs operator. |
| [`CubicXY/ModeGates.lean`](../CubicXY/ModeGates.lean) | 86 | Rotation of a single layer and spatial translations of the Fourier modes. |
| [`CubicXY/HeatLinks.lean`](../CubicXY/HeatLinks.lean) | 78 | Both transfer directions and all momenta separate in the thermal quadratic form. |
| [`CubicXY/DoubleArc.lean`](../CubicXY/DoubleArc.lean) | 80 | The two signed hopping directions can be varied independently. |
| [`CubicXY/SplitArc.lean`](../CubicXY/SplitArc.lean) | 59 | The mixed Hessian of an auxiliary phase and the physical phase. |
| [`CubicXY/Strike.lean`](../CubicXY/Strike.lean) | 110 | Removing one direction from the folded thermal generator. |
| [`CubicXY/AuxThermal.lean`](../CubicXY/AuxThermal.lean) | 77 | Sum rule for the transverse interlayer thermal response. |
| [`CubicXY/HotFourier.lean`](../CubicXY/HotFourier.lean) | 112 | Fourier inversion, the peak and the minority occupation in a Gibbs box. |
| [`CubicXY/MinorityMode.lean`](../CubicXY/MinorityMode.lean) | 81 | The same finite inequalities for particles and holes. |
| [`CubicXY/HotCommutator.lean`](../CubicXY/HotCommutator.lean) | 116 | Thermal evaluation of the local commutators from Moments. |
| [`CubicXY/HotFourth.lean`](../CubicXY/HotFourth.lean) | 87 | Unconditional fourth power and a quadratic tail bound at fixed temperature. |
| [`CubicXY/HotClipping.lean`](../CubicXY/HotClipping.lean) | 105 | Uniform clipping of every nonsingular mode. |
| [`CubicXY/GrandDecay.lean`](../CubicXY/GrandDecay.lean) | 125 | Odd-volume approximation and cofinite decay for the full thermal state. |
| [`CubicXY/HeatIdentify.lean`](../CubicXY/HeatIdentify.lean) | 72 | Identifying a cofinite correlation limit by a two-copy extreme state. |
| [`CubicXY/GrandCorner.lean`](../CubicXY/GrandCorner.lean) | 156 | Controlling all additional corners at even period. |
| [`CubicXY/HeatZ.lean`](../CubicXY/HeatZ.lean) | 118 | The longitudinal bound and the thermal variational comparison. |
| [`CubicXY/GrandMajor.lean`](../CubicXY/GrandMajor.lean) | 91 | Uniform majorant at both ends of the affine first moment. |
| [`CubicXY/GrandBEC.lean`](../CubicXY/GrandBEC.lean) | 82 | Positive condensation from the thermal dual at arbitrary filling. |
| [`CubicXY/GrandWidth.lean`](../CubicXY/GrandWidth.lean) | 69 | An explicit low-temperature width for every unsaturated field. |

## Number-preserving reflected trace, canonical thermal BEC, and positive-temperature stiffness (44 files, 5,089 lines)

| File | Lines | Role |
| --- | ---: | --- |
| [`CubicXY/MixerEntries.lean`](../CubicXY/MixerEntries.lean) | 101 | The chosen product mixer has explicit entries up to a common phase. |
| [`CubicXY/MirrorSign.lean`](../CubicXY/MirrorSign.lean) | 113 | Cancellation within each number sector for an arbitrary spatial involution. |
| [`CubicXY/MirrorBoundary.lean`](../CubicXY/MirrorBoundary.lean) | 78 | A single projected thermal trace has a nonnegative boundary in the folded basis. |
| [`CubicXY/MirrorTrace.lean`](../CubicXY/MirrorTrace.lean) | 127 | Inversion keeps the physical Peierls phase, including on odd periodic boxes. |
| [`CubicXY/Bending.lean`](../CubicXY/Bending.lean) | 146 | Vectorization, transpose and the projection at both ends of a thermal strip. |
| [`CubicXY/PhaseCone.lean`](../CubicXY/PhaseCone.lean) | 160 | Pointwise limits of positive Fourier sums in two phase variables. |
| [`CubicXY/PhaseMatrix.lean`](../CubicXY/PhaseMatrix.lean) | 120 | The Fourier sign of matrix products and shifted heat kernels. |
| [`CubicXY/PhaseCurvature.lean`](../CubicXY/PhaseCurvature.lean) | 142 | Converting characteristic function inequalities to finite-volume curvature bounds. |
| [`CubicXY/TwistLoss.lean`](../CubicXY/TwistLoss.lean) | 65 | A finite shift costs at most its quadratic approximation at the origin. |
| [`CubicXY/ColorStrip.lean`](../CubicXY/ColorStrip.lean) | 123 | Two independent real phases in the time window, with the twist on both layers. |
| [`CubicXY/DuhamelPath.lean`](../CubicXY/DuhamelPath.lean) | 100 | The right logarithmic derivative of a flow as an interval integral. |
| [`CubicXY/DuhamelSecond.lean`](../CubicXY/DuhamelSecond.lean) | 90 | Differentiation of the logarithmic derivative, including its commutator term. |
| [`CubicXY/AdFlow.lean`](../CubicXY/AdFlow.lean) | 119 | Absolutely convergent series for conjugation in imaginary time. |
| [`CubicXY/OrbitCost.lean`](../CubicXY/OrbitCost.lean) | 151 | Word sums with prescribed spatial envelopes and explicit support costs. |
| [`CubicXY/OrbitOverlap.lean`](../CubicXY/OrbitOverlap.lean) | 100 | Only translations with a common letter can enter the commutator. |
| [`CubicXY/Radius.lean`](../CubicXY/Radius.lean) | 121 | Summable local expansions tested by continuous real linear maps. |
| [`CubicXY/SpinPackets.lean`](../CubicXY/SpinPackets.lean) | 142 | Uniform estimates for the microscopic hopping, current and single-mode fields. |
| [`CubicXY/Slab.lean`](../CubicXY/Slab.lean) | 106 | A centred interval of colour rotation and the two derivatives of its propagator. |
| [`CubicXY/SlabInsert.lean`](../CubicXY/SlabInsert.lean) | 84 | First derivative with a central insertion and exact cancellation of the outer flows. |
| [`CubicXY/SlabBound.lean`](../CubicXY/SlabBound.lean) | 113 | Uniform support estimates for the two error terms in the window. |
| [`CubicXY/SourceBound.lean`](../CubicXY/SourceBound.lean) | 88 | A finite-volume bound on the expectation of the local source. |
| [`CubicXY/WindowState.lean`](../CubicXY/WindowState.lean) | 111 | Normalized number-projected waves and positivity for the central transfer. |
| [`CubicXY/WindowBudget.lean`](../CubicXY/WindowBudget.lean) | 118 | Charge conservation and the volume-order bound for the integrated colour current. |
| [`CubicXY/MirrorMode.lean`](../CubicXY/MirrorMode.lean) | 114 | Momentum characters and charge-two orthogonality after reflection. |
| [`CubicXY/CentreGram.lean`](../CubicXY/CentreGram.lean) | 106 | Exact Fourier resolution of the colour current and centre-averaged quadratic forms. |
| [`CubicXY/CentreTest.lean`](../CubicXY/CentreTest.lean) | 137 | Linear tests of the current at the middle of the strip. |
| [`CubicXY/RootPlate.lean`](../CubicXY/RootPlate.lean) | 110 | The projected half Boltzmann matrix and Hilbert–Schmidt products. |
| [`CubicXY/LetterCost.lean`](../CubicXY/LetterCost.lean) | 146 | Parseval with a spectator matrix and uniform local costs for time-dependent Fourier modes. |
| [`CubicXY/FourLetters.lean`](../CubicXY/FourLetters.lean) | 99 | The double commutator of a neutral product, ordered to expose the two outside letters. |
| [`CubicXY/ThermalShift.lean`](../CubicXY/ThermalShift.lean) | 125 | A pointwise bound for the symmetric shift after number projection. |
| [`CubicXY/ThermalSquare.lean`](../CubicXY/ThermalSquare.lean) | 107 | Equal-time and neighbouring-sector lower bounds without inverting the projected matrix. |
| [`CubicXY/OverlapShift.lean`](../CubicXY/OverlapShift.lean) | 126 | One static test of the symmetric imaginary-time overlap. |
| [`CubicXY/OverlapCost.lean`](../CubicXY/OverlapCost.lean) | 115 | The pointwise infrared inequality and its summable remainder. |
| [`CubicXY/SectorInfrared.lean`](../CubicXY/SectorInfrared.lean) | 120 | A weighted square budget for every single sector at every real physical twist. |
| [`CubicXY/SectorPeak.lean`](../CubicXY/SectorPeak.lean) | 95 | Fourier inversion and a square estimate on the physical one-body matrix. |
| [`CubicXY/SectorClip.lean`](../CubicXY/SectorClip.lean) | 116 | Uniform truncation of all positive-weight modes in an arbitrary number projection. |
| [`CubicXY/SectorAtom.lean`](../CubicXY/SectorAtom.lean) | 152 | Separating the origin from the remaining corners for a sequence of number projections. |
| [`CubicXY/FixedBEC.lean`](../CubicXY/FixedBEC.lean) | 42 | The same thermal atom in the local distance limit and in every prescribed-count sequence. |
| [`CubicXY/PlateClose.lean`](../CubicXY/PlateClose.lean) | 116 | A projected tangent bound for the overlap of two Gibbs square roots. |
| [`CubicXY/RibbonBound.lean`](../CubicXY/RibbonBound.lean) | 114 | Volume bounds for two ladders with an intervening Hilbert–Schmidt matrix. |
| [`CubicXY/RibbonTail.lean`](../CubicXY/RibbonTail.lean) | 145 | The mesh gap and the concentration of the zero-time pair of ladders. |
| [`CubicXY/PoleProbe.lean`](../CubicXY/PoleProbe.lean) | 137 | A signed test on momenta with vanishing axial sine. |
| [`CubicXY/FaceColour.lean`](../CubicXY/FaceColour.lean) | 148 | The signed colour response on the axial sine-zero planes and its complement. |
| [`CubicXY/HotRigidity.lean`](../CubicXY/HotRigidity.lean) | 101 | Strict positivity of the periodic stiffness and the volume-first optical weight. |

## Moving-pair correlations, off-diagonal minimum, and single macroscopic mode (18 files, 1,676 lines)

| File | Lines | Role |
| --- | ---: | --- |
| [`CubicXY/BlockState.lean`](../CubicXY/BlockState.lean) | 120 | Removing coherence between different total numbers keeps the whole neutral algebra. |
| [`CubicXY/ColdReality.lean`](../CubicXY/ColdReality.lean) | 65 | Reality for the number-preserving algebra of an arbitrary joint ground state. |
| [`CubicXY/Escape.lean`](../CubicXY/Escape.lean) | 73 | Distance tending to infinity on tori of varying side length. |
| [`CubicXY/Stripe.lean`](../CubicXY/Stripe.lean) | 158 | Alternating strips on a cyclic coordinate, with arbitrary period and no divisibility condition. |
| [`CubicXY/SwitchTorus.lean`](../CubicXY/SwitchTorus.lean) | 132 | Two copies with one translated layer and a common strip exchange. |
| [`CubicXY/SwitchPairs.lean`](../CubicXY/SwitchPairs.lean) | 111 | Exact local and cross-layer correlations under the strip exchange. |
| [`CubicXY/SwitchEntropy.lean`](../CubicXY/SwitchEntropy.lean) | 92 | Entropy of a convex average of relabelled tensor copies and its infinite volume bound. |
| [`CubicXY/SwitchLimit.lean`](../CubicXY/SwitchLimit.lean) | 96 | The strip exchange preserves the variational optimum in the limit. |
| [`CubicXY/MirrorHop.lean`](../CubicXY/MirrorHop.lean) | 73 | Cross-layer reflection for two distant copies. |
| [`CubicXY/TwoStep.lean`](../CubicXY/TwoStep.lean) | 85 | A distant correlation varies by a vanishing amount under any two lattice steps along one axis. |
| [`CubicXY/WindowMode.lean`](../CubicXY/WindowMode.lean) | 71 | Positive Fourier weights after subtracting the full zero mode. |
| [`CubicXY/Spread.lean`](../CubicXY/Spread.lean) | 75 | Translations through even separations, followed by a dilation of a fixed finite sample. |
| [`CubicXY/Far.lean`](../CubicXY/Far.lean) | 86 | Identifying the correlation at any escaping point from its spatial average. |
| [`CubicXY/UniformFar.lean`](../CubicXY/UniformFar.lean) | 83 | Uniformity over all states allowed in each box, including at number crossings. |
| [`CubicXY/PairFloor.lean`](../CubicXY/PairFloor.lean) | 94 | A pointwise lower bound from the antisymmetric mode of two identical copies. |
| [`CubicXY/RowWindow.lean`](../CubicXY/RowWindow.lean) | 75 | A finite set of exceptional displacements does not affect the macroscopic spectrum. |
| [`CubicXY/TrackModels.lean`](../CubicXY/TrackModels.lean) | 82 | All ground vectors and both types of torus Gibbs law meet the spatial hypotheses. |
| [`CubicXY/Spatial.lean`](../CubicXY/Spatial.lean) | 105 | The off-diagonal minimum, distant pairs and the single macroscopic mode in both ensembles. |
