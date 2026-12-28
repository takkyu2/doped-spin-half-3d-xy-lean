module

import Solution

#check CubicXY.six_returns
#check CubicXY.walk_decay
#check CubicXY.walk_tail
#check CubicXY.dispersion_returns
#check CubicXY.thermal_dual
#check CubicXY.nonvacuity
#check CubicXY.thermodynamic
#check CubicXY.periodic
#check CubicXY.interior
#check CubicXY.neutral
#check CubicXY.cooling
#check CubicXY.smooth_pressure
#check CubicXY.optical_limit
#check CubicXY.equation_of_state
#check CubicXY.longitudinal_sign
#check CubicXY.ground_order
#check CubicXY.ground_drude
#check CubicXY.ground_sectors
#check CubicXY.real_finite_order
#check CubicXY.canonical_ground
#check CubicXY.finite_twist
#check CubicXY.ground_stiffness
#check CubicXY.canonical_stiffness
#check CubicXY.thermal_pressure
#check CubicXY.thermal_equation
#check CubicXY.thermal_canonical
#check CubicXY.thermal_twist
#check CubicXY.thermal_optics
#check CubicXY.thermal_order
#check CubicXY.thermal_field_order
#check CubicXY.thermal_fixed_order
#check CubicXY.thermal_field_stiffness
#check CubicXY.thermal_fixed_stiffness
#check CubicXY.ground_distances
#check CubicXY.canonical_distances
#check CubicXY.thermal_distances
#check CubicXY.thermal_fixed_distances

#print axioms CubicXY.six_returns
#print axioms CubicXY.walk_decay
#print axioms CubicXY.walk_tail
#print axioms CubicXY.dispersion_returns
#print axioms CubicXY.thermal_dual
#print axioms CubicXY.nonvacuity
#print axioms CubicXY.thermodynamic
#print axioms CubicXY.periodic
#print axioms CubicXY.interior
#print axioms CubicXY.neutral
#print axioms CubicXY.cooling
#print axioms CubicXY.smooth_pressure
#print axioms CubicXY.optical_limit
#print axioms CubicXY.equation_of_state
#print axioms CubicXY.longitudinal_sign
#print axioms CubicXY.ground_order
#print axioms CubicXY.ground_drude
#print axioms CubicXY.ground_sectors
#print axioms CubicXY.real_finite_order
#print axioms CubicXY.canonical_ground
#print axioms CubicXY.finite_twist
#print axioms CubicXY.ground_stiffness
#print axioms CubicXY.canonical_stiffness
#print axioms CubicXY.thermal_pressure
#print axioms CubicXY.thermal_equation
#print axioms CubicXY.thermal_canonical
#print axioms CubicXY.thermal_twist
#print axioms CubicXY.thermal_optics
#print axioms CubicXY.thermal_order
#print axioms CubicXY.thermal_field_order
#print axioms CubicXY.thermal_fixed_order
#print axioms CubicXY.thermal_field_stiffness
#print axioms CubicXY.thermal_fixed_stiffness
#print axioms CubicXY.ground_distances
#print axioms CubicXY.canonical_distances
#print axioms CubicXY.thermal_distances
#print axioms CubicXY.thermal_fixed_distances
#print axioms CubicXY.Walk.sums
#print axioms CubicXY.Minimizes.longitudinal_bound
#print axioms CubicXY.Ground.cube
#print axioms CubicXY.Ground.cubic_bound
#print axioms CubicXY.Test.close
#print axioms CubicXY.Test.mode_cost
#print axioms CubicXY.Test.regime.test_bound
#print axioms CubicXY.Grid.green_upper
#print axioms CubicXY.Grid.inv_estimate
#print axioms CubicXY.Grid.binomial_bound
#print axioms CubicXY.singularPart_bound
#print axioms CubicXY.Grid.three_estimates
#print axioms CubicXY.Grid.selected_integral
#print axioms CubicXY.Test.total_budget
#print axioms CubicXY.Ground.order_convex
#print axioms CubicXY.Grid.low_atom_limit
#print axioms CubicXY.Minimizes.bec
#print axioms CubicXY.Ground.full
#print axioms CubicXY.Ground.simple
#print axioms CubicXY.Ground.count_gap
#print axioms CubicXY.field_for_count
#print axioms CubicXY.selected_field_limit
#print axioms CubicXY.moving_minimizes
#print axioms CubicXY.HasCount.kubo_bare
#print axioms CubicXY.Common.moving_response
#print axioms CubicXY.Minimizes.order_along
#print axioms CubicXY.SimpleLevel.continuation
#print axioms CubicXY.winning_sector
#print axioms CubicXY.FollowsBranch.vector_gap
#print axioms CubicXY.FollowsBranch.formula
#print axioms CubicXY.StaticProbe.kubo
#print axioms CubicXY.StaticProbe.tag_bound
#print axioms CubicXY.StaticProbe.edge_bound
#print axioms CubicXY.Minimizes.clear
#print axioms CubicXY.Minimizes.stiff_lower
#print axioms CubicXY.Optical.stiff
#print axioms CubicXY.Heat.mix_cost
#print axioms CubicXY.Heat.add_bound
#print axioms CubicXY.Heat.product_lower
#print axioms CubicXY.Heat.law_optimal
#print axioms CubicXY.Heat.tiles_limit
#print axioms CubicXY.Heat.rate_limit
#print axioms CubicXY.Heat.rate_split
#print axioms CubicXY.Heat.grand_limit
#print axioms CubicXY.Heat.near_limit
#print axioms CubicXY.Heat.Paired.blank
#print axioms CubicXY.Heat.Paired.linked_nonneg
#print axioms CubicXY.Heat.Paired.loss_bound
#print axioms CubicXY.Heat.Paired.even
#print axioms CubicXY.Heat.Paired.real_all
#print axioms CubicXY.Heat.agree
#print axioms CubicXY.Heat.pressure_gap
#print axioms CubicXY.Heat.strict_density
#print axioms CubicXY.Heat.Equilibrium.holes
#print axioms CubicXY.Heat.Equilibrium.isotropic
#print axioms CubicXY.Heat.levels_exist
#print axioms CubicXY.Heat.Levels.positive
#print axioms CubicXY.Heat.Levels.send_log
#print axioms CubicXY.Heat.ratios
#print axioms CubicXY.Heat.best_density
#print axioms CubicXY.Heat.prescribed_value
#print axioms CubicXY.Heat.Levels.mat_dexp
#print axioms CubicXY.Heat.Levels.curve
#print axioms CubicXY.Heat.arc_under
#print axioms CubicXY.Heat.static_response
#print axioms CubicXY.Heat.Levels.invertible
#print axioms CubicXY.Heat.Levels.filtered
#print axioms CubicXY.Heat.Levels.balance
#print axioms CubicXY.Heat.Levels.spectral
#print axioms CubicXY.Heat.kubo_static
#print axioms CubicXY.Heat.axis_probe
#print axioms CubicXY.Heat.Profile.cauchy
#print axioms CubicXY.Heat.Profile.optical
#print axioms CubicXY.Heat.Levels.thermal_square
#print axioms CubicXY.Heat.stack_law
#print axioms CubicXY.Heat.interlayer_square
#print axioms CubicXY.Heat.fourth
#print axioms CubicXY.Heat.Levels.separate
#print axioms CubicXY.Heat.link_cross
#print axioms CubicXY.Heat.Hessian_le
#print axioms CubicXY.Heat.strike
#print axioms CubicXY.Heat.auxiliary_budget
#print axioms CubicXY.Test.close_strong
#print axioms CubicXY.Heat.finite_max
#print axioms CubicXY.Heat.momentum
#print axioms CubicXY.Heat.thermal_identity
#print axioms CubicXY.Heat.mode_fourth
#print axioms CubicXY.Heat.grand_clip
#print axioms CubicXY.Heat.identify
#print axioms CubicXY.Heat.long_range
#print axioms CubicXY.Heat.total_limit
#print axioms CubicXY.Heat.Equilibrium.longitudinal_bound
#print axioms CubicXY.Heat.thermal_major
#print axioms CubicXY.Heat.bec
#print axioms CubicXY.Heat.width
#print axioms CubicXY.Heat.mix_entry
#print axioms CubicXY.Heat.boundary_nonneg
#print axioms CubicXY.Heat.reflected_trace
#print axioms CubicXY.Heat.window_bound
#print axioms CubicXY.Heat.window_compare
#print axioms CubicXY.Heat.twist_loss
#print axioms CubicXY.Heat.colour_to_twist
#print axioms CubicXY.Heat.twist_remainder
#print axioms CubicXY.Heat.sector_infrared
#print axioms CubicXY.Heat.sector_peak
#print axioms CubicXY.Heat.ThermalSeq.peak_limit
#print axioms CubicXY.Heat.fixed_atom
#print axioms CubicXY.Heat.fixed_low_order
#print axioms CubicXY.Heat.plate_close
#print axioms CubicXY.Heat.rising_sum
#print axioms CubicXY.Heat.ThermalSeq.anchored_tail
#print axioms CubicXY.Heat.ThermalSeq.pole
#print axioms CubicXY.Heat.ThermalSeq.mixed
#print axioms CubicXY.Heat.ThermalSeq.stiff_lower
#print axioms CubicXY.Heat.ThermalSeq.rigid
#print axioms CubicXY.Heat.low_transport
#print axioms CubicXY.Heat.blocks_apply
#print axioms CubicXY.Heat.block_phase
#print axioms CubicXY.Heat.block_positive
#print axioms CubicXY.Heat.switched_ok
#print axioms CubicXY.Heat.switched_entropy
#print axioms CubicXY.Heat.PairInvariant.at_limit
#print axioms CubicXY.Heat.switched_forward
#print axioms CubicXY.Heat.switched_backward
#print axioms CubicXY.Heat.cold_real_all
#print axioms CubicXY.Heat.reflect_cold
#print axioms CubicXY.Heat.reflect_hot
#print axioms CubicXY.Heat.hot_floor
#print axioms CubicXY.Heat.cold_floor
#print axioms CubicXY.Heat.OptimalBoxes.reflect
#print axioms CubicXY.Heat.OptimalBoxes.two_step
#print axioms CubicXY.Heat.SpectrumAt.control
#print axioms CubicXY.Heat.OptimalBoxes.far
#print axioms CubicXY.Heat.Tracks.lower
#print axioms CubicXY.Heat.track_cold
#print axioms CubicXY.Heat.track_hot
#print axioms CubicXY.Heat.selected_value
#print axioms CubicXY.Heat.Tracks.spatial
#print axioms CubicXY.Heat.cold_spatial
#print axioms CubicXY.Heat.hot_spatial
