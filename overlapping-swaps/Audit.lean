import Alloy

/-! Transitive axiom dependencies of all named theorems. -/

-- Alloy/Adaptive.lean
#print axioms Alloy.clipped
#print axioms Alloy.smooth_screen

-- Alloy/Batch.lean
#print axioms Alloy.batch_heat
#print axioms Alloy.weighted_solo
#print axioms Alloy.weighted_pair

-- Alloy/Bounds.lean
#print axioms Alloy.regular_row
#print axioms Alloy.met_regular
#print axioms Alloy.cross_bound
#print axioms Alloy.minimum_sum
#print axioms Alloy.all_lower
#print axioms Alloy.simultaneous_valid

-- Alloy/Budget.lean
#print axioms Alloy.interval_iff
#print axioms Alloy.budget_iff

-- Alloy/Calibration.lean
#print axioms Alloy.calibrated_obstruction

-- Alloy/Common.lean
#print axioms Alloy.sparse_row
#print axioms Alloy.common_valid
#print axioms Alloy.flat_detailed
#print axioms Alloy.common_upper
#print axioms Alloy.common_extremal
#print axioms Alloy.exclusive_exact

-- Alloy/Embedding.lean
#print axioms Alloy.single_cell
#print axioms Alloy.mixed_affine
#print axioms Alloy.mixed_zero
#print axioms Alloy.mixed_control
#print axioms Alloy.cluster_control

-- Alloy/Escape.lean
#print axioms Alloy.rectangle_step
#print axioms Alloy.last_face
#print axioms Alloy.finite_escape
#print axioms Alloy.base_zero

-- Alloy/Expansion.lean
#print axioms Alloy.expectation
#print axioms Alloy.expectation_at
#print axioms Alloy.heating_batch

-- Alloy/Heating.lean
#print axioms Alloy.factor_energy
#print axioms Alloy.gibbs_pos
#print axioms Alloy.mixed_weight
#print axioms Alloy.heat
#print axioms Alloy.no_heat
#print axioms Alloy.heat_nonneg
#print axioms Alloy.positive_mixture

-- Alloy/Impossibility.lean
#print axioms Alloy.two_odds_zero
#print axioms Alloy.local_feasible
#print axioms Alloy.known_odds
#print axioms Alloy.informed_exact

-- Alloy/Independent.lean
#print axioms Alloy.coin_prob
#print axioms Alloy.coin_formula
#print axioms Alloy.coin_le
#print axioms Alloy.le_coin
#print axioms Alloy.coin_eq
#print axioms Alloy.ind_factor

-- Alloy/Layers.lean
#print axioms Alloy.high_step
#print axioms Alloy.layer_zero
#print axioms Alloy.layer_control
#print axioms Alloy.cross_control
#print axioms Alloy.bridge
#print axioms Alloy.boundary
#print axioms Alloy.high_cap

-- Alloy/Odds.lean
#print axioms Alloy.bill
#print axioms Alloy.deficit_cap
#print axioms Alloy.coin_scaled
#print axioms Alloy.floor_bound

-- Alloy/Optimum.lean
#print axioms Alloy.blind_width
#print axioms Alloy.upper_price
#print axioms Alloy.lower_price
#print axioms Alloy.optimal_at_limit

-- Alloy/Orbit.lean
#print axioms Alloy.solo_cancel
#print axioms Alloy.sum_around
#print axioms Alloy.around_eq
#print axioms Alloy.aggregate
#print axioms Alloy.aggregate_sign

-- Alloy/Parity.lean
#print axioms Alloy.odd_net
#print axioms Alloy.parity_cooling
#print axioms Alloy.parity_balanced
#print axioms Alloy.parity_heating

-- Alloy/Paths.lean
#print axioms Alloy.path_sum
#print axioms Alloy.self_score
#print axioms Alloy.scores_le
#print axioms Alloy.envelope_inside
#print axioms Alloy.envelope_respects
#print axioms Alloy.paths_iff
#print axioms Alloy.minimal_envelope

-- Alloy/Query.lean
#print axioms Alloy.query_lower
#print axioms Alloy.common_mass
#print axioms Alloy.queried_mass
#print axioms Alloy.shared_valid
#print axioms Alloy.residual_valid
#print axioms Alloy.split_row
#print axioms Alloy.below_row
#print axioms Alloy.query_attained

-- Alloy/Rates.lean
#print axioms Alloy.band_fits
#print axioms Alloy.tight_band
#print axioms Alloy.tight_stationary
#print axioms Alloy.tight_detailed
#print axioms Alloy.stationary_iff
#print axioms Alloy.reversible_iff

-- Alloy/Realization.lean
#print axioms Alloy.embedding_table
#print axioms Alloy.mixed_parameter
#print axioms Alloy.all_energies
#print axioms Alloy.all_weights
#print axioms Alloy.gibbs_band

-- Alloy/Rectangle.lean
#print axioms Alloy.shift_inner
#print axioms Alloy.shift_outer
#print axioms Alloy.mass_start
#print axioms Alloy.mass_shift
#print axioms Alloy.iterate_bound
#print axioms Alloy.escape_bound

-- Alloy/Reserve.lean
#print axioms Alloy.safe_iff
#print axioms Alloy.cap_symm
#print axioms Alloy.flipX
#print axioms Alloy.flipD
#print axioms Alloy.flipY
#print axioms Alloy.cap_two
#print axioms Alloy.cap_far
#print axioms Alloy.coin_reserve

-- Alloy/Rules.lean
#print axioms Alloy.cap
#print axioms Alloy.control
#print axioms Alloy.control_zero

-- Alloy/Screen.lean
#print axioms Alloy.star_inside
#print axioms Alloy.endpoints_ordered
#print axioms Alloy.star_valid
#print axioms Alloy.joint_mono
#print axioms Alloy.star_screen

-- Alloy/Sign.lean
#print axioms Alloy.strict_sum
#print axioms Alloy.negative_bias
#print axioms Alloy.positive_bias
#print axioms Alloy.independent_exact_iff

-- Alloy/Smoothed.lean
#print axioms Alloy.reserve_deficit
#print axioms Alloy.smooth_valid

-- Alloy/Square.lean
#print axioms Alloy.Four.floor_le
#print axioms Alloy.Four.le_floor
#print axioms Alloy.Four.Pos.floor_pos
#print axioms Alloy.Four.Pos.total_pos
#print axioms Alloy.row_valid
#print axioms Alloy.row_mass
#print axioms Alloy.row_unique
#print axioms Alloy.inflow
#print axioms Alloy.balance_iff
#print axioms Alloy.detailed_iff
#print axioms Alloy.Detailed.balanced

-- Alloy/Stability.lean
#print axioms Alloy.cap_changed
#print axioms Alloy.seen_iff
#print axioms Alloy.visible_upper
#print axioms Alloy.stable
#print axioms Alloy.visible_lower
#print axioms Alloy.reserve_width

-- Alloy/Star.lean
#print axioms Alloy.price_iff
#print axioms Alloy.normalization
#print axioms Alloy.price_scale

-- Alloy/Traffic.lean
#print axioms Alloy.fill_bounds
#print axioms Alloy.best_valid
#print axioms Alloy.best_balanced
#print axioms Alloy.best_total
#print axioms Alloy.traffic_cap
#print axioms Alloy.feasible_iff

-- Alloy/Volume.lean
#print axioms Alloy.cost_eq
#print axioms Alloy.sharp_peak
#print axioms Alloy.sharp_cost

-- Alloy/Window.lean
#print axioms Alloy.window_bounds
#print axioms Alloy.equal_star
#print axioms Alloy.broad_bound
#print axioms Alloy.vertex_bound
#print axioms Alloy.vertex_eq
#print axioms Alloy.narrow_bound
