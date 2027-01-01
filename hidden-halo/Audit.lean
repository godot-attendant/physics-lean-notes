import Halo

/-! Transitive axiom dependencies of all named theorems. -/

-- Halo/Angular.lean
#print axioms Halo.angle_le
#print axioms Halo.angle_sq
#print axioms Halo.move_positive
#print axioms Halo.move_inside
#print axioms Halo.source_positive
#print axioms Halo.move_deriv
#print axioms Halo.angular_identity
#print axioms Halo.angular_subst
#print axioms Halo.angular_weight

-- Halo/Annulus.lean
#print axioms Halo.Cell.member
#print axioms Halo.Cell.low
#print axioms Halo.Cell.high
#print axioms Halo.Cell.lim
#print axioms Halo.near_plateau
#print axioms Halo.far_plateau
#print axioms Halo.point_bounds
#print axioms Halo.annular_mono
#print axioms Halo.annular_pos
#print axioms Halo.annular_cut
#print axioms Halo.near_value
#print axioms Halo.far_value
#print axioms Halo.annular_interval

-- Halo/Aperture.lean
#print axioms Halo.window
#print axioms Halo.dominates
#print axioms Halo.no_detector_limit
#print axioms Halo.mass_decision
#print axioms Halo.detector_positive
#print axioms Halo.detector_envelopes
#print axioms Halo.detector_interval
#print axioms Halo.tracer_decision
#print axioms Halo.hidden_tracer

-- Halo/Band.lean
#print axioms Halo.cut_lip
#print axioms Halo.cut_mono
#print axioms Halo.cut_mul
#print axioms Halo.cut_in
#print axioms Halo.cut_lower
#print axioms Halo.cut_upper
#print axioms Halo.cut_sign
#print axioms Halo.profile_max
#print axioms Halo.profile_min
#print axioms Halo.clip_in
#print axioms Halo.clip_profile
#print axioms Halo.level_profile
#print axioms Halo.between_blend

-- Halo/BandRange.lean
#print axioms Halo.clipped_sign
#print axioms Halo.band_low
#print axioms Halo.band_high
#print axioms Halo.band_at_floor
#print axioms Halo.band_endpoints
#print axioms Halo.band_domain
#print axioms Halo.band_region

-- Halo/Basic.lean
#print axioms Halo.zero_unit
#print axioms Halo.one_unit
#print axioms Halo.Profile.pos
#print axioms Halo.Profile.floor
#print axioms Halo.Profile.radial
#print axioms Halo.Profile.wing
#print axioms Halo.Profile.crossing
#print axioms Halo.cap_positive
#print axioms Halo.cap_at_least
#print axioms Halo.flat

-- Halo/Bias.lean
#print axioms Halo.flatW
#print axioms Halo.cont_y
#print axioms Halo.mean_y
#print axioms Halo.first_const
#print axioms Halo.delta_cont
#print axioms Halo.bias_decomp
#print axioms Halo.local_bias
#print axioms Halo.bias_upper
#print axioms Halo.bias_lower

-- Halo/Blend.lean
#print axioms Halo.blend_profile
#print axioms Halo.blend_first
#print axioms Halo.blend_second
#print axioms Halo.blend_hits
#print axioms Halo.fill_interval

-- Halo/ClipPath.lean
#print axioms Halo.low_path
#print axioms Halo.high_path
#print axioms Halo.endpoint_level
#print axioms Halo.endpoint_scaled
#print axioms Halo.erase_outer
#print axioms Halo.scaled_dense
#print axioms Halo.find_level
#print axioms Halo.find_plate

-- Halo/Compare.lean
#print axioms Halo.lower_sign
#print axioms Halo.upper_left
#print axioms Halo.upper_right
#print axioms Halo.upper_sign
#print axioms Halo.low_stable
#print axioms Halo.high_stable

-- Halo/Data.lean
#print axioms Halo.roof_profile
#print axioms Halo.roof_contact
#print axioms Halo.measured_band
#print axioms Halo.data_profiles
#print axioms Halo.data_iff
#print axioms Halo.data_realizable

-- Halo/Dense.lean
#print axioms Halo.dense_data
#print axioms Halo.dense_match
#print axioms Halo.unit_mass
#print axioms Halo.upper_bound
#print axioms Halo.light_bounds

-- Halo/Domain.lean
#print axioms Halo.concentrated_scale
#print axioms Halo.maximal_profile
#print axioms Halo.mass_domain
#print axioms Halo.below_three
#print axioms Halo.diffuse_scale
#print axioms Halo.diffuse_data
#print axioms Halo.allowed_iff
#print axioms Halo.lower_bound

-- Halo/Formula.lean
#print axioms Halo.shelf_mass
#print axioms Halo.shelf_light
#print axioms Halo.diffuse_formula
#print axioms Halo.concentrated_formula
#print axioms Halo.flat_formula

-- Halo/Grid.lean
#print axioms Halo.bottom_pos
#print axioms Halo.bottom_top
#print axioms Halo.shell_identity
#print axioms Halo.step_guarantee
#print axioms Halo.step_failure
#print axioms Halo.optimal_step
#print axioms Halo.one_percent

-- Halo/Integrate.lean
#print axioms Halo.constant_part
#print axioms Halo.part_congr
#print axioms Halo.three_parts
#print axioms Halo.wing_mass
#print axioms Halo.inv_sq_integral
#print axioms Halo.wing_light

-- Halo/Kernel.lean
#print axioms Halo.Exterior.child
#print axioms Halo.Exterior.square
#print axioms Halo.kernel_denom
#print axioms Halo.kernel_cont
#print axioms Halo.perspective_cont
#print axioms Halo.omega_zero
#print axioms Halo.integrate_simple
#print axioms Halo.omega_control
#print axioms Halo.omega_floor
#print axioms Halo.perspective_response
#print axioms Halo.detector_response

-- Halo/Minimax.lean
#print axioms Halo.risk_nn
#print axioms Halo.risk_lt_one
#print axioms Halo.left_contact
#print axioms Halo.right_contact
#print axioms Halo.center_bound
#print axioms Halo.contact_lower
#print axioms Halo.unique_center
#print axioms Halo.certificate

-- Halo/Moment.lean
#print axioms Halo.volume_response
#print axioms Halo.integrable
#print axioms Halo.first_nonneg
#print axioms Halo.deviation_nn
#print axioms Halo.first_mono
#print axioms Halo.first_add
#print axioms Halo.first_scale
#print axioms Halo.compared

-- Halo/Parameters.lean
#print axioms Halo.broad_match
#print axioms Halo.narrow_match
#print axioms Halo.scale_k
#print axioms Halo.weighted_limits
#print axioms Halo.broad_end
#print axioms Halo.narrow_end

-- Halo/Peak.lean
#print axioms Halo.peak_range
#print axioms Halo.peak_eq
#print axioms Halo.peak_identity
#print axioms Halo.line_pos
#print axioms Halo.width_range
#print axioms Halo.contrast_form
#print axioms Halo.worst_domain
#print axioms Halo.gap_formula

-- Halo/PeakRisk.lean
#print axioms Halo.risk_mono
#print axioms Halo.worst_valid
#print axioms Halo.risk_max
#print axioms Halo.peak_witness

-- Halo/Query.lean
#print axioms Halo.exterior_chord
#print axioms Halo.same_output
#print axioms Halo.min_positive
#print axioms Halo.hidden_risk
#print axioms Halo.sharp_strategy
#print axioms Halo.example_hidden

-- Halo/Range.lean
#print axioms Halo.Profile.weaken
#print axioms Halo.low_iff
#print axioms Halo.effective_cap
#print axioms Halo.realizable
#print axioms Halo.exact_region
#print axioms Halo.min_le_max
#print axioms Halo.saturated
#print axioms Halo.no_finite_limit

-- Halo/Recovery.lean
#print axioms Halo.fits_iff
#print axioms Halo.observations_possible
#print axioms Halo.recovery
#print axioms Halo.detector_recovery

-- Halo/Rigid.lean
#print axioms Halo.uniqueness_at
#print axioms Halo.uniqueness
#print axioms Halo.lower_unique
#print axioms Halo.upper_unique
#print axioms Halo.lower_weighted_unique

-- Halo/Shelf.lean
#print axioms Halo.Scales.amid
#print axioms Halo.Scales.bmid
#print axioms Halo.Scales.positive
#print axioms Halo.plateau
#print axioms Halo.middle
#print axioms Halo.outer_part
#print axioms Halo.shelf_decreases
#print axioms Halo.shelf_bound
#print axioms Halo.ratio_mono
#print axioms Halo.scaled_shelf
#print axioms Halo.shelf_profile

-- Halo/Spacing.lean
#print axioms Halo.Tolerance.den
#print axioms Halo.Tolerance.plus
#print axioms Halo.Tolerance.minus
#print axioms Halo.adversary_gt
#print axioms Halo.adversary_product
#print axioms Halo.slope_adversary
#print axioms Halo.critical_identity
#print axioms Halo.critical_zero
#print axioms Halo.critical_nonneg
#print axioms Halo.sufficient_slack
#print axioms Halo.adversary_compatible
#print axioms Halo.adversary_fails

-- Halo/Tracer.lean
#print axioms Halo.broad_solution
#print axioms Halo.narrow_solution
#print axioms Halo.upper_solution
#print axioms Halo.weighted_envelopes
#print axioms Halo.tracer_region
#print axioms Halo.tracer_domain

-- Halo/Weighted.lean
#print axioms Halo.radial_response
#print axioms Halo.move_shell
#print axioms Halo.first_congr
#print axioms Halo.bound_diff
#print axioms Halo.param_cont
#print axioms Halo.min_lip
#print axioms Halo.broad_cont
#print axioms Halo.narrow_cont
