import Sky

/-! Transitive axiom dependencies of all named theorems. -/

-- Sky/Amplify.lean
#print axioms Sky.amplification
#print axioms Sky.amplify
#print axioms Sky.sharp

-- Sky/Anchor.lean
#print axioms Sky.midpoint_abs
#print axioms Sky.to_midpoint
#print axioms Sky.anchor

-- Sky/Arc.lean
#print axioms Sky.normD_pos
#print axioms Sky.arc_dot
#print axioms Sky.reach_pos
#print axioms Sky.arc_close
#print axioms Sky.arc_range

-- Sky/Basic.lean
#print axioms Sky.ip_self
#print axioms Sky.ip_symm
#print axioms Sky.Offset.lt
#print axioms Sky.Offset.same
#print axioms Sky.Offset.cross
#print axioms Sky.Offset.close
#print axioms Sky.transverse

-- Sky/Bessel.lean
#print axioms Sky.major_nonneg
#print axioms Sky.major_ratio
#print axioms Sky.major_summable
#print axioms Sky.d_bound
#print axioms Sky.differential
#print axioms Sky.d_cont
#print axioms Sky.d_at
#print axioms Sky.spherical_derivative

-- Sky/Blocks.lean
#print axioms Sky.block_nec
#print axioms Sky.walsh
#print axioms Sky.block_suff
#print axioms Sky.block_iff
#print axioms Sky.load_iff
#print axioms Sky.contrast_bound

-- Sky/Broad.lean
#print axioms Sky.oneLine_cont
#print axioms Sky.testLine_cont
#print axioms Sky.testLine_negative
#print axioms Sky.open_test
#print axioms Sky.broadband

-- Sky/Certificate.lean
#print axioms Sky.denominator_pos
#print axioms Sky.angular_exact
#print axioms Sky.total_negative

-- Sky/Clip.lean
#print axioms Sky.clip_ok
#print axioms Sky.excess_lower
#print axioms Sky.clip_error
#print axioms Sky.diamond
#print axioms Sky.mean_error

-- Sky/Cloud.lean
#print axioms Sky.centroid
#print axioms Sky.Cloud.lower
#print axioms Sky.Cloud.factor
#print axioms Sky.Cloud.universal
#print axioms Sky.Cloud.weighted_safe

-- Sky/Degree.lean
#print axioms Sky.leg_pair
#print axioms Sky.angular_poly

-- Sky/Distinct.lean
#print axioms Sky.decode
#print axioms Sky.distinct_tiles

-- Sky/Features.lean
#print axioms Sky.gram_expand
#print axioms Sky.gram_positive
#print axioms Sky.product_features
#print axioms Sky.positive_add
#print axioms Sky.taper_positive

-- Sky/Harmonic.lean
#print axioms Sky.angular_cont
#print axioms Sky.restrict_terms
#print axioms Sky.split_sum
#print axioms Sky.chosen_offset
#print axioms Sky.exact_dots

-- Sky/Instability.lean
#print axioms Sky.line_family
#print axioms Sky.arbitrary_load
#print axioms Sky.fixed_cost
#print axioms Sky.certificate_cost

-- Sky/Interpolate.lean
#print axioms Sky.prediction

-- Sky/Jump.lean
#print axioms Sky.cost_formula
#print axioms Sky.negative
#print axioms Sky.at_limit
#print axioms Sky.continuous_signal
#print axioms Sky.choose_orientation
#print axioms Sky.split_negative
#print axioms Sky.jump_forbids

-- Sky/Legendre.lean
#print axioms Sky.leg_one
#print axioms Sky.leg_cont
#print axioms Sky.base_pos
#print axioms Sky.legDen_pos
#print axioms Sky.leg_step_eq
#print axioms Sky.leg_exact

-- Sky/March.lean
#print axioms Sky.march_step
#print axioms Sky.march
#print axioms Sky.rigidity

-- Sky/Mass.lean
#print axioms Sky.noise_nonneg
#print axioms Sky.budget_nonneg
#print axioms Sky.mass_nonneg
#print axioms Sky.weighted
#print axioms Sky.weighted_total
#print axioms Sky.basic_total
#print axioms Sky.bil_variation

-- Sky/Neighborhood.lean
#print axioms Sky.sheet_cont
#print axioms Sky.sheet_op_cont
#print axioms Sky.coupling_cont
#print axioms Sky.good_square
#print axioms Sky.pick

-- Sky/Nested.lean
#print axioms Sky.centered
#print axioms Sky.row_gap
#print axioms Sky.half_diameter
#print axioms Sky.nested_bound
#print axioms Sky.nested_threshold
#print axioms Sky.nested_jump

-- Sky/Pair.lean
#print axioms Sky.left_left
#print axioms Sky.right_right
#print axioms Sky.left_right
#print axioms Sky.right_left
#print axioms Sky.tile_balanced
#print axioms Sky.sheet_flip
#print axioms Sky.sheet_both
#print axioms Sky.tile_eq
#print axioms Sky.sheet_diag
#print axioms Sky.diag_values
#print axioms Sky.coupling_diag

-- Sky/Panel.lean
#print axioms Sky.zero_row
#print axioms Sky.row_congr
#print axioms Sky.propagate

-- Sky/Partial.lean
#print axioms Sky.frac_den
#print axioms Sky.frac_step
#print axioms Sky.frac_sum
#print axioms Sky.amplitudeDen_pos
#print axioms Sky.truncation
#print axioms Sky.series_error

-- Sky/Precision.lean
#print axioms Sky.pair_squares
#print axioms Sky.Cloud.product_safe

-- Sky/Rational.lean
#print axioms Sky.deval
#print axioms Sky.neval
#print axioms Sky.dd
#print axioms Sky.nd
#print axioms Sky.lift_bound
#print axioms Sky.lift_eval

-- Sky/Repair.lean
#print axioms Sky.radius_nec
#print axioms Sky.radius_suff
#print axioms Sky.radius_iff
#print axioms Sky.joint_frontier

-- Sky/Rigidity.lean
#print axioms Sky.finite_rigidity
#print axioms Sky.finite_witness
#print axioms Sky.switch_witness
#print axioms Sky.plateau_witness

-- Sky/Rounding.lean
#print axioms Sky.signed_square
#print axioms Sky.round_up
#print axioms Sky.round_real

-- Sky/Series.lean
#print axioms Sky.odd_pos
#print axioms Sky.factor_pos
#print axioms Sky.rise_pos
#print axioms Sky.atom_norm
#print axioms Sky.term_ratio
#print axioms Sky.converges
#print axioms Sky.remainder_norm

-- Sky/Taper.lean
#print axioms Sky.mask_total
#print axioms Sky.mask_half
#print axioms Sky.retain_iff
#print axioms Sky.mask_unique

-- Sky/Witness.lean
#print axioms Sky.charge_valid
#print axioms Sky.total_valid
#print axioms Sky.analytic_signal
#print axioms Sky.normalized_negative
#print axioms Sky.verified_signal
#print axioms Sky.witness
#print axioms Sky.invalid
#print axioms Sky.perturbed
