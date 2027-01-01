import Lehmann

/-! Transitive axiom dependencies of all named theorems. -/

-- Lehmann/Basic.lean
#print axioms Lehmann.from_offset
#print axioms Lehmann.residual_weight
#print axioms Lehmann.mu_left
#print axioms Lehmann.mu_right
#print axioms Lehmann.regular
#print axioms Lehmann.Q_zero
#print axioms Lehmann.Q_green
#print axioms Lehmann.physical_residual

-- Lehmann/Bias.lean
#print axioms Lehmann.scale_bound
#print axioms Lehmann.symmetric_tilt
#print axioms Lehmann.harmonic_quad
#print axioms Lehmann.extrema_cancel
#print axioms Lehmann.edge_stencil
#print axioms Lehmann.bounded_stencil
#print axioms Lehmann.bias_bounds

-- Lehmann/Bracket.lean
#print axioms Lehmann.clear_of_bounds
#print axioms Lehmann.residual_signs
#print axioms Lehmann.unique_zero
#print axioms Lehmann.clear_restrict
#print axioms Lehmann.edge_clear
#print axioms Lehmann.phase_iff
#print axioms Lehmann.phase_sufficient
#print axioms Lehmann.exact_phases
#print axioms Lehmann.uniform_step

-- Lehmann/Difference.lean
#print axioms Lehmann.harmonic_pos
#print axioms Lehmann.harmonic_mono_l
#print axioms Lehmann.harmonic_flip
#print axioms Lehmann.harmonic_mono
#print axioms Lehmann.harmonic_le
#print axioms Lehmann.stencil_formula
#print axioms Lehmann.stencil_ceil
#print axioms Lehmann.fixed_moment_floor

-- Lehmann/Envelope.lean
#print axioms Lehmann.den_pos
#print axioms Lehmann.slack_nn
#print axioms Lehmann.chord_atom
#print axioms Lehmann.chord
#print axioms Lehmann.floor_poly
#print axioms Lehmann.edge_identity
#print axioms Lehmann.tilt_low
#print axioms Lehmann.tilt_high
#print axioms Lehmann.floor_at_right
#print axioms Lehmann.floor_at_left

-- Lehmann/Extremal.lean
#print axioms Lehmann.ends_finite
#print axioms Lehmann.realize
#print axioms Lehmann.same_moment

-- Lehmann/Gaps.lean
#print axioms Lehmann.first_gap
#print axioms Lehmann.large_gap
#print axioms Lehmann.avoid
#print axioms Lehmann.no_better_phases

-- Lehmann/Inference.lean
#print axioms Lehmann.mass_exists
#print axioms Lehmann.strict_tangent
#print axioms Lehmann.strict_bias
#print axioms Lehmann.infer
#print axioms Lehmann.ordering

-- Lehmann/Join.lean
#print axioms Lehmann.clip_iff
#print axioms Lehmann.skipped_distance
#print axioms Lehmann.worst_skip
#print axioms Lehmann.cap_excess
#print axioms Lehmann.endpoints_unique
#print axioms Lehmann.clip_covers

-- Lehmann/Observe.lean
#print axioms Lehmann.chord_recip
#print axioms Lehmann.concavity
#print axioms Lehmann.signs_complete
#print axioms Lehmann.noisy_signs
#print axioms Lehmann.measured_set

-- Lehmann/Pole.lean
#print axioms Lehmann.amp_pos
#print axioms Lehmann.retarded
#print axioms Lehmann.qp_factor
#print axioms Lehmann.qp_roots
#print axioms Lehmann.at_zero
#print axioms Lehmann.at_second
#print axioms Lehmann.fd_exact

-- Lehmann/Probability.lean
#print axioms Lehmann.phase_subset
#print axioms Lehmann.phase_interval
#print axioms Lehmann.measurable_phases
#print axioms Lehmann.phase_finite
#print axioms Lehmann.chance_bounds
#print axioms Lehmann.minimax_lower
#print axioms Lehmann.edge_probability
#print axioms Lehmann.minimax_attained

-- Lehmann/Recovery.lean
#print axioms Lehmann.distance_conditions
#print axioms Lehmann.recovery
#print axioms Lehmann.identification
#print axioms Lehmann.allowed_interval

-- Lehmann/Sharp.lean
#print axioms Lehmann.attain_if
#print axioms Lehmann.left_example
#print axioms Lehmann.right_example
#print axioms Lehmann.sharp_width
#print axioms Lehmann.all_phases_iff

-- Lehmann/Spans.lean
#print axioms Lehmann.spans_exist
#print axioms Lehmann.spans_unique
#print axioms Lehmann.factor
#print axioms Lehmann.left_cap
#print axioms Lehmann.right_cap
#print axioms Lehmann.left_guard
#print axioms Lehmann.right_guard
#print axioms Lehmann.Q_protected

-- Lehmann/Stagger.lean
#print axioms Lehmann.find_shift
#print axioms Lehmann.blocked_shift
#print axioms Lehmann.staggered_iff

-- Lehmann/Threshold.lean
#print axioms Lehmann.near_end_exists
#print axioms Lehmann.single_extreme
#print axioms Lehmann.attain_bias
#print axioms Lehmann.cutoff_iff
#print axioms Lehmann.cutoff_all
#print axioms Lehmann.gap_error

-- Lehmann/Upper.lean
#print axioms Lehmann.excess_pos
#print axioms Lehmann.tangent_atom
#print axioms Lehmann.tangent
#print axioms Lehmann.ceiling_mean
#print axioms Lehmann.tangent_sum
#print axioms Lehmann.symmetric_upper

-- Lehmann/Width.lean
#print axioms Lehmann.length_eq
#print axioms Lehmann.radius_spec
#print axioms Lehmann.spread_sum
#print axioms Lehmann.width_lower
#print axioms Lehmann.width_upper
#print axioms Lehmann.balanced_width

-- Lehmann/Witness.lean
#print axioms Lehmann.two_energies
#print axioms Lehmann.passes_filters
#print axioms Lehmann.retarded_witness
#print axioms Lehmann.cell_nodes
#print axioms Lehmann.half_open_seam
#print axioms Lehmann.isolated_rival
#print axioms Lehmann.outer_cap
