import Probe

/-! Transitive axiom dependencies of all named theorems. -/

-- Probe/ActiveBands.lean
#print axioms Probe.no_other_gap
#print axioms Probe.no_four_active
#print axioms Probe.open_active

-- Probe/Advantage.lean
#print axioms Probe.penalty_nonneg
#print axioms Probe.loss_nonneg
#print axioms Probe.edge_criterion
#print axioms Probe.strict_each
#print axioms Probe.help_edge
#print axioms Probe.help_iff

-- Probe/Alone.lean
#print axioms Probe.axes
#print axioms Probe.solo_left
#print axioms Probe.solo_right
#print axioms Probe.edge_le
#print axioms Probe.other_trace
#print axioms Probe.solo_shadow
#print axioms Probe.unassisted

-- Probe/Answer.lean
#print axioms Probe.Data.top
#print axioms Probe.Data.strict_iff
#print axioms Probe.translate
#print axioms Probe.heavier
#print axioms Probe.solve
#print axioms Probe.settled
#print axioms Probe.beats_iff

-- Probe/Bands.lean
#print axioms Probe.band0
#print axioms Probe.band1
#print axioms Probe.band2
#print axioms Probe.band3
#print axioms Probe.exact_bands

-- Probe/Basic.lean
#print axioms Probe.Split.swap
#print axioms Probe.Split.mul
#print axioms Probe.pureL
#print axioms Probe.pureR
#print axioms Probe.top_unique
#print axioms Probe.root_sq
#print axioms Probe.rad_sq
#print axioms Probe.root_pos
#print axioms Probe.rad_pos
#print axioms Probe.mono_L
#print axioms Probe.mono_R
#print axioms Probe.rev_curve
#print axioms Probe.abs_product

-- Probe/Bath.lean
#print axioms Probe.damp_thermal
#print axioms Probe.damp_law
#print axioms Probe.Bath.laws
#print axioms Probe.damp_pop
#print axioms Probe.damp_quiet
#print axioms Probe.damp_amp
#print axioms Probe.damp_cut

-- Probe/Bow.lean
#print axioms Probe.cross_disc
#print axioms Probe.cross_bounds
#print axioms Probe.difference_four
#print axioms Probe.cross_error
#print axioms Probe.split_loss

-- Probe/Bridge.lean
#print axioms Probe.curvature_pos
#print axioms Probe.high_root
#print axioms Probe.low_root
#print axioms Probe.root_identity
#print axioms Probe.assist_corner
#print axioms Probe.corner_sq

-- Probe/Budget.lean
#print axioms Probe.premium_iff
#print axioms Probe.population_iff
#print axioms Probe.costs_only

-- Probe/Channel.lean
#print axioms Probe.columns
#print axioms Probe.lin_complement
#print axioms Probe.pay_affine
#print axioms Probe.bayes_convex

-- Probe/Cold.lean
#print axioms Probe.Bath.slope
#print axioms Probe.Bath.below
#print axioms Probe.Bath.above
#print axioms Probe.Bath.remove
#print axioms Probe.Bath.sorted
#print axioms Probe.Bath.gap

-- Probe/ComplexPair.lean
#print axioms Probe.phase_unit
#print axioms Probe.phase_match
#print axioms Probe.align_norm
#print axioms Probe.align_match
#print axioms Probe.aligned_link
#print axioms Probe.link_bound
#print axioms Probe.cone_of_pair
#print axioms Probe.Cone.pair_le

-- Probe/Cone.lean
#print axioms Probe.determinant
#print axioms Probe.cone_of_tests
#print axioms Probe.linear_pair
#print axioms Probe.Cone.normalize
#print axioms Probe.Cone.scale

-- Probe/Contacts.lean
#print axioms Probe.between
#print axioms Probe.meet_interval
#print axioms Probe.quiet_interval
#print axioms Probe.straight_bias
#print axioms Probe.straight_neg
#print axioms Probe.prior_bound
#print axioms Probe.Win.strict
#print axioms Probe.interior_bias

-- Probe/Cover.lean
#print axioms Probe.edge_rows
#print axioms Probe.edge_lines
#print axioms Probe.row_block
#print axioms Probe.quiet_block
#print axioms Probe.classify
#print axioms Probe.two_blocks

-- Probe/Disk.lean
#print axioms Probe.hypotenuse
#print axioms Probe.disk_cauchy
#print axioms Probe.Cone.disk
#print axioms Probe.Cone.bound
#print axioms Probe.sign_choice
#print axioms Probe.scalar_cone
#print axioms Probe.radial_cone
#print axioms Probe.support_attained

-- Probe/Drift.lean
#print axioms Probe.lin_bound
#print axioms Probe.lin_close
#print axioms Probe.prob_joint
#print axioms Probe.pop_error
#print axioms Probe.amp_cap
#print axioms Probe.mix_gate
#print axioms Probe.zz_close
#print axioms Probe.uniform_margin

-- Probe/Envelope.lean
#print axioms Probe.row_abs
#print axioms Probe.strategy_straight
#print axioms Probe.lin_slope
#print axioms Probe.lin_reverse
#print axioms Probe.domination
#print axioms Probe.row_between
#print axioms Probe.dominant_row

-- Probe/Factor.lean
#print axioms Probe.outer_factor
#print axioms Probe.outer_positive
#print axioms Probe.bendL_factor
#print axioms Probe.bendL_positive
#print axioms Probe.bendR_factor
#print axioms Probe.bendR_positive

-- Probe/Fixture.lean
#print axioms Probe.regression_maps
#print axioms Probe.response_spec
#print axioms Probe.regression_bias
#print axioms Probe.regression_diamond

-- Probe/Flags.lean
#print axioms Probe.fixed_solo
#print axioms Probe.Flags.linear
#print axioms Probe.basis_flags
#print axioms Probe.match_blocks

-- Probe/Frame.lean
#print axioms Probe.Split.xle
#print axioms Probe.Split.yle
#print axioms Probe.bayes_cap
#print axioms Probe.experiment_frame
#print axioms Probe.Split.transfer_nonneg
#print axioms Probe.Split.transfer_bound
#print axioms Probe.arc_pos
#print axioms Probe.Frame.bounds
#print axioms Probe.arc_square
#print axioms Probe.arc_live

-- Probe/Gain.lean
#print axioms Probe.Active.pivot_bound
#print axioms Probe.Active.pivot_pos
#print axioms Probe.disc_expand
#print axioms Probe.Active.disc_bound
#print axioms Probe.Active.disc_pos
#print axioms Probe.Active.denom_pos
#print axioms Probe.Active.gain_pos
#print axioms Probe.Active.gain_spec
#print axioms Probe.Active.identity

-- Probe/Gate.lean
#print axioms Probe.line_formula
#print axioms Probe.Bath.orientation
#print axioms Probe.Bath.late
#print axioms Probe.Bath.loss_form
#print axioms Probe.Bath.free

-- Probe/Hermitian.lean
#print axioms Probe.Feasible.marginal
#print axioms Probe.Feasible.compress
#print axioms Probe.sparse_feasible

-- Probe/Holes.lean
#print axioms Probe.Bath.pos
#print axioms Probe.Bath.squares
#print axioms Probe.Bath.flow
#print axioms Probe.Bath.positions
#print axioms Probe.Bath.first_zero
#print axioms Probe.Bath.last_zero
#print axioms Probe.Bath.character
#print axioms Probe.Bath.last_inside
#print axioms Probe.Bath.factor
#print axioms Probe.Bath.transition

-- Probe/Match.lean
#print axioms Probe.zero_match
#print axioms Probe.quiet_match
#print axioms Probe.classical_match

-- Probe/Open.lean
#print axioms Probe.margin_continuous
#print axioms Probe.win_open
#print axioms Probe.localized

-- Probe/Optimize.lean
#print axioms Probe.Data.base
#print axioms Probe.Data.zero
#print axioms Probe.Data.gap_eq
#print axioms Probe.Data.upper
#print axioms Probe.Data.equality
#print axioms Probe.balance
#print axioms Probe.Data.active_top

-- Probe/Orbit.lean
#print axioms Probe.operational
#print axioms Probe.win_edge
#print axioms Probe.win_test
#print axioms Probe.endpoints_bound
#print axioms Probe.flat
#print axioms Probe.extreme_zero
#print axioms Probe.extreme_one

-- Probe/Ordered.lean
#print axioms Probe.closed_penalty
#print axioms Probe.tied_cost
#print axioms Probe.before_jump
#print axioms Probe.after_jump

-- Probe/Phase.lean
#print axioms Probe.neighbors
#print axioms Probe.Bath.local_free
#print axioms Probe.Bath.blocked
#print axioms Probe.Bath.free_count
#print axioms Probe.Bath.diagram

-- Probe/Physical.lean
#print axioms Probe.readout_le
#print axioms Probe.readout_attained
#print axioms Probe.mono_support
#print axioms Probe.support_corner

-- Probe/Pieces.lean
#print axioms Probe.part0
#print axioms Probe.part1
#print axioms Probe.part2
#print axioms Probe.part3
#print axioms Probe.part4
#print axioms Probe.part5

-- Probe/Point.lean
#print axioms Probe.half_difference
#print axioms Probe.diff_abs
#print axioms Probe.arc_gap
#print axioms Probe.arc_exact
#print axioms Probe.contrast_gap
#print axioms Probe.trace_gap
#print axioms Probe.point_gap

-- Probe/Prior.lean
#print axioms Probe.cut_quad
#print axioms Probe.cap_positive
#print axioms Probe.chord_cut
#print axioms Probe.connected_cut
#print axioms Probe.cancelled

-- Probe/Record.lean
#print axioms Probe.bonus_nonneg
#print axioms Probe.bonus_pos
#print axioms Probe.reserve
#print axioms Probe.leaf_line
#print axioms Probe.flag_linear
#print axioms Probe.flag_contact
#print axioms Probe.flag_gap

-- Probe/Reduction.lean
#print axioms Probe.Feasible.upper
#print axioms Probe.attain_scalar
#print axioms Probe.fixed_attained
#print axioms Probe.full_sdp
#print axioms Probe.SDP.unique

-- Probe/Roots.lean
#print axioms Probe.integer_box
#print axioms Probe.box1
#print axioms Probe.x1_range
#print axioms Probe.x6_range
#print axioms Probe.box2
#print axioms Probe.x2_range
#print axioms Probe.x3_range
#print axioms Probe.box4
#print axioms Probe.x4_range
#print axioms Probe.x5_range

-- Probe/Scale.lean
#print axioms Probe.peak_eq
#print axioms Probe.Cone.zero_left
#print axioms Probe.Cone.zero_right
#print axioms Probe.weighted_le
#print axioms Probe.Cone.upper
#print axioms Probe.choose_pair

-- Probe/Side.lean
#print axioms Probe.anchor_pos
#print axioms Probe.Bath.pole
#print axioms Probe.Bath.hit
#print axioms Probe.Bath.touch_lt
#print axioms Probe.Bath.early
#print axioms Probe.Bath.away
#print axioms Probe.Bath.early_win

-- Probe/Single.lean
#print axioms Probe.single_exact

-- Probe/Solo.lean
#print axioms Probe.solo_branches
#print axioms Probe.control_trace
#print axioms Probe.control_shift
#print axioms Probe.contrast_strict

-- Probe/Stable.lean
#print axioms Probe.win_persists
#print axioms Probe.tie_persists
#print axioms Probe.robust_three
#print axioms Probe.self_close
#print axioms Probe.sharp_three

-- Probe/Tangent.lean
#print axioms Probe.Active.smaller
#print axioms Probe.Active.middle_pos
#print axioms Probe.Active.contact
#print axioms Probe.support_identity
#print axioms Probe.Contact.square

-- Probe/Thermal.lean
#print axioms Probe.thermal_law
#print axioms Probe.hot_form
#print axioms Probe.cold_form
#print axioms Probe.hot_law
#print axioms Probe.cold_law
#print axioms Probe.a_test
#print axioms Probe.b_test
#print axioms Probe.c_test
#print axioms Probe.d_test
#print axioms Probe.z_test
#print axioms Probe.never_quiet
#print axioms Probe.thermal_margin

-- Probe/Three.lean
#print axioms Probe.Blocks.separate
#print axioms Probe.at_most_three

-- Probe/Transition.lean
#print axioms Probe.around
#print axioms Probe.Bath.missing
#print axioms Probe.Bath.right_pair
#print axioms Probe.Bath.two
#print axioms Probe.Bath.more
#print axioms Probe.Bath.count
#print axioms Probe.Bath.classification

-- Probe/Variation.lean
#print axioms Probe.Near.maximal
#print axioms Probe.Near.add
#print axioms Probe.Near.sub
#print axioms Probe.Near.mul
#print axioms Probe.Near.half
#print axioms Probe.Joint.mag
#print axioms Probe.Joint.product
#print axioms Probe.Joint.cost
#print axioms Probe.penalty_max
#print axioms Probe.margin_error

-- Probe/Warm.lean
#print axioms Probe.Bath.late_free
#print axioms Probe.between_affine
#print axioms Probe.straights
#print axioms Probe.Bath.same
