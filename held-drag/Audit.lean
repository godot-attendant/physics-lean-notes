import Impulse

/-! Transitive axiom dependencies of all named theorems. -/

-- Impulse/Basic.lean
#print axioms Impulse.dot_sym
#print axioms Impulse.dot_subL
#print axioms Impulse.dot_subR
#print axioms Impulse.dot_addL
#print axioms Impulse.dot_addR
#print axioms Impulse.dot_scaleL
#print axioms Impulse.dot_scaleR
#print axioms Impulse.norm_nonneg
#print axioms Impulse.norm_zero
#print axioms Impulse.norm_scale
#print axioms Impulse.norm_add
#print axioms Impulse.norm_sub

-- Impulse/Boundary.lean
#print axioms Impulse.Contrast.chosen
#print axioms Impulse.Contrast.factorization
#print axioms Impulse.Contrast.radius_pos
#print axioms Impulse.Contrast.gate
#print axioms Impulse.Contrast.minimizer
#print axioms Impulse.Contrast.edge
#print axioms Impulse.Contrast.outside

-- Impulse/Classification.lean
#print axioms Impulse.Principal.exact_band
#print axioms Impulse.Principal.cold_adverse
#print axioms Impulse.Principal.bounded_cold_iff
#print axioms Impulse.Principal.decay_cold_iff
#print axioms Impulse.Principal.upper_cold

-- Impulse/Cold.lean
#print axioms Impulse.Example.recurrence
#print axioms Impulse.Example.motion
#print axioms Impulse.Example.warm_fixed
#print axioms Impulse.Example.warm_growth
#print axioms Impulse.Example.empty_cache
#print axioms Impulse.Example.invariant
#print axioms Impulse.Example.cold_value
#print axioms Impulse.Example.detected
#print axioms Impulse.Example.cold_growth
#print axioms Impulse.Example.pair_growth
#print axioms Impulse.Example.unbounded

-- Impulse/Contrast.lean
#print axioms Impulse.Contrast.identity
#print axioms Impulse.Contrast.determinant
#print axioms Impulse.Contrast.left_square
#print axioms Impulse.Contrast.right_square
#print axioms Impulse.Contrast.det_pos
#print axioms Impulse.Contrast.diag_pos
#print axioms Impulse.Contrast.nonnegative
#print axioms Impulse.Contrast.dissipates
#print axioms Impulse.Contrast.ledger
#print axioms Impulse.Contrast.endpoint
#print axioms Impulse.Contrast.interior

-- Impulse/Criteria.lean
#print axioms Impulse.Contrast.coeff_pos
#print axioms Impulse.Contrast.control
#print axioms Impulse.Contrast.monotone_storage
#print axioms Impulse.Contrast.bounded_iff
#print axioms Impulse.Contrast.decay_iff

-- Impulse/Decay.lean
#print axioms Impulse.Contrast.sum_norm
#print axioms Impulse.Contrast.observe
#print axioms Impulse.Contrast.ratio_pos
#print axioms Impulse.Contrast.factor_pos
#print axioms Impulse.Contrast.estimate
#print axioms Impulse.Contrast.rate_interval
#print axioms Impulse.Contrast.pair
#print axioms Impulse.Contrast.exponential

-- Impulse/Fresh.lean
#print axioms Impulse.Fresh.reconstructed
#print axioms Impulse.Fresh.one
#print axioms Impulse.Fresh.exact
#print axioms Impulse.Fresh.contraction
#print axioms Impulse.Fresh.corrected

-- Impulse/Frozen.lean
#print axioms Impulse.Frozen.add
#print axioms Impulse.Frozen.split
#print axioms Impulse.Frozen.eigenspace
#print axioms Impulse.Frozen.relax
#print axioms Impulse.Frozen.fixed

-- Impulse/Limit.lean
#print axioms Impulse.perturb
#print axioms Impulse.divergence

-- Impulse/Median.lean
#print axioms Impulse.Median.triangular
#print axioms Impulse.Median.skew
#print axioms Impulse.Median.exists_pivot
#print axioms Impulse.Median.positive_width

-- Impulse/Minimax.lean
#print axioms Impulse.Median.raw_moment
#print axioms Impulse.Median.weight
#print axioms Impulse.Median.raw_sum
#print axioms Impulse.Median.correct
#print axioms Impulse.Median.capped
#print axioms Impulse.Median.lower
#print axioms Impulse.Median.optimal

-- Impulse/Moments.lean
#print axioms Impulse.Repair.drift_step
#print axioms Impulse.Repair.shift_step
#print axioms Impulse.Repair.velocity
#print axioms Impulse.Repair.position
#print axioms Impulse.Repair.moments
#print axioms Impulse.Repair.body_eq
#print axioms Impulse.Repair.endpoint
#print axioms Impulse.Repair.first_drift
#print axioms Impulse.Repair.too_short

-- Impulse/Observables.lean
#print axioms Impulse.Observables.majorizes
#print axioms Impulse.Observables.gain_bound
#print axioms Impulse.Observables.recovers
#print axioms Impulse.Observables.bounded_of
#print axioms Impulse.Observables.vanishes_of
#print axioms Impulse.Observables.equivalent
#print axioms Impulse.Observables.fluid_identity

-- Impulse/Orbit.lean
#print axioms Impulse.Orbit.spin_norm
#print axioms Impulse.Orbit.spin_dot
#print axioms Impulse.Orbit.spin_diff
#print axioms Impulse.Orbit.step_y
#print axioms Impulse.Orbit.dynamics
#print axioms Impulse.Orbit.axis_norm
#print axioms Impulse.Orbit.x_norm
#print axioms Impulse.Orbit.y_norm
#print axioms Impulse.Orbit.sample_norm
#print axioms Impulse.Orbit.sample_work
#print axioms Impulse.Orbit.error

-- Impulse/Principal.lean
#print axioms Impulse.Principal.root
#print axioms Impulse.Principal.equality
#print axioms Impulse.Principal.realize_path
#print axioms Impulse.Principal.neutral
#print axioms Impulse.Principal.unstable

-- Impulse/Resistance.lean
#print axioms Impulse.Band.passive
#print axioms Impulse.Resistance.dot2
#print axioms Impulse.Resistance.q2
#print axioms Impulse.Resistance.reflection_norm
#print axioms Impulse.Resistance.symmetric
#print axioms Impulse.Resistance.linear
#print axioms Impulse.Resistance.left_inverse
#print axioms Impulse.Resistance.right_inverse
#print axioms Impulse.Resistance.realizes_reflection
#print axioms Impulse.Resistance.realize
#print axioms Impulse.Resistance.sector
#print axioms Impulse.Resistance.positive

-- Impulse/Restart.lean
#print axioms Impulse.Principal.follows
#print axioms Impulse.Principal.preimage
#print axioms Impulse.Principal.residual
#print axioms Impulse.Principal.split
#print axioms Impulse.Principal.cold_growth
#print axioms Impulse.Principal.cold_persistent

-- Impulse/Schedule.lean
#print axioms Impulse.Repair.use_plan
#print axioms Impulse.Repair.applies
#print axioms Impulse.Repair.scalar_zero
#print axioms Impulse.Repair.necessary
#print axioms Impulse.Repair.optimum

-- Impulse/Sharp.lean
#print axioms Impulse.Window.choose_band
#print axioms Impulse.Window.violation
#print axioms Impulse.Window.sharp
#print axioms Impulse.Window.safe_iff

-- Impulse/Stages.lean
#print axioms Impulse.Stages.mid_tick
#print axioms Impulse.Stages.mid_run
#print axioms Impulse.Stages.cached
#print axioms Impulse.Stages.integer_velocity
#print axioms Impulse.Stages.position
#print axioms Impulse.Stages.sampled_slip
#print axioms Impulse.Stages.block
#print axioms Impulse.Stages.conserved
#print axioms Impulse.Stages.defect

-- Impulse/Turn.lean
#print axioms Impulse.Example.scale
#print axioms Impulse.Example.cancel
#print axioms Impulse.Example.lab_norm
#print axioms Impulse.Example.lab_linear
#print axioms Impulse.Example.lab_back
#print axioms Impulse.Example.fixed_spectrum
#print axioms Impulse.Example.eigenvalues
#print axioms Impulse.Example.generator
#print axioms Impulse.Example.covariance
#print axioms Impulse.Example.conjugate
#print axioms Impulse.Example.common_frame
#print axioms Impulse.Example.passive
#print axioms Impulse.Example.dissipation

-- Impulse/Window.lean
#print axioms Impulse.Window.balance
#print axioms Impulse.Window.loss_bound
#print axioms Impulse.Window.dissipates
#print axioms Impulse.Window.upper
#print axioms Impulse.Window.ledger
#print axioms Impulse.Window.bounded
#print axioms Impulse.Window.physical_window

-- Impulse/Witness.lean
#print axioms Impulse.Orbit.build
#print axioms Impulse.Orbit.run_band
#print axioms Impulse.Orbit.grows
