import Excision

/-! Transitive axiom dependencies of all named theorems. -/

-- Excision/Arc.lean
#print axioms Excision.linear_estimate
#print axioms Excision.arc_estimates

-- Excision/Basic.lean
#print axioms Excision.cost_pos
#print axioms Excision.hi_pos
#print axioms Excision.gain_nn
#print axioms Excision.gain_cap
#print axioms Excision.gain_cost
#print axioms Excision.loss_nn
#print axioms Excision.loss_split
#print axioms Excision.loss_eq
#print axioms Excision.ratio_nn
#print axioms Excision.ratio_bound
#print axioms Excision.ratio_spec
#print axioms Excision.width_formula
#print axioms Excision.width_mono
#print axioms Excision.lower_pos
#print axioms Excision.ready_room
#print axioms Excision.room_width
#print axioms Excision.ready_width
#print axioms Excision.ready_excision
#print axioms Excision.lower_grows
#print axioms Excision.lower_mono
#print axioms Excision.upper_mono

-- Excision/Budget.lean
#print axioms Excision.recurrence
#print axioms Excision.horizon_nn
#print axioms Excision.horizon_mono
#print axioms Excision.spacing_mono
#print axioms Excision.hold_cost
#print axioms Excision.slot_spacing
#print axioms Excision.one_more
#print axioms Excision.null_schedule
#print axioms Excision.null_budget

-- Excision/Capacity.lean
#print axioms Excision.count_recur
#print axioms Excision.geometric
#print axioms Excision.count_telescopes
#print axioms Excision.horizon_tight
#print axioms Excision.fast_actuator
#print axioms Excision.dwell_equiv
#print axioms Excision.slow_end_iff
#print axioms Excision.slow_attains

-- Excision/Clock.lean
#print axioms Excision.trend_continuous
#print axioms Excision.clock_strict
#print axioms Excision.clock_onto
#print axioms Excision.clock_back
#print axioms Excision.back_clock
#print axioms Excision.undo_mono
#print axioms Excision.advanced_clock
#print axioms Excision.slice_clock

-- Excision/Diagnose.lean
#print axioms Excision.growth_ratio
#print axioms Excision.endpoint_rejection

-- Excision/Drive.lean
#print axioms Excision.velocity_bounds
#print axioms Excision.drive_cap
#print axioms Excision.drive_mono
#print axioms Excision.endpoint
#print axioms Excision.drive_upper
#print axioms Excision.drive_reserve
#print axioms Excision.drive_safe
#print axioms Excision.drive_next

-- Excision/Example.lean
#print axioms Excision.demo_ready
#print axioms Excision.demo_opt
#print axioms Excision.demo_geometric
#print axioms Excision.demo_equal
#print axioms Excision.demo_equal_limit
#print axioms Excision.demo_dwell

-- Excision/Extend.lean
#print axioms Excision.pin_range
#print axioms Excision.pin_fixed
#print axioms Excision.pin_lip
#print axioms Excision.arc_rising
#print axioms Excision.extended

-- Excision/Flow.lean
#print axioms Excision.floor_gt
#print axioms Excision.strict_margin
#print axioms Excision.mass_lower
#print axioms Excision.trapped
#print axioms Excision.flow_bound
#print axioms Excision.guard_outflow
#print axioms Excision.outgoing_test

-- Excision/Game.lean
#print axioms Excision.stage_iff
#print axioms Excision.motion_cap
#print axioms Excision.adaptive_of_fixed

-- Excision/Histories.lean
#print axioms Excision.trend_band
#print axioms Excision.horizon_bounds
#print axioms Excision.quiet_ok
#print axioms Excision.surge_ok
#print axioms Excision.surge_after
#print axioms Excision.same_past
#print axioms Excision.join_past
#print axioms Excision.join_future
#print axioms Excision.join_trend
#print axioms Excision.advance

-- Excision/Hit.lean
#print axioms Excision.stay_put
#print axioms Excision.exponential_leg
#print axioms Excision.linear_leg
#print axioms Excision.sharp_hit
#print axioms Excision.hitting_minimum

-- Excision/Necessity.lean
#print axioms Excision.initial_reserve
#print axioms Excision.fast_need
#print axioms Excision.necessity

-- Excision/Normalize.lean
#print axioms Excision.two_rates
#print axioms Excision.to_arc
#print axioms Excision.stationary_leg

-- Excision/Passage.lean
#print axioms Excision.passage_estimates
#print axioms Excision.passage_split
#print axioms Excision.crossing_bound
#print axioms Excision.hit_bound
#print axioms Excision.passage_forget

-- Excision/Path.lean
#print axioms Excision.expansion_gt
#print axioms Excision.critical_fact
#print axioms Excision.critical_width
#print axioms Excision.max_step
#print axioms Excision.report_increment
#print axioms Excision.trace_bound
#print axioms Excision.trace_exclusion
#print axioms Excision.example_trace

-- Excision/Physical.lean
#print axioms Excision.plan_equivalent
#print axioms Excision.physical_iff
#print axioms Excision.safe_optimality

-- Excision/Plan.lean
#print axioms Excision.split_time
#print axioms Excision.schedule_exists
#print axioms Excision.charged_mono
#print axioms Excision.charged_time

-- Excision/Rays.lean
#print axioms Excision.sliced_metric
#print axioms Excision.radial_null
#print axioms Excision.null_speeds
#print axioms Excision.ordered_speeds
#print axioms Excision.metric_3plus1
#print axioms Excision.normal_form
#print axioms Excision.relative_ray
#print axioms Excision.leaves_grid
#print axioms Excision.char_mono
#print axioms Excision.static_margin

-- Excision/Relative.lean
#print axioms Excision.relative_error
#print axioms Excision.comoving
#print axioms Excision.comoving_positive
#print axioms Excision.never_trigger

-- Excision/Rigidity.lean
#print axioms Excision.frequent_iff
#print axioms Excision.horizon_increment
#print axioms Excision.exact_step
#print axioms Excision.winning_price
#print axioms Excision.quiet_rigidity

-- Excision/SharpFlow.lean
#print axioms Excision.ramp_mass
#print axioms Excision.attain_margin

-- Excision/Stitch.lean
#print axioms Excision.build_history
#print axioms Excision.physical_hit

-- Excision/Strategy.lean
#print axioms Excision.execute_plan
#print axioms Excision.precommit
#print axioms Excision.no_adaptive_gain
#print axioms Excision.budget_iff
#print axioms Excision.feasible_iff
#print axioms Excision.shorter

-- Excision/Threshold.lean
#print axioms Excision.reduce_track
#print axioms Excision.constant_track
#print axioms Excision.threshold_optimal
#print axioms Excision.ratio_target

-- Excision/Vaidya.lean
#print axioms Excision.influx_range
#print axioms Excision.speed_conv
#print axioms Excision.physical_mass
#print axioms Excision.physical_horizon
#print axioms Excision.root_unique
#print axioms Excision.linked_unique
#print axioms Excision.compatible_iff_mass

-- Excision/World.lean
#print axioms Excision.move_origin
#print axioms Excision.global_run
#print axioms Excision.one_world
