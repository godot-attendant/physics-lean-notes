import Modal

/-! Transitive axiom dependencies of all named theorems. -/

-- Modal/Assembly.lean
#print axioms Modal.half_properties
#print axioms Modal.modal_conjugate
#print axioms Modal.folded_term
#print axioms Modal.deposited_defect
#print axioms Modal.projected_gauss

-- Modal/Base.lean
#print axioms Modal.product_rule
#print axioms Modal.split
#print axioms Modal.turn_sub
#print axioms Modal.delta_sub

-- Modal/Compatibility.lean
#print axioms Modal.trial_value
#print axioms Modal.cross_difference
#print axioms Modal.charge_exists_iff
#print axioms Modal.all_angles

-- Modal/Diagnostic.lean
#print axioms Modal.diagnostic_delta
#print axioms Modal.residual_difference
#print axioms Modal.sum_difference
#print axioms Modal.same_cycle

-- Modal/Fold.lean
#print axioms Modal.div_combine
#print axioms Modal.div_reflect
#print axioms Modal.delta_combine
#print axioms Modal.reflected_identity
#print axioms Modal.reflected_iff
#print axioms Modal.folded_current_iff
#print axioms Modal.source_fold
#print axioms Modal.fixed_faces
#print axioms Modal.orientation_iff
#print axioms Modal.axis_pair

-- Modal/Gauss.lean
#print axioms Modal.div_curl
#print axioms Modal.gauss_increment
#print axioms Modal.gauss_fold
#print axioms Modal.sum_balance

-- Modal/Local.lean
#print axioms Modal.radial_div
#print axioms Modal.local_identity
#print axioms Modal.unreflected_iff
#print axioms Modal.unreflected_defect
#print axioms Modal.unreflected_zero_iff
#print axioms Modal.scalar_stencil
#print axioms Modal.current_iff

-- Modal/Meridian.lean
#print axioms Modal.Meridian.flux_formula
#print axioms Modal.Meridian.step_valid
#print axioms Modal.Meridian.step_formula
#print axioms Modal.Meridian.path_value
#print axioms Modal.Meridian.axis_loop
#print axioms Modal.Meridian.path_zero_iff

-- Modal/Minimax.lean
#print axioms Modal.four_bound
#print axioms Modal.four_minimax
#print axioms Modal.meridian_minimax
#print axioms Modal.angular_minimax
#print axioms Modal.Orbit.path_optimal
#print axioms Modal.Meridian.path_optimal

-- Modal/Orbit.lean
#print axioms Modal.Orbit.valid
#print axioms Modal.Orbit.shape
#print axioms Modal.Orbit.flux_value
#print axioms Modal.Orbit.circulation
#print axioms Modal.Orbit.unit
#print axioms Modal.Orbit.actual_phases
#print axioms Modal.Orbit.witness
#print axioms Modal.Orbit.no_charge

-- Modal/Phase.lean
#print axioms Modal.endpoints
#print axioms Modal.raw_eq_turn
#print axioms Modal.angular_normalization
#print axioms Modal.projected_source

-- Modal/Radial.lean
#print axioms Modal.Radial.pos_valid
#print axioms Modal.Radial.neg_valid
#print axioms Modal.Radial.no_turn
#print axioms Modal.Radial.ghost_flux
#print axioms Modal.Radial.radial_witness
#print axioms Modal.Radial.radial_compatibility
#print axioms Modal.Radial.fixed_faces_require_source

-- Modal/Stencil.lean
#print axioms Modal.spline_mass
#print axioms Modal.spline_change_zero
#print axioms Modal.div_scale
#print axioms Modal.div_leftScan
#print axioms Modal.div_suffix
#print axioms Modal.radial_step
#print axioms Modal.sweep_valid
#print axioms Modal.quadratic_valid

-- Modal/Support.lean
#print axioms Modal.first_ghost
#print axioms Modal.higher_ghost
#print axioms Modal.left_ghost_eq
