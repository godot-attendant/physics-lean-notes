import Thermal

/-! Transitive axiom dependencies of all named theorems. -/

-- Thermal/Allocation.lean
#print axioms Thermal.Star.Frame.combined
#print axioms Thermal.Star.Frame.choose
#print axioms Thermal.Star.Caps.nonneg
#print axioms Thermal.Star.Caps.at_left
#print axioms Thermal.Star.Caps.at_right

-- Thermal/Basic.lean
#print axioms Thermal.pair_diff
#print axioms Thermal.pair_sum
#print axioms Thermal.unique_pair
#print axioms Thermal.two_temperatures
#print axioms Thermal.thermal_off
#print axioms Thermal.thermal_twice
#print axioms Thermal.inverse_pair
#print axioms Thermal.nonnegative_inverse

-- Thermal/Conclusion.lean
#print axioms Thermal.coherence_value
#print axioms Thermal.generator_bound_iff
#print axioms Thermal.Star.generator_minimax
#print axioms Thermal.Star.optimal_generator
#print axioms Thermal.Star.generator_zero_iff

-- Thermal/Exact.lean
#print axioms Thermal.grouped_shift
#print axioms Thermal.independent_shift
#print axioms Thermal.pair_product
#print axioms Thermal.sparse
#print axioms Thermal.scalar_exact_iff
#print axioms Thermal.two_levels

-- Thermal/Examples.lean
#print axioms Thermal.Examples.tri_strict
#print axioms Thermal.Examples.quad_strict
#print axioms Thermal.Examples.left_strict
#print axioms Thermal.Examples.right_strict
#print axioms Thermal.Examples.projector_benchmark
#print axioms Thermal.Examples.scalar_centered
#print axioms Thermal.Examples.scalar_shifted

-- Thermal/Geometry.lean
#print axioms Thermal.Star.Frame.b_nonneg
#print axioms Thermal.Star.Frame.length_nonneg
#print axioms Thermal.Star.Frame.a_le
#print axioms Thermal.Star.Frame.optimum_le_iff
#print axioms Thermal.Star.Frame.optimum_nonneg
#print axioms Thermal.Star.Frame.optimum_upper
#print axioms Thermal.Star.Frame.optimum_zero_iff
#print axioms Thermal.Star.within_iff
#print axioms Thermal.Star.necessary

-- Thermal/Levels.lean
#print axioms Thermal.Star.repack
#print axioms Thermal.Star.unscaled_iff
#print axioms Thermal.Star.unit_minimax
#print axioms Thermal.Star.rescale
#print axioms Thermal.Star.physical_minimax

-- Thermal/Match.lean
#print axioms Thermal.matched_iff
#print axioms Thermal.callback_band
#print axioms Thermal.callback_zero
#print axioms Thermal.tensor_additive
#print axioms Thermal.common_transfers
#print axioms Thermal.simultaneous_iff

-- Thermal/Operators.lean
#print axioms Thermal.Op.adj_diagonal
#print axioms Thermal.Op.adj_unit
#print axioms Thermal.Op.diag_left
#print axioms Thermal.Op.diag_right
#print axioms Thermal.Op.diag_sq
#print axioms Thermal.Op.shared_entry
#print axioms Thermal.Op.unit_left
#print axioms Thermal.Op.unit_right
#print axioms Thermal.Op.unit_sq
#print axioms Thermal.Op.unit_entry

-- Thermal/Optimal.lean
#print axioms Thermal.Star.min3
#print axioms Thermal.Star.cap_mixed
#print axioms Thermal.Star.Caps.crossed
#print axioms Thermal.Star.Caps.pair_bound
#print axioms Thermal.Star.attains
#print axioms Thermal.Star.minimax
#print axioms Thermal.Star.exact_iff

-- Thermal/Scalar.lean
#print axioms Thermal.Scalar.overlap
#print axioms Thermal.Scalar.at_point
#print axioms Thermal.Scalar.touch
#print axioms Thermal.Scalar.lower
#print axioms Thermal.Scalar.attained
#print axioms Thermal.Scalar.unique_at_gap
#print axioms Thermal.Scalar.finite_minimax
#print axioms Thermal.Scalar.inactive
#print axioms Thermal.Scalar.spectral_ratio

-- Thermal/Sidebands.lean
#print axioms Thermal.transition_iff
#print axioms Thermal.direct_power
#print axioms Thermal.inactive_transition
#print axioms Thermal.opposite_delta
#print axioms Thermal.hermitian_samples
#print axioms Thermal.detailed_balance
#print axioms Thermal.sum_pairs

-- Thermal/Tensor.lean
#print axioms Thermal.Op.loss_sum
#print axioms Thermal.Op.assembled_eq
#print axioms Thermal.Op.population
#print axioms Thermal.Op.coherence
#print axioms Thermal.Op.code_population
#print axioms Thermal.Op.code_decay
#print axioms Thermal.Op.grouped_decay
#print axioms Thermal.Op.generator_iff
#print axioms Thermal.Op.generator_exact_iff
