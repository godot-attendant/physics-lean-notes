import CellGrid

/-! Transitive axiom dependencies of all named theorems. -/

-- CellGrid/Axis.lean
#print axioms CellGrid.shape_bound
#print axioms CellGrid.shape_pos
#print axioms CellGrid.linear_id
#print axioms CellGrid.quad_id
#print axioms CellGrid.two_coeff
#print axioms CellGrid.three_coeff

-- CellGrid/Guards.lean
#print axioms CellGrid.guard_count
#print axioms CellGrid.disjoint_modes
#print axioms CellGrid.mixed_peak_cap
#print axioms CellGrid.individual_guard
#print axioms CellGrid.bubble_nodes
#print axioms CellGrid.bubble_peak

-- CellGrid/Peak.lean

-- CellGrid/Sharp.lean
#print axioms CellGrid.sharp
#print axioms CellGrid.degree_one
#print axioms CellGrid.degree_two
#print axioms CellGrid.minimum_margin

-- CellGrid/Tensor.lean
#print axioms CellGrid.grid2
#print axioms CellGrid.grid3
#print axioms CellGrid.translate
#print axioms CellGrid.tighten

-- CellGrid/Transfer.lean
#print axioms CellGrid.linear_transfer
#print axioms CellGrid.quad_transfer
#print axioms CellGrid.shape_product
#print axioms CellGrid.sharp_axis

-- CellGrid/Witness.lean
#print axioms CellGrid.face_member
#print axioms CellGrid.cube_member
#print axioms CellGrid.face_bound
#print axioms CellGrid.cube_bound
#print axioms CellGrid.face_end
#print axioms CellGrid.cube_end
