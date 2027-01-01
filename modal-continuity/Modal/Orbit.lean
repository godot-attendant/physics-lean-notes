module

public import Modal.Local

/-!
A four-step obstruction at any ring with fixed longitudinal centre
and both radii in the central cell. The charge C is completely arbitrary
as a function of the current offset and angular factor.
-/

@[expose] public section

noncomputable section
namespace Modal.Orbit

def weight (d : ℂ) := (3/4 : ℂ) * centerWeight d

def node (d e : ℂ) : Sweep := quadratic 0 0 d e .stay .stay .c .c

theorem valid (d e : ℂ) : (node d e).valid :=
  quadratic_valid _ _ _ _ _ _ _ _

theorem shape (d e : ℂ) : (node d e).w = ⟨weight d, weight e⟩ := by
  unfold node quadratic makeSweep Sweep.w Shape.mul weight
  simp only [spline, Line.atCell, centerWeight, zero_pow (by decide : 2 ≠ 0), sub_zero]

/-- Divergence contribution, excluding any charge law. -/
def flux (r d e : ℂ) (p : Phase) :=
  let s := node d e
  (s.axial p).div + (s.radial p).div -
    ((r + d + (r + e)) / 2 / r) * turn s.w p

def defect (C : ℂ → ℂ → ℂ) (r d e : ℂ) (p : Phase) :=
  C e p.new - C d p.old + flux r d e p

theorem flux_value (r d e : ℂ) (p : Phase) :
    flux r d e p =
    (1 - (r + d + (r + e)) / 2 / r) * turn ⟨weight d, weight e⟩ p -
      delta ⟨weight d, weight e⟩ p := by
  have h := unreflected_defect (node d e) p (valid d e) ((r + d + (r + e)) / 2 / r)
  unfold Sweep.residual balance at h
  unfold flux
  dsimp only
  rw [shape] at h ⊢
  rw [← h]
  ring

/-- A closed rectangular path in radius and angle. Arbitrary quadrature
phases g and h on the turns cancel out. -/
def cycle (C : ℂ → ℂ → ℂ) (r d e u v g h : ℂ) :=
  defect C r d d ⟨u,v,g⟩ + defect C r d e ⟨v,v,v⟩ +
  defect C r e e ⟨v,u,h⟩ + defect C r e d ⟨u,u,u⟩

theorem circulation (C : ℂ → ℂ → ℂ) (r d e u v g h : ℂ) :
    cycle C r d e u v g h =
    ((1 - (r+d)/r) * weight d - (1 - (r+e)/r) * weight e) * (v-u) := by
  unfold cycle defect
  simp only [flux_value, turn, delta]
  ring

/-- Unit phases with rational Cartesian components. -/
def plus := ((1599 : ℂ) + 80 * Complex.I) / 1601
def minus := ((1599 : ℂ) - 80 * Complex.I) / 1601

theorem unit : minus * plus = 1 := by
  unfold minus plus
  rw [show ((1599 : ℂ) - 80 * Complex.I) / 1601 * (((1599 : ℂ) + 80 * Complex.I) / 1601) =
      (1599^2 - 80^2 * Complex.I^2) / (1601^2) by ring, Complex.I_sq]
  norm_num

def forward : HalfStep where
  u := minus
  v := plus
  h := plus
  k := minus
  unit := by rw [mul_comm, unit]
  square := by rw [pow_two, ← mul_assoc, unit, one_mul]

def backward : HalfStep where
  u := plus
  v := minus
  h := minus
  k := plus
  unit := unit
  square := by rw [pow_two, ← mul_assoc, mul_comm plus, unit, one_mul]

theorem actual_phases :
    forward.phase 1 = ⟨minus,plus,1⟩ ∧ backward.phase 1 = ⟨plus,minus,1⟩ := by
  simp only [HalfStep.phase, forward, backward, pow_one, unit,
             show plus * minus = 1 by rw [mul_comm, unit], and_self]

theorem witness (C : ℂ → ℂ → ℂ) :
    cycle C 4 0 (1/4) minus plus 1 1 = (165/51232) * Complex.I := by
  rw [circulation]
  unfold weight centerWeight minus plus
  ring

/-- Even an arbitrary single-valued rule on this four-point configuration
space cannot balance the deposited currents on all four edges. -/
theorem no_charge (C : ℂ → ℂ → ℂ) :
    ¬ (defect C 4 0 0 (forward.phase 1) = 0 ∧
       defect C 4 0 (1/4) ⟨plus,plus,plus⟩ = 0 ∧
       defect C 4 (1/4) (1/4) (backward.phase 1) = 0 ∧
       defect C 4 (1/4) 0 ⟨minus,minus,minus⟩ = 0) := by
  rw [actual_phases.1, actual_phases.2]
  rintro ⟨h₁, h₂, h₃, h₄⟩
  have h := witness C
  unfold cycle at h
  rw [h₁, h₂, h₃, h₄, add_zero, add_zero, add_zero] at h
  exact mul_ne_zero (by norm_num : (165 : ℂ)/51232 ≠ 0) Complex.I_ne_zero h.symm

end Modal.Orbit
