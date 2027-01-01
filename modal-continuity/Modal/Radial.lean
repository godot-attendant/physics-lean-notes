module

public import Modal.Fold

/-! A purely radial move. The offset at the new centre j = 1 is -3/8.
The angular factors are one at every positive mode. -/

@[expose] public section

noncomputable section
namespace Modal.Radial

def pos := quadratic 0 0 (1/4) (-3/8) .stay .right .c .r
def neg := quadratic 0 0 (1/4) (-3/8) .stay .right .c .l
def phase : Phase := ⟨1,1,1⟩

theorem pos_valid : pos.valid := quadratic_valid _ _ _ _ _ _ _ _
theorem neg_valid : neg.valid := quadratic_valid _ _ _ _ _ _ _ _

theorem no_turn (w : Shape) : turn w phase = 0 := by
  simp [turn, phase]

theorem ghost_flux : (neg.radial phase).div = 3/128 := by
  rw [radial_div _ _ neg_valid]
  unfold neg quadratic makeSweep phase Shape.avg Shape.diff
  simp only [spline, Line.atCell, leftWeight, centerWeight]
  ring

theorem radial_witness (k : ℂ) :
    foldBalance pos neg phase (-1) (-1) (k * turn (pos.w.minus neg.w) phase) = 3/64 := by
  rw [source_fold _ _ _ pos_valid neg_valid, no_turn, ghost_flux]
  ring

theorem radial_compatibility (a b : ℂ) :
    foldBalance pos neg phase a b 0 = 0 ↔ b = -a := by
  have h := orientation_iff pos neg phase pos_valid neg_valid a b
  rw [no_turn, no_turn, mul_zero, add_zero, ghost_flux] at h
  simpa only [show ¬ ((3:ℂ)/128 = 0) by norm_num, or_false] using h

theorem fixed_faces_require_source (T : ℂ) :
    foldBalance pos neg phase (-1) (-1) T = 0 ↔ T = 3/64 := by
  rw [reflected_iff _ _ _ pos_valid neg_valid, required, no_turn, no_turn, ghost_flux]
  norm_num

end Modal.Radial
