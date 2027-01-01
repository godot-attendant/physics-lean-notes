module

public import Probe.Holes
public import Probe.Ordered

/-! An affine obstacle distinguishes free and fixed-mean experiments. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

def lineD (p u v r : ℝ) := dd (damp p u) (damp p v) r
def freeAt (p u v r : ℝ) := Win (damp p u) (damp p v) r

theorem line_formula (p u v r : ℝ) :
    lineD p u v r = bias r - p*jump u v r := by
  have h := (columns (damp p u) (damp p v) r).2
  rw [(damp_pop p u v r).2] at h
  unfold lineD
  linarith only [h]

theorem Bath.orientation (h : Bath p u v) (r : ℝ) :
    0 ≤ jump u v r ↔ lastHole u v ≤ r := by
  rw [jump,lastHole,div_le_iff₀ h.flow]
  constructor <;> intro k <;> linarith only [k]

theorem Bath.late (h : Bath p u v) (k : lastHole u v ≤ r) :
    0 ≤ lineD p u v r ∧ lineD p u v r ≤ aa (damp p u) (damp p v) r := by
  have e := (h.orientation r).mpr k
  have m := mul_le_of_le_one_left e h.ground
  have t : 0 ≤ u^2*r-v^2*(1-r) := by
    have z : 1/2 ≤ r := h.positions.2.2.1.le.trans k
    linarith only [mul_le_mul_of_nonneg_left z (add_nonneg (sq_nonneg u) (sq_nonneg v)),
      h.squares.1]
  have n : jump u v r ≤ bias r := by unfold jump bias;linarith only [t]
  have j := (columns (damp p u) (damp p v) r).1
  rw [(damp_pop p u v r).1] at j
  rw [line_formula]
  constructor
  · exact sub_nonneg.mpr (m.trans n)
  · linarith only [j,mul_le_mul_of_nonneg_right h.warm e]

theorem Bath.loss_form (h : Bath p u v) (r : ℝ) :
    loss (aa (damp p u) (damp p v) r) (bb (damp p u) (damp p v) r)
      (cc (damp p u) (damp p v) r) (lineD p u v r) =
    max (aa (damp p u) (damp p v) r*lineD p u v r) ((max 0 (lineD p u v r))^2) := by
  have f := columns (damp p u) (damp p v) r
  have k := f.1.trans f.2.symm
  have m : 1-p ≤ p := by linarith only [h.warm]
  have z := sub_nonneg.mpr h.ground
  rcases le_total (jump u v r) 0 with e|e
  · apply before_jump k
    · rw [(damp_pop p u v r).2,(damp_pop p u v r).1]
      exact mul_le_mul_of_nonpos_right m e
    · rw [(damp_pop p u v r).1]
      exact mul_nonpos_of_nonneg_of_nonpos z e
  · apply after_jump k
    · rw [(damp_pop p u v r).1,(damp_pop p u v r).2]
      exact mul_le_mul_of_nonneg_right m e
    · rw [(damp_pop p u v r).1]
      exact mul_nonneg z e
    · exact (h.late ((h.orientation r).mp e)).1

theorem Bath.free (h : Bath p u v) (r : ℝ) :
    freeAt p u v r ↔ live p u v r ∧ lineD p u v r < |pol u v r| := by
  have k := h.loss_form r
  unfold lineD at k
  rw [freeAt,win_test,margin,sub_pos,k,max_lt_iff,
    sq_lt_sq₀ (le_max_left _ _) (norm_nonneg _),max_lt_iff,norm_pos_iff,
    live,activeAt,cut,sub_pos,lineD,damp_amp,Complex.norm_real,Real.norm_eq_abs]
  tauto

end Probe
