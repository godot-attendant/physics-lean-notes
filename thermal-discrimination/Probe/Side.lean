module

public import Probe.Gate
public import Probe.Transition

/-! The two affine contacts around coherence and population cancellation. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

def anchor (p u : ℝ) := 1-p*(1-u^2)
def touchAt (p u v : ℝ) := anchor p v/(anchor p u+anchor p v)

theorem anchor_pos (a : 0 < u) (b : u < 1) (c : p ≤ 1) : 0 < anchor p u := by
  have k : 0 ≤ 1-u^2 := by nlinarith only [a,b,mul_pos (sub_pos.mpr b) (add_pos zero_lt_one a)]
  unfold anchor
  linarith only [mul_le_of_le_one_left k c,sq_pos_of_pos a]

theorem Bath.pole (h : Bath p u v) :
    0 < anchor p v ∧ 0 < anchor p u+anchor p v := by
  have s := anchor_pos h.fast (h.order.trans h.slow) h.ground
  exact ⟨s,add_pos (anchor_pos (h.fast.trans h.order) h.slow h.ground) s⟩

theorem Bath.hit (h : Bath p u v) :
    lineD p u v (touchAt p u v) = 0 := by
  have k := h.pole.2.ne'
  change lin (anchor p u) (anchor p v) _ = _
  rw [touchAt,lin]
  field_simp
  ring

theorem Bath.touch_lt (h : Bath p u v) (r : ℝ) :
    touchAt p u v < r ↔ 0 < lineD p u v r := by
  change touchAt p u v < r ↔ 0 < lin (anchor p u) (anchor p v) r
  rw [touchAt,div_lt_iff₀ h.pole.2,lin]
  constructor <;> intro t <;> linarith only [t]

theorem Bath.early (h : Bath p u v) :
    lineD p u v (firstHole u v) = (u-v)/(u+v)*(p*(1+u*v)-1) := by
  have k := h.pos.ne'
  rw [line_formula,bias,firstHole,jump]
  field_simp
  ring

theorem Bath.away (h : Bath p u v) :
    lineD p u v (lastHole u v) < pol u v (lastHole u v) := by
  have z : pol u v (lastHole u v)-lineD p u v (lastHole u v) =
      (u-v)*(1-u)*(1-v)/(2-u^2-v^2) := by
    have k := h.flow.ne'
    rw [line_formula,lastHole,pol,bias,jump]
    field_simp
    ring
  rw [← sub_pos,z]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr h.order) (sub_pos.mpr h.slow))
    (sub_pos.mpr (h.order.trans h.slow))) h.flow

theorem Bath.early_win (h : Bath p u v) (w : 1 < p*(1+u*v)) :
    0 < touchAt p u v ∧ touchAt p u v < firstHole u v ∧ freeAt p u v (touchAt p u v) := by
  have k : touchAt p u v < firstHole u v := by
    rw [h.touch_lt,h.early]
    exact mul_pos (div_pos (sub_pos.mpr h.order) h.pos) (sub_pos.mpr w)
  have t := h.positions
  have m := (h.first_zero _).not.mpr k.ne
  have l : 0 < ‖zz (damp p u) (damp p v) (touchAt p u v)‖ := norm_pos_iff.mpr m
  refine ⟨div_pos h.pole.1 h.pole.2,k,?_⟩
  rw [h.free,h.character]
  refine ⟨⟨?_,k.ne,(k.trans (t.2.1.trans t.2.2.1)).ne⟩,?_⟩
  · have z := h.hit
    unfold lineD at z
    rw [cut,z,mul_zero,sub_zero]
    exact sq_pos_of_pos l
  · rw [h.hit]
    rwa [damp_amp,Complex.norm_real,Real.norm_eq_abs] at l

end Probe
