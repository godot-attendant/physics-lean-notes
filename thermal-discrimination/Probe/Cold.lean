module

public import Probe.Side

/-! Exact endpoints of the interval removed in the cold unconstrained experiment. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

def lo (p u v : ℝ) := (anchor p v+v)/(anchor p u+anchor p v+(u+v))
def hi (p u v : ℝ) := (v-anchor p v)/(u+v-(anchor p u+anchor p v))

theorem Bath.slope (h : Bath p u v) (w : 1 < p*(1+u*v)) :
    0 < u+v-(anchor p u+anchor p v) := by
  have j : 0 ≤ p := by linarith only [h.warm]
  have f {x : ℝ} (m : x < 1) (n : u*v ≤ x) : anchor p x < x := by
    have k : 1 < p*(1+x) := w.trans_le (mul_le_mul_of_nonneg_left (by linarith only [n]) j)
    unfold anchor
    linarith only [mul_pos (sub_pos.mpr m) (sub_pos.mpr k)]
  have a := f h.slow (mul_le_of_le_one_right (h.fast.trans h.order).le (h.order.trans h.slow).le)
  have b := f (h.order.trans h.slow) (mul_le_of_le_one_left h.fast.le h.slow.le)
  linarith only [a,b]

theorem Bath.below (h : Bath p u v) (r : ℝ) :
    r < lo p u v ↔ lineD p u v r < -pol u v r := by
  change r < lo p u v ↔ lin (anchor p u) (anchor p v) r < -pol u v r
  rw [lo,lt_div_iff₀ (add_pos h.pole.2 h.pos),lin,pol]
  constructor <;> intro f <;> linarith only [f]

theorem Bath.above (h : Bath p u v) (w : 1 < p*(1+u*v)) (r : ℝ) :
    hi p u v < r ↔ lineD p u v r < pol u v r := by
  change hi p u v < r ↔ lin (anchor p u) (anchor p v) r < pol u v r
  rw [hi,div_lt_iff₀ (h.slope w),lin,pol]
  constructor <;> intro f <;> linarith only [f]

theorem Bath.remove (h : Bath p u v) (w : 1 < p*(1+u*v)) (r : ℝ) :
    freeAt p u v r ↔ live p u v r ∧ (r < lo p u v ∨ hi p u v < r) := by
  rw [h.free,h.below,h.above w,abs_eq_max_neg,lt_max_iff,or_comm]

theorem Bath.sorted (h : Bath p u v) (w : 1 < p*(1+u*v)) :
    touchAt p u v < lo p u v ∧ lo p u v < firstHole u v ∧
    firstHole u v < hi p u v ∧ hi p u v < lastHole u v := by
  have k := (h.early_win w).2.1
  have a := (h.touch_lt _).mp k
  have b : pol u v (firstHole u v) = 0 := by
    have t := (h.first_zero _).mpr rfl
    rwa [damp_amp,Complex.ofReal_eq_zero] at t
  refine ⟨?_,?_,?_,(h.above w _).mpr h.away⟩
  · rw [h.below,h.hit,pol]
    rw [firstHole,lt_div_iff₀ h.pos] at k
    linarith only [k]
  · rw [lo,div_lt_iff₀ (add_pos h.pole.2 h.pos)]
    change 0 < lin (anchor p u) (anchor p v) (firstHole u v) at a
    unfold lin at a
    unfold pol at b
    linarith only [a,b]
  · rw [hi,lt_div_iff₀ (h.slope w)]
    change 0 < lin (anchor p u) (anchor p v) (firstHole u v) at a
    unfold lin at a
    unfold pol at b
    linarith only [a,b]

theorem Bath.gap (h : Bath p u v) (w : 1 < p*(1+u*v))
    (l : lo p u v ≤ r) (j : r ≤ hi p u v) :
    ¬ freeAt p u v r ∧ (live p u v r ↔ r ≠ firstHole u v) := by
  obtain ⟨m,_,_,n⟩ := h.sorted w
  obtain ⟨i,k,g⟩ := h.early_win w
  have q := h.positions
  have z := connected_cut h.laws.1 h.laws.2 (m.trans_le l) (j.trans_lt n)
    ⟨⟨i.le,by linarith only [q,k]⟩,((h.free _).mp g).1.1⟩
    ⟨⟨by linarith only [q],q.2.2.2.le⟩,h.last_inside⟩
  rw [h.remove w,h.character]
  exact ⟨fun k => k.2.elim (not_lt.mpr l) (not_lt.mpr j),
    fun k => k.2.1,fun t => ⟨z.2,t,(j.trans_lt n).ne⟩⟩

end Probe
