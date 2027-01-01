module

public import Alloy.Query

/-! Worst-case envelope of the exact one-query sampler. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

def window (b c r : ℝ) :=
  min (min 1 b) (min c (b*c/r)) - min (min 1 b) (min c (r*b*c))

theorem window_bounds (hb : 0 < b) (hc : 0 < c) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧
      window b c r ≤ y-r*y^2 ∧ window b c r ≤ (1-r^2)*y := by
  let y := min (min 1 b) (min c (b*c/r))
  have hy : 0 ≤ y := le_min (le_min zero_le_one hb.le)
    (le_min hc.le (div_nonneg (mul_nonneg hb.le hc.le) hr.le))
  have h := le_min_iff.mp (show y ≤ min (min 1 b) (min c (b*c/r)) by exact le_rfl)
  obtain ⟨Y,B⟩ := le_min_iff.mp h.1
  obtain ⟨C,D⟩ := le_min_iff.mp h.2
  have p1 : r*y^2 ≤ y := by
    nlinarith only [mul_le_mul_of_nonneg_right hr1 (sq_nonneg y),mul_le_mul_of_nonneg_left Y hy]
  have p2 : r^2*y ≤ y := by
    nlinarith only [mul_le_mul_of_nonneg_right (show r^2 ≤ 1 by nlinarith) hy]
  have q1 : r*y^2 ≤ r*b*c := by
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul B C hy hb.le) hr.le]
  have q2 : r^2*y ≤ r*b*c := by
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mp D) hr.le]
  have tight (z : ℝ) (e : z ≤ y) (f : z ≤ r*b*c) : window b c r ≤ y-z :=
    sub_le_sub_left (le_min (e.trans h.1) (le_min (e.trans C) f)) _
  exact ⟨y,hy,Y,tight _ p1 q1,by linarith only [tight _ p2 q2]⟩

theorem equal_star (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ 1) :
    window t t r = t-r*t^2 := by
  have ht0 := hr.trans_le hrt
  have u : t ≤ t*t/r := (le_div_iff₀ hr).mpr (mul_le_mul_of_nonneg_left hrt ht0.le)
  have v : r*t*t ≤ t := by
    have k := mul_le_mul (hrt.trans ht) ht ht0.le zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_right k ht0.le]
  rw [window,min_eq_right ht,min_eq_left u,min_self,min_eq_right v,min_eq_right v]
  ring

theorem broad_bound (hb : 0 < b) (hc : 0 < c) (hr : 0 < r) (h : 2*r ≤ 1) :
    window b c r ≤ window 1 1 r := by
  have t : r ≤ 1 := by linarith
  obtain ⟨y,_,Y,A,_⟩ := window_bounds hb hc hr t
  rw [equal_star hr t le_rfl]
  have u : 0 ≤ 1-r*(1+y) := by nlinarith only [h,mul_le_mul_of_nonneg_left Y hr.le]
  linarith only [A,mul_nonneg (sub_nonneg.mpr Y) u]

theorem vertex_bound (hb : 0 < b) (hc : 0 < c) (hr : 0 < r) (hr1 : r ≤ 1) :
    window b c r ≤ 1/(4*r) := by
  obtain ⟨y,_,_,A,_⟩ := window_bounds hb hc hr hr1
  refine A.trans ((le_div_iff₀ (by positivity : 0 < 4*r)).mpr ?_)
  linarith only [sq_nonneg (2*r*y-1)]

theorem vertex_eq (hr : 0 < r) (h : 1 ≤ 2*r) (k : 2*r^2 ≤ 1) :
    window (1/(2*r)) (1/(2*r)) r = 1/(4*r) := by
  have A : r ≤ 1/(2*r) := (le_div_iff₀ (by positivity : 0 < 2*r)).mpr (by linarith)
  have B : 1/(2*r) ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*r)).mpr (by linarith)
  rw [equal_star hr A B]
  field_simp
  ring

theorem narrow_bound (hb : 0 < b) (hc : 0 < c) (hr : 0 < r) (hr1 : r ≤ 1) (k : 1 ≤ 2*r^2) :
    window b c r ≤ window r r r := by
  obtain ⟨y,_,_,A,B⟩ := window_bounds hb hc hr hr1
  rw [equal_star hr le_rfl hr1]
  rcases le_total y r with h|h
  · linarith only [B,mul_le_mul_of_nonneg_left h (show 0 ≤ 1-r^2 by nlinarith)]
  · have u : 0 ≤ r*(y+r)-1 := by nlinarith only [k,mul_le_mul_of_nonneg_left h hr.le]
    linarith only [A,mul_nonneg (sub_nonneg.mpr h) u]

end Alloy
