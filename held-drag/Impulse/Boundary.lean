module

public import Impulse.Contrast
public import Impulse.Witness

/-! Minimization over a circle, with no derivative or eigenvalue assumptions. -/

@[expose] public section

noncomputable section
namespace Impulse.Contrast

open Orbit

def pivot (n r a : ℝ) := max (Real.sqrt (a*r)) (n/4)

structure Active (n r a w : ℝ) extends Center n r a w where
  range : n ≤ 4*w
  contact : (4*w-n)*excess r a w = 0

variable {n r a b w : ℝ}

theorem chosen (hn : 0 < n) (hr : 0 < r) (ha : r < a)
    (hf : n < 2*(a+r)) : Active n r a (pivot n r a) := by
  have hs := Real.sq_sqrt (mul_pos (hr.trans ha) hr).le
  unfold pivot
  rcases le_total (Real.sqrt (a*r)) (n/4) with h | h
  · rw [max_eq_right h]
    have he : 0 ≤ excess r a (n/4) := by
      unfold excess
      nlinarith [Real.sqrt_nonneg (a*r)]
    exact ⟨⟨hn,hr,ha,hf,he⟩,by linarith,by ring⟩
  · rw [max_eq_left h]
    have he : excess r a (Real.sqrt (a*r)) = 0 := sub_eq_zero.mpr hs
    exact ⟨⟨hn,hr,ha,hf,he.ge⟩,by linarith,by rw [he,mul_zero]⟩

theorem factorization (n r a w : ℝ) :
    radiusSq n r a w = (a+r-2*w)*(a+r+2*w-n) := by
  unfold radiusSq excess
  ring

theorem radius_pos (h : Active n r a w) : 0 < radiusSq n r a w := by
  have ht : 2*w < a+r := by
    rcases mul_eq_zero.mp h.contact with he | he
    · linarith only [h.flip,he]
    unfold excess at he
    by_contra! hh
    have hp := h.hr
    have ha := h.ha
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 2*w + (a+r) by linarith),
      sq_pos_of_pos (sub_pos.mpr ha)]
  rw [factorization]
  exact mul_pos (by linarith) (by linarith only [ht,h.range])

theorem gate (n r a w c : ℝ) :
    cost n r a c 1 - radiusSq n r a w*gap c 1 =
      (n-w*gap c 1)^2 + excess r a w * gap c 1 * (4-gap c 1) := by
  unfold cost signal work radiusSq excess gap
  ring

theorem minimizer (h : Active n r a w) :
    ∃ c, c^2 ≤ 1 ∧ 0 < gap c 1 ∧
      cost n r a c 1 = radiusSq n r a w * gap c 1 := by
  have hw : 0 < w := by linarith only [h.hn,h.range]
  let c := 1-n/(2*w)
  have hc : n = w*gap c 1 := by unfold gap c; field_simp; ring
  have hg : 0 < gap c 1 := pos_of_mul_pos_right (hc ▸ h.hn : 0 < w*gap c 1) hw.le
  have hu : gap c 1 ≤ 4 := by
    apply le_of_mul_le_mul_left _ hw
    linarith only [hc,h.range]
  refine ⟨c,?_,hg,?_⟩
  · unfold gap at hg hu
    nlinarith
  apply sub_eq_zero.mp
  rw [gate, sub_eq_zero.mpr hc]
  have hv : excess r a w*(4-gap c 1) = 0 := by
    apply mul_left_cancel₀ hw.ne'
    calc
      w*(excess r a w*(4-gap c 1)) = (4*w-w*gap c 1)*excess r a w := by ring
      _ = w*0 := by rw [←hc,h.contact,mul_zero]
  linear_combination gap c 1*hv

theorem edge (h : Active n r a w) (ha : b^2 < a^2) (he : radiusSq n r a w ≤ b^2) :
    Witness n r a b 1 := by
  obtain ⟨c,hc,hg,hi⟩ := minimizer h
  apply build zero_lt_one hc hg ha
  rw [hi,mul_one]
  exact mul_le_mul_of_nonneg_right he hg.le

theorem outside (h : Active n r a w) (ha : b^2 < a^2) (he : radiusSq n r a w < b^2) :
    ∃ R, 1 < R ∧ Witness n r a b R := by
  obtain ⟨c,hc,hg,hi⟩ := minimizer h
  let G := fun R => b^2*(gap c R*R) - cost n r a c R
  have hi1 : 0 < G 1 := by
    unfold G
    rw [mul_one,hi]
    exact sub_pos.mpr (mul_lt_mul_of_pos_right he hg)
  have hcont : ContinuousAt G 1 := by
    unfold G cost signal work gap
    fun_prop
  obtain ⟨R,hR,hgR⟩ := perturb hcont hi1
  have hv : 0 < gap c R := by unfold gap at hg ⊢; linarith only [hg,hR]
  exact ⟨R,hR,build (zero_lt_one.trans hR) (hc.trans hR.le) hv ha
    (sub_pos.mp hgR).le⟩

end Impulse.Contrast
