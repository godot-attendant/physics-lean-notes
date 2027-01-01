module

public import Halo.Basic
public import Mathlib.Topology.Order.Lattice

/-! Constant core, inverse-square middle and unit exterior within the hidden ball. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

def shelf (b a x : ℝ) := max 1 (b^2/(max a x)^2)

structure Scales (L b a : ℝ) : Prop where
  valid : 1 ≤ L
  core : 0 < a
  order : a ≤ b
  outer : b ≤ 1
  height : b ≤ L*a

theorem Scales.amid (p : Scales L b a) : a ∈ unit := ⟨p.core.le,p.order.trans p.outer⟩
theorem Scales.bmid (p : Scales L b a) : b ∈ unit := ⟨p.core.le.trans p.order,p.outer⟩
theorem Scales.positive (p : Scales L b a) : 0 < b := p.core.trans_le p.order

theorem plateau (p : Scales L b a) (h : x ≤ a) : shelf b a x = b^2/a^2 := by
  rw [shelf,max_eq_left h,max_eq_right]
  have ha := p.core
  rw [le_div_iff₀ (by positivity : 0 < a^2),one_mul]
  exact pow_le_pow_left₀ ha.le p.order _

theorem middle (p : Scales L b a) (h : a ≤ x) (m : x ≤ b) :
    shelf b a x = b^2/x^2 := by
  have u := p.core.trans_le h
  rw [shelf,max_eq_right h,max_eq_right]
  rw [le_div_iff₀ (by positivity : 0 < x^2),one_mul]
  exact pow_le_pow_left₀ u.le m _

theorem outer_part (p : Scales L b a) (k : b ≤ x) : shelf b a x = 1 := by
  have u := p.positive.trans_le k
  rw [shelf,max_eq_right (p.order.trans k),max_eq_left]
  rw [div_le_iff₀ (by positivity : 0 < x^2),one_mul]
  exact pow_le_pow_left₀ p.positive.le k _

theorem shelf_decreases (p : Scales L b a) : Antitone (shelf b a) := by
  intro x y h
  have l : 0 < max a x := p.core.trans_le (le_max_left _ _)
  exact max_le_max le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ l.le (max_le_max le_rfl h) 2))

theorem shelf_bound (p : Scales L b a) (x : ℝ) : shelf b a x ≤ L^2 := by
  apply (shelf_decreases p (min_le_right a x)).trans
  rw [plateau p (min_le_left _ _)]
  have h := p.core
  rw [div_le_iff₀ (by positivity : 0 < a^2),← mul_pow]
  exact pow_le_pow_left₀ p.positive.le p.height 2

theorem ratio_mono (ha : 0 < a) (hx : 0 ≤ x) (l : x ≤ y) :
    x/max a x ≤ y/max a y := by
  have z := hx.trans l
  rw [div_le_div_iff₀ (ha.trans_le (le_max_left _ _)) (ha.trans_le (le_max_left _ _))]
  rcases max_choice a y with k|k
  · rw [k]
    exact (mul_le_mul_of_nonneg_right l ha.le).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) z)
  · rw [k,mul_comm x]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) z

theorem scaled_shelf (x : ℝ) (b a : ℝ) :
    x^2*shelf b a x = max (x^2) (b^2*(x/max a x)^2) := by
  rw [shelf,mul_max_of_nonneg _ _ (sq_nonneg _),mul_one,div_pow]
  congr 1
  ring

theorem shelf_profile (p : Scales L b a) : Profile L (shelf b a) := by
  refine ⟨p.valid,?_,outer_part p p.outer,fun x _ => shelf_bound p x,
    (shelf_decreases p).antitoneOn unit,?_⟩
  · have h (x : ℝ) : 0 < max a x := p.core.trans_le (le_max_left _ _)
    exact continuousOn_const.sup (continuousOn_const.div
      ((continuousOn_const.sup continuousOn_id).pow 2) fun x _ => pow_ne_zero _ (h x).ne')
  · intro x hx y hy k
    change x^2*shelf b a x ≤ y^2*shelf b a y
    rw [scaled_shelf x,scaled_shelf y]
    have m := ratio_mono p.core hx.1 k
    exact max_le_max (pow_le_pow_left₀ hx.1 k 2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (div_nonneg hx.1 (hx.1.trans (le_max_right _ _))) m 2) (sq_nonneg _))

end Halo
