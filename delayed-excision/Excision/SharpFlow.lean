module

public import Excision.Flow

/-! A mass with a finite accretion onset realizes the worst stationary margin. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

theorem ramp_mass {g : ℝ} (b : 0 ≤ g) (r : 0 < R) :
    Trend g (fun v => R+g*max 0 v) := by
  refine ⟨b,fun v => add_pos_of_pos_of_nonneg r (mul_nonneg b (le_max_left _ _)),?_,?_⟩
  · intro x y k
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le_max le_rfl k) b)
  · intro x y k
    have d : max 0 y-max 0 x ≤ y-x := by
      apply sub_le_iff_le_add.mpr
      have a := le_max_left (0:ℝ) x
      have c := le_max_right (0:ℝ) x
      exact max_le (by linarith) (by linarith)
    linarith only [mul_le_mul_of_nonneg_left d b]

theorem attain_margin (p : Limits) (r : 0 < R) :
    ∃ F H, Trend (influx p.rate) F ∧ linked F H ∧ H 0 = R ∧
      speed F 0 (p.hi*R) 0 = margin p := by
  let D := floorRatio p * (p.hi*R)
  have e := mul_pos (hi_pos p) r
  have d : 0 < D := mul_pos (by linarith [floor_gt p]) e
  have z := ramp_mass (influx_range p.growing.le).1 d
  have w := advance z (-(p.hi*R))
  obtain ⟨H,_,j⟩ := physical_horizon p.growing.le w
  refine ⟨_,H,w,j,?_,?_⟩
  · symm
    apply root_unique p.growing.le w j
    have l : 0 ≤ R+-(p.hi*R) := by nlinarith [p.interior]
    rw [zero_add,max_eq_right l]
    unfold D floorRatio
    have h := hi_pos p
    field_simp
    ring
  · rw [speed,zero_add,add_neg_cancel,max_self,mul_zero,add_zero]
    unfold D
    rw [mul_div_cancel_right₀ _ e.ne']
    rfl

end Excision
