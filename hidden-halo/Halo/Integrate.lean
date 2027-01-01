module

public import Halo.Shelf
public import Halo.Moment

/-! Integrals over the core, inverse-square region and exterior of a single profile. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

open MeasureTheory

def part (f : ℝ → ℝ) (a b : ℝ) := ∫ x in a..b, shell x*f x

theorem constant_part (a b t : ℝ) : part (fun _ => t) a b = t*(b^3-a^3) := by
  unfold part shell
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

theorem part_congr (l : a ≤ b) (q : ∀ x ∈ Set.Icc a b, f x = g x) :
    part f a b = part g a b := by
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le l]
  intro x h
  exact congrArg (shell x * ·) (q x h)

theorem three_parts (p : ContinuousOn f unit) (u : 0 ≤ a) (l : a ≤ b) (v : b ≤ 1) :
    first shell f = part f 0 a + part f a b + part f b 1 := by
  have r : ContinuousOn (fun x => shell x*f x) unit := volume_response.continuous.mul p
  have h (x y : ℝ) (a0 : 0 ≤ x) (e : x ≤ y) (b1 : y ≤ 1) :
      IntervalIntegrable (fun x => shell x*f x) volume x y :=
    ContinuousOn.intervalIntegrable_of_Icc e (r.mono (Set.Icc_subset_Icc a0 b1))
  unfold first part
  rw [intervalIntegral.integral_add_adjacent_intervals (h _ _ le_rfl u (l.trans v))
    (h _ _ u l v),intervalIntegral.integral_add_adjacent_intervals
    (h _ _ le_rfl (u.trans l) v) (h _ _ (u.trans l) v le_rfl)]

theorem wing_mass (p : Scales L b a) :
    part (shelf b a) a b = 3*b^2*(b-a) := by
  have e : part (shelf b a) a b = ∫ _ : ℝ in a..b, 3*b^2 := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le p.order]
    intro x h
    have v := p.core.trans_le h.1
    change shell x * shelf b a x = 3*b^2
    rw [middle p h.1 h.2,shell]
    field_simp
  rw [e,intervalIntegral.integral_const,smul_eq_mul,mul_comm]

theorem inv_sq_integral (z : 0 < a) (l : a ≤ b) :
    (∫ x in a..b, (x^2)⁻¹) = a⁻¹-b⁻¹ := by
  have m (x : ℝ) (h : x ∈ Set.Icc a b) := (z.trans_le h.1).ne'
  have q : ContinuousOn (fun x : ℝ => (x^2)⁻¹) (Set.Icc a b) :=
    (continuousOn_id.pow 2).inv₀ (fun x h => pow_ne_zero 2 (m x h))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => -x⁻¹) _
      (ContinuousOn.intervalIntegrable_of_Icc l q)]
  · ring
  · rw [Set.uIcc_of_le l]
    intro x h
    have d := (hasDerivAt_inv (m x h)).neg
    rw [neg_neg] at d
    exact d

theorem wing_light (p : Scales L b a) :
    part (fun x => (shelf b a x)^2) a b = 3*b^4*(a⁻¹-b⁻¹) := by
  have e : part (fun x => (shelf b a x)^2) a b = ∫ x in a..b, 3*b^4*(x^2)⁻¹ := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le p.order]
    intro x h
    have v := p.core.trans_le h.1
    change shell x * (shelf b a x)^2 = _
    rw [middle p h.1 h.2,shell]
    field_simp
  rw [e,intervalIntegral.integral_const_mul,inv_sq_integral p.core p.order]

end Halo
