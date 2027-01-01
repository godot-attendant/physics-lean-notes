module

public import Halo.Kernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Exact change of variables for the angular average of the inverse-square distance. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

abbrev angles := Set.uIcc (-1:ℝ) 1
def move (z t : ℝ) := (z+t)/(1+z*t)
def jac (z t : ℝ) := (1-z^2)/(1+z*t)^2
def source (z t : ℝ) := 1/(1+z^2-2*z*t)

theorem angle_le (h : t ∈ angles) : -1 ≤ t ∧ t ≤ 1 := by
  rwa [angles,Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at h

theorem angle_sq (h : t ∈ angles) : t^2 ≤ 1 := by
  obtain ⟨a,b⟩ := angle_le h
  linarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr a)]

theorem move_positive (p : Exterior z) (h : t ∈ angles) : 0 < 1+z*t := by
  linarith only [p.2,mul_le_mul_of_nonneg_left (angle_le h).1 p.1]

theorem move_inside (p : Exterior z) (h : t ∈ angles) : move z t ≤ 1 := by
  rw [move,div_le_iff₀ (move_positive p h)]
  linarith only [mul_nonneg (sub_nonneg.mpr p.2.le) (sub_nonneg.mpr (angle_le h).2)]

theorem source_positive (p : Exterior z) (h : t ≤ 1) : 0 < 1+z^2-2*z*t := by
  linarith only [mul_le_mul_of_nonneg_left h p.1,sq_pos_of_ne_zero (sub_ne_zero.mpr p.2.ne)]

theorem move_deriv (p : Exterior z) (h : t ∈ angles) :
    HasDerivAt (move z) (jac z t) t := by
  have u : HasDerivAt (fun x => z+x) 1 t := (hasDerivAt_id' t).const_add z
  have v : HasDerivAt (fun x => 1+z*x) z t := by
    simpa using ((hasDerivAt_id' t).const_mul z).const_add 1
  have w := u.div v (move_positive p h).ne'
  change HasDerivAt (move z) ((1*(1+z*t)-(z+t)*z)/(1+z*t)^2) t at w
  rwa [show 1*(1+z*t)-(z+t)*z = 1-z^2 by ring] at w

theorem angular_identity (p : Exterior z) (h : t ∈ angles) :
    source z (move z t)*jac z t = kernel z t := by
  have a := move_positive p h
  have b := source_positive p (move_inside p h)
  have c := kernel_denom p (angle_sq h)
  unfold source jac kernel
  rw [one_div,inv_mul_eq_div, div_eq_div_iff b.ne' c.ne']
  unfold move
  field_simp
  ring

theorem angular_subst (p : Exterior z) :
    (∫ t in (-1:ℝ)..1, kernel z t) = ∫ t in (-1:ℝ)..1, source z t := by
  have c : ContinuousOn (jac z) angles :=
    continuousOn_const.div
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)
      (fun _ hx => pow_ne_zero _ (move_positive p hx).ne')
  have d : ContinuousOn (source z) (move z '' angles) := by
    apply continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
    rintro _ ⟨x,hx,rfl⟩
    exact (source_positive p (move_inside p hx)).ne'
  have e := intervalIntegral.integral_comp_mul_deriv' (a := -1) (b := 1)
    (fun _ h => move_deriv p h) c d
  have a : move z (-1) = -1 := (div_eq_iff (by linarith only [p.2] :
    1+z*(-1) ≠ 0)).mpr (by ring)
  have b : move z 1 = 1 := (div_eq_iff (by linarith only [p.1] :
    1+z*1 ≠ 0)).mpr (by ring)
  rw [a,b] at e
  rw [← e]
  exact intervalIntegral.integral_congr fun _ h => (angular_identity p h).symm

theorem angular_weight (p : Exterior z) :
    omega z = (∫ t in (-1:ℝ)..1, source z t)/2 := by
  have c : ContinuousOn (kernel z) angles :=
    continuousOn_const.div
      (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2)))
      (fun _ h => (kernel_denom p (angle_sq h)).ne')
  have d : ContinuousOn (kernel z) (Set.Icc (-1:ℝ) 0) :=
    c.mono (fun _ h => by
      rw [angles,Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      exact ⟨h.1,h.2.trans zero_le_one⟩)
  have u : (∫ t in (-1:ℝ)..0, kernel z t) = omega z := by
    have a := intervalIntegral.integral_comp_neg (a := 0) (b := 1) (kernel z)
    rw [neg_zero] at a
    rw [← a]
    simp only [kernel,omega,neg_sq]
  rw [← angular_subst p,← intervalIntegral.integral_add_adjacent_intervals
    (d.intervalIntegrable_of_Icc (by norm_num))
    ((kernel_cont p).intervalIntegrable_of_Icc zero_le_one),u]
  unfold omega
  ring

end Halo
