module

public import Probe.Disk

/-! Support values for arbitrary marginals, including single-level inputs. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

def peak (a d g x y : ℝ) := support (a*x) (d*y) (g*Real.sqrt (x*y))

theorem peak_eq (e : Split x y) (a d g : ℝ) : peak a d g x y = corner a d g x y := by
  unfold peak support corner rad
  rw [mul_pow,Real.sq_sqrt e.mul,← mul_assoc (4:ℝ) (g^2),← mul_assoc (4*g^2) x y]

theorem Cone.zero_left (e : Cone 0 y r s z) : r=0 ∧ z=0 := by
  have p := abs_nonpos_iff.mp e.left
  have v := e.plus
  rw [p,add_zero,zero_mul] at v
  exact ⟨p,sq_eq_zero_iff.mp (le_antisymm v (sq_nonneg _))⟩

theorem Cone.zero_right (e : Cone x 0 r s z) : s=0 ∧ z=0 := by
  have p := abs_nonpos_iff.mp e.right
  have v := e.plus
  rw [p,add_zero,mul_zero] at v
  exact ⟨p,sq_eq_zero_iff.mp (le_antisymm v (sq_nonneg _))⟩

theorem weighted_le (p : |r| ≤ x) (a : ℝ) : a*r ≤ |a| *x := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left p (abs_nonneg _)

theorem Cone.upper (e : Cone x y r s z) (w : Split x y) (a d g : ℝ) :
    objective a d g r s z ≤ corner a d g x y := by
  rcases w.left.eq_or_lt with h|h
  · subst x
    obtain ⟨rfl,rfl⟩ := e.zero_left
    refine le_trans ?_ (le_max_left _ _)
    simpa [objective,abs_mul,abs_of_nonneg w.right] using weighted_le e.right d
  rcases w.right.eq_or_lt with k|k
  · subst y
    obtain ⟨rfl,rfl⟩ := e.zero_right
    refine le_trans ?_ (le_max_left _ _)
    simpa [objective,abs_mul,abs_of_nonneg w.left] using weighted_le e.left a
  have f := Real.sqrt_pos.mpr (mul_pos h k)
  have v := (e.normalize h k).bound (a*x) (d*y) (g*Real.sqrt (x*y))
  rw [← peak_eq w,peak]
  apply le_trans (le_of_eq _) v
  unfold objective
  field_simp

theorem choose_pair (e : Split x y) (a d g : ℝ) :
    ∃ r s z, Cone x y r s z ∧ objective a d g r s z = corner a d g x y := by
  obtain ⟨r,s,z,k,h⟩ := support_attained (a*x) (d*y) (g*Real.sqrt (x*y))
  refine ⟨_,_,_,k.scale e.left e.right,?_⟩
  rw [← peak_eq e,peak,← h]
  unfold objective
  ring

end Probe
