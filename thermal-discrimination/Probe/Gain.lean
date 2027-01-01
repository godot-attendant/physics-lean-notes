module

public import Probe.Basic

/-! A cancellation-resistant radical for the gain above the heavier endpoint. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

def span (A D h : ℝ) := A+D+h
def pivot (A D h t : ℝ) := A*h*(2*D+h)+span A D h*t
def quadratic (A D h t : ℝ) := 2*t+4*A*(D+h)+h*(2*D+h)-(span A D h)^2
def discriminant (A D h t : ℝ) := (pivot A D h t)^2+quadratic A D h t*t^2
def denom (A D h t : ℝ) := pivot A D h t+Real.sqrt (discriminant A D h t)
def gain (A D h t : ℝ) := t^2 / denom A D h t

structure Active (A D h t : ℝ) : Prop where
  a : 0 ≤ A
  d : 0 ≤ D
  gap : 0 ≤ h
  strict : 0 < t

theorem Active.pivot_bound (e : Active A D h t) :
    span A D h*t ≤ pivot A D h t := by
  have a := e.a
  have d := e.d
  have h0 := e.gap
  exact le_add_of_nonneg_left (by positivity)

theorem Active.pivot_pos (e : Active A D h t) : 0 ≤ pivot A D h t :=
  le_trans (mul_nonneg (add_nonneg (add_nonneg e.a e.d) e.gap) e.strict.le) e.pivot_bound

theorem disc_expand (A D h t : ℝ) :
    discriminant A D h t = (A*h*(2*D+h))^2 + 2*A*h*(2*D+h)*span A D h*t +
      (2*t+4*A*(D+h)+h*(2*D+h))*t^2 := by
  unfold discriminant pivot quadratic
  ring

theorem Active.disc_bound (e : Active A D h t) :
    2*t*t^2 ≤ discriminant A D h t := by
  have a := e.a
  have d := e.d
  have h0 := e.gap
  have t0 := e.strict
  rw [disc_expand]
  unfold span
  exact le_add_of_nonneg_of_le (by positivity)
    (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
      (sq_nonneg _))

theorem Active.disc_pos (e : Active A D h t) : 0 < discriminant A D h t :=
  lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) e.strict) (pow_pos e.strict _)) e.disc_bound

theorem Active.denom_pos (e : Active A D h t) : 0 < denom A D h t :=
  add_pos_of_nonneg_of_pos e.pivot_pos (Real.sqrt_pos.mpr e.disc_pos)

theorem Active.gain_pos (e : Active A D h t) : 0 < gain A D h t :=
  div_pos (pow_pos e.strict _) e.denom_pos

theorem Active.gain_spec (e : Active A D h t) :
    gain A D h t * denom A D h t = t^2 :=
  div_mul_cancel₀ _ e.denom_pos.ne'

theorem Active.identity (e : Active A D h t) :
    quadratic A D h t*(gain A D h t)^2 + 2*pivot A D h t*gain A D h t = t^2 := by
  have v := e.denom_pos
  have q := Real.sq_sqrt e.disc_pos.le
  unfold discriminant at q
  unfold gain
  field_simp
  unfold denom discriminant
  linear_combination -(t^2)*q

end Probe
