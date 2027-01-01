module

public import Probe.Gain

/-! The supporting quadratic has rank one and an interior zero. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

def leftQ (A g : ℝ) := g*(2*A+g)
def rightQ (D h g : ℝ) := (h+g)*(2*D+h+g)
def middle (A D h t g : ℝ) := t-span A D h*g-g^2

theorem Active.smaller (e : Active A D h t) :
    2*t*gain A D h t ≤ Real.sqrt (discriminant A D h t) := by
  apply le_of_mul_le_mul_right _ e.denom_pos
  rw [mul_assoc,e.gain_spec]
  have v := Real.sqrt_nonneg (discriminant A D h t)
  have k := Real.sq_sqrt e.disc_pos.le
  unfold denom
  linarith only [k,e.disc_bound,mul_nonneg v e.pivot_pos]

theorem Active.middle_pos (e : Active A D h t) : 0 < middle A D h t (gain A D h t) := by
  have v := add_le_add e.pivot_bound e.smaller
  have k := mul_le_mul_of_nonneg_left v e.gain_pos.le
  unfold middle
  have a := e.gain_spec
  unfold denom at a
  apply pos_of_mul_pos_left (b := t) _ e.strict.le
  linarith only [k,a,mul_pos e.strict (pow_pos e.gain_pos 2)]

structure Contact (A D h t g : ℝ) : Prop where
  pos : 0 < g
  left : 0 < leftQ A g
  right : 0 < rightQ D h g
  mid : 0 < middle A D h t g
  rank_one : leftQ A g * rightQ D h g = (middle A D h t g)^2

theorem Active.contact (e : Active A D h t) : Contact A D h t (gain A D h t) := by
  have a := e.a
  have d := e.d
  have h0 := e.gap
  have v := e.gain_pos
  refine ⟨v,?_,?_,e.middle_pos,?_⟩
  · unfold leftQ
    positivity
  · unfold rightQ
    positivity
  · have k := e.identity
    generalize gain A D h t = g at k ⊢
    unfold leftQ rightQ middle span
    unfold quadratic pivot span at k
    linarith only [k]

theorem support_identity (A D h U g x y : ℝ) :
    leftQ A g*x^2-2*middle A D h (2*U-A*h) g*x*y+rightQ D h g*y^2 =
    (A*x+D*y+h*y+g*(x+y))^2 - ((A*x+D*y)^2+4*U*x*y) := by
  unfold leftQ rightQ middle span
  ring

theorem Contact.square (e : Contact A D h t g) (x y : ℝ) :
    leftQ A g*(leftQ A g*x^2-2*middle A D h t g*x*y+rightQ D h g*y^2) =
      (leftQ A g*x-middle A D h t g*y)^2 := by
  linear_combination y^2*e.rank_one

end Probe
