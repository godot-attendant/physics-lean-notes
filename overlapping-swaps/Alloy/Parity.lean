module

public import Alloy.Square

/-! Three flips can instead preserve or cool an interacting parity law. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

/-- Chance that exactly one or three of three independent coins fire. -/
def oddThree (t : ℝ) := 3*t*(1-t)^2 + t^3

theorem odd_net (t : ℝ) : oddThree t - t*oddThree 1 = 2*t*(1-t)*(1-2*t) := by
  unfold oddThree
  ring

theorem parity_cooling (ht : 1/2 < t) (ht' : t < 1) :
    oddThree t - t*oddThree 1 < 0 := by
  rw [odd_net]
  exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)

theorem parity_balanced : oddThree (1/2) = 1/2 * oddThree 1 := by
  norm_num [oddThree]

theorem parity_heating (ht : 0 < t) (ht' : t < 1/2) :
    0 < oddThree t - t*oddThree 1 := by
  rw [odd_net]
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

end Alloy
