module

public import Probe.Solo
public import Probe.Answer

/-! Exact unassisted value by a second evaluation of the same formula. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

def edge (a b c d : ℝ) := max (|a|+|b|) (|d|+|c|)
def alone (a b c d g : ℝ) := max (edge a b c d) (score (a-b) 0 0 (d-c) g)

theorem axes (a b : ℝ) : max |a+b| |a-b| = |a|+|b| := by
  refine le_antisymm (max_le (abs_add_le _ _) (abs_sub _ _)) ?_
  have p := le_abs_self (a+b)
  have q := neg_le_abs (a+b)
  have r := le_abs_self (a-b)
  have t := neg_le_abs (a-b)
  rw [le_max_iff]
  rcases le_total 0 a with e|e
  · rw [abs_of_nonneg e]
    rcases le_total 0 b with v|v
    · exact Or.inl (by rw [abs_of_nonneg v];linarith only [p])
    · exact Or.inr (by rw [abs_of_nonpos v];linarith only [r])
  · rw [abs_of_nonpos e]
    rcases le_total 0 b with v|v
    · exact Or.inr (by rw [abs_of_nonneg v];linarith only [t])
    · exact Or.inl (by rw [abs_of_nonpos v];linarith only [q])

theorem solo_left (a b c d g : ℝ) : solo a b c d g 1 0 = |a|+|b| := by
  simpa [solo,corner,rad,Real.sqrt_sq_eq_abs] using axes a b

theorem solo_right (a b c d g : ℝ) : solo a b c d g 0 1 = |d|+|c| := by
  simpa [solo,corner,rad,Real.sqrt_sq_eq_abs,add_comm] using axes c d

theorem edge_le (a b c d g : ℝ) : edge a b c d ≤ score a b c d g := by
  have e := (settled a b c d g).1
  apply max_le
  · simpa only [assist,mono_L (abs_nonneg _)] using e _ _ pureL
  · simpa only [assist,mono_R (abs_nonneg _)] using e _ _ pureR

theorem other_trace (f : Split x y) (a b c d : ℝ) :
    |(a-b)*x+(d-c)*y| ≤ edge a b c d := by
  simpa [edge,sub_eq_add_neg,add_comm |c| |d|] using control_trace f a (-b) d (-c)

theorem solo_shadow (f : Split x y) (a b c d g : ℝ) :
    assist (a-b) 0 0 (d-c) g x y =
    max |(a-b)*x+(d-c)*y| (contrast a b c d g x y) := by
  rw [assist_corner f,corner,rad,contrast]
  simp only [abs_zero,zero_mul,zero_add]
  rw [show (a-b)*x-(d-c)*y = a*x-d*y+(c*y-b*x) by ring]

theorem unassisted (a b c d g : ℝ) : AtTop (solo a b c d g) (alone a b c d g) := by
  obtain ⟨f,x,y,e,w⟩ := settled (a-b) 0 0 (d-c) g
  unfold alone
  constructor
  · intro u v h
    have t := f u v h
    rw [solo_shadow h] at t
    rw [solo_branches h]
    exact max_le_max (control_trace h _ _ _ _) (max_le_iff.mp t).2
  · rcases le_or_gt (score (a-b) 0 0 (d-c) g) (edge a b c d) with p|p
    · rw [max_eq_left p,edge]
      rcases le_total (|a|+|b|) (|d|+|c|) with v|v
      · exact ⟨0,1,pureR,by rw [solo_right,max_eq_right v]⟩
      · exact ⟨1,0,pureL,by rw [solo_left,max_eq_left v]⟩
    · rw [max_eq_right p.le]
      refine ⟨x,y,e,?_⟩
      rw [solo_shadow e] at w
      have h := (other_trace e a b c d).trans_lt p
      have t : contrast a b c d g x y = score (a-b) 0 0 (d-c) g := by
        rcases max_choice |(a-b)*x+(d-c)*y| (contrast a b c d g x y) with r|r
        · linarith only [r,w,h]
        · exact r.symm.trans w
      rw [solo_branches e,t,max_eq_right ((control_trace e a b c d).trans p.le)]

end Probe
