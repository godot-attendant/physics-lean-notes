module

public import Probe.Orbit

/-! Uniform perturbation bounds across sign changes and ties. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

variable {e f : ℝ}

def Near (e x y : ℝ) := |x-y| ≤ e

structure Joint (e x y : ℝ) : Prop where
  l : |x| ≤ 1
  r : |y| ≤ 1
  err : Near e x y

theorem Near.maximal (p : Near e a b) (q : Near e c d) :
    Near e (max a c) (max b d) := by
  simp only [Near,abs_sub_le_iff] at *
  exact ⟨(max_sub_max_le_max _ _ _ _).trans (max_le p.1 q.1),
         (max_sub_max_le_max _ _ _ _).trans (max_le p.2 q.2)⟩

theorem Near.add (p : Near e a b) (q : Near f c d) : Near (e+f) (a+c) (b+d) := by
  simp only [Near,abs_sub_le_iff] at *
  constructor <;> linarith

theorem Near.sub (p : Near e a b) (q : Near f c d) : Near (e+f) (a-c) (b-d) := by
  simp only [Near,abs_sub_le_iff] at *
  constructor <;> linarith

theorem Near.mul (p : Near e a b) (q : Near f c d) (g : |a| ≤ A) (h : |d| ≤ D) :
    Near (A*f+e*D) (a*c) (b*d) := by
  unfold Near at *
  rw [show a*c-b*d = a*(c-d)+(a-b)*d by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul g q (abs_nonneg _) ((abs_nonneg _).trans g))
    (mul_le_mul p h (abs_nonneg _) ((abs_nonneg _).trans p))

theorem Near.half (p : Near e a b) : Near (e/2) (a/2) (b/2) := by
  simp only [Near,abs_sub_le_iff] at *
  constructor <;> linarith

theorem Joint.mag (p : Joint e a b) : Joint e |a| |b| :=
  ⟨by simpa using p.l,by simpa using p.r,(abs_abs_sub_abs_le _ _).trans p.err⟩

theorem Joint.product (p : Joint e a b) (q : Joint e c d) : Near (2*e) (a*c) (b*d) := by
  rw [show 2*e=1*e+e*1 by ring]
  exact p.err.mul q.err p.l q.r

theorem Joint.cost (p : Joint e a A) (q : Joint e b B) (u : Joint e c C) (v : Joint e d D) :
    Near (6*e) (|a| *(|a|+|b| -(|d|+|c|))) (|A| *(|A|+|B| -(|D|+|C|))) := by
  have w := (p.mag.err.add q.mag.err).sub (v.mag.err.add u.mag.err)
  have k : |(|A|+|B|) -(|D|+|C|)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [p.r,q.r,u.r,v.r,abs_nonneg A,abs_nonneg B,abs_nonneg C,abs_nonneg D]
  rw [show 6*e = 1*(e+e+(e+e))+e*2 by ring]
  exact p.mag.err.mul w p.mag.l k

theorem penalty_max (a b c d : ℝ) :
    penalty a b c d =
    max (|a| *(|a|+|b| -(|d|+|c|))) (|d| *(|d|+|c| -(|a|+|b|))) / 2 := by
  unfold penalty
  rcases le_total (|a|+|b|) (|d|+|c|) with h|h
  · have m := sub_nonpos.mpr h
    have n := sub_nonneg.mpr h
    rw [max_eq_left m,max_eq_right n,max_eq_right
      ((mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) m).trans (mul_nonneg (abs_nonneg _) n)),
      mul_zero,zero_add]
  · have m := sub_nonpos.mpr h
    have n := sub_nonneg.mpr h
    rw [max_eq_right n,max_eq_left m,max_eq_left
      ((mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) m).trans (mul_nonneg (abs_nonneg _) n)),
      mul_zero,add_zero]

theorem margin_error (p : Joint e a A) (q : Joint e b B)
    (u : Joint e c C) (v : Joint e d D) (z : Joint e g h) :
    Near (7*e) (g^2-loss a b c d) (h^2-loss A B C D) := by
  have k := ((p.cost q u v).maximal (v.cost u q p)).half
  have t : 0 ≤ e := (abs_nonneg _).trans p.err
  have m := (p.product v).maximal (show Near (2*e) 0 0 by simp [Near,t])
  rw [loss,loss,penalty_max,penalty_max,pow_two,pow_two,show 7*e=2*e+(2*e+6*e/2) by ring]
  exact (z.product z).sub (m.add k)

end Probe
