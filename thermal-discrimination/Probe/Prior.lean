module

public import Probe.Budget

/-! An indefinite Choi corner occupies at most one prior interval. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

variable {P Q : Process}

def capTerm (P Q : Process) :=
  (2-P.up-Q.up)*(2-P.down-Q.down)-‖P.amp+Q.amp‖^2

def slack (P : Process) := (1-P.up)*(1-P.down)-‖P.amp‖^2

theorem cut_quad (P Q : Process) (r : ℝ) :
    cut P Q r = r*(1-r)*capTerm P Q - r*slack P - (1-r)*slack Q := by
  simp only [cut,zz,aa,dd,lin,capTerm,slack,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem cap_positive (e : Law P) (f : Law Q) (u : Unit r) (w : 0 < cut P Q r) :
    0 < capTerm P Q := by
  rw [cut_quad] at w
  have k : 0 ≤ slack P := sub_nonneg.mpr e.2.2
  have n : 0 ≤ slack Q := sub_nonneg.mpr f.2.2
  have l := sub_nonneg.mpr u.2
  by_contra! t
  linarith only [w,mul_nonneg l n,mul_nonneg u.1 k,
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg u.1 l) t]

theorem chord_cut (p : Split x y) (P Q : Process) (a b : ℝ) :
    cut P Q (x*a+y*b) = x*cut P Q a + y*cut P Q b +
      x*y*(a-b)^2*capTerm P Q := by
  rw [cut_quad,cut_quad,cut_quad,show y=1-x by linarith only [p.total]]
  ring

theorem connected_cut (e : Law P) (f : Law Q) :
    Interval (fun t => Unit t ∧ 0 < cut P Q t) := by
  intro i j k a b w h
  obtain ⟨x,y,p,rfl⟩ := between a b
  have d := cap_positive e f w.1 w.2
  have u : 0 < x*cut P Q i + y*cut P Q k := by
    rcases p.left.eq_or_lt with t|t
    · subst x
      rw [show y=1 by linarith only [p.total],zero_mul,one_mul,zero_add]
      exact h.2
    exact add_pos_of_pos_of_nonneg (mul_pos t w.2) (mul_nonneg p.right h.2.le)
  refine ⟨⟨w.1.1.trans a.le,b.le.trans h.1.2⟩,?_⟩
  rw [chord_cut p]
  exact add_pos_of_pos_of_nonneg u (mul_nonneg (mul_nonneg p.mul (sq_nonneg _)) d.le)

theorem cancelled (P Q : Process) : Interval (fun t => zz P Q t = 0) := by
  intro i j k a b w h
  obtain ⟨x,y,p,rfl⟩ := between a b
  have m : zz P Q (x*i+y*k) = (x:ℂ)*zz P Q i+(y:ℂ)*zz P Q k := by
    rw [show y=1-x by linarith only [p.total]]
    unfold zz
    push_cast
    ring
  rw [m,w,h,mul_zero,mul_zero,add_zero]

end Probe
