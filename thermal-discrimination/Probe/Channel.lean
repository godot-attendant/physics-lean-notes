module

public import Probe.Reduction

/-! Phase-covariant channels, prior-weighted Choi entries and affine endpoints. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

structure Process where
  up : ℝ
  down : ℝ
  amp : ℂ

def Law (P : Process) :=
  P.up ∈ Set.Icc (0:ℝ) 1 ∧ P.down ∈ Set.Icc (0:ℝ) 1 ∧
    ‖P.amp‖^2 ≤ (1-P.up)*(1-P.down)

def lin (u v r : ℝ) := r*u-(1-r)*v
def bias (r : ℝ) := 2*r-1
def aa (P Q : Process) (r : ℝ) := lin (1-P.up) (1-Q.up) r
def bb (P Q : Process) (r : ℝ) := lin P.up Q.up r
def cc (P Q : Process) (r : ℝ) := lin P.down Q.down r
def dd (P Q : Process) (r : ℝ) := lin (1-P.down) (1-Q.down) r
def zz (P Q : Process) (r : ℝ) := (r:ℂ)*P.amp - (1-(r:ℂ))*Q.amp
def bayes (P Q : Process) (r : ℝ) :=
  score (aa P Q r) (bb P Q r) (cc P Q r) (dd P Q r) ‖zz P Q r‖
def pay (P Q : Process) (r : ℝ) (H : Test) :=
  payoff (aa P Q r) (bb P Q r) (cc P Q r) (dd P Q r) (zz P Q r) H

theorem columns (P Q : Process) (r : ℝ) :
    aa P Q r + bb P Q r = bias r ∧ cc P Q r + dd P Q r = bias r := by
  unfold aa bb cc dd lin bias
  constructor <;> ring

theorem lin_complement (u v r : ℝ) : lin (1-u) (1-v) r = bias r-lin u v r := by
  unfold lin bias
  ring

theorem pay_affine (P Q : Process) (H : Test) (r t x y : ℝ) (w : x+y=1) :
    pay P Q (x*r+y*t) H = x*pay P Q r H+y*pay P Q t H := by
  have v : y=1-x := by linarith only [w]
  rw [v]
  simp only [pay,payoff,aa,bb,cc,dd,lin,zz,map_sub,map_mul,Complex.conj_ofReal,
    map_one,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  ring

theorem bayes_convex (P Q : Process) (r t : ℝ) (w : Split x y) :
    bayes P Q (x*r+y*t) ≤ x*bayes P Q r+y*bayes P Q t := by
  obtain ⟨H,l,m,z,e,h⟩ := (full_sdp (aa P Q (x*r+y*t)) (bb P Q (x*r+y*t))
    (cc P Q (x*r+y*t)) (dd P Q (x*r+y*t)) (zz P Q (x*r+y*t))).2
  change pay P Q (x*r+y*t) H = bayes P Q (x*r+y*t) at h
  have f (a : ℝ) : pay P Q a H ≤ bayes P Q a := (full_sdp _ _ _ _ _).1 _ _ _ _ e
  rw [← h,pay_affine P Q H r t x y w.total]
  exact add_le_add (mul_le_mul_of_nonneg_left (f r) w.left) (mul_le_mul_of_nonneg_left (f t) w.right)

end Probe
