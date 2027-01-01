module

public import Probe.Variation
public import Probe.Envelope

/-! A single coefficient metric controls every prior simultaneously. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

variable {P Q S T : Process} {e : ℝ}

structure Close (e : ℝ) (P S : Process) : Prop where
  first : Law P
  second : Law S
  up : Near e P.up S.up
  down : Near e P.down S.down
  amp : ‖P.amp-S.amp‖ ≤ e

theorem lin_bound (u : Unit r) (m : |a| ≤ e) (n : |b| ≤ e) : |lin a b r| ≤ e := by
  have v := sub_nonneg.mpr u.2
  have k := (abs_le.mp m)
  have j := (abs_le.mp n)
  unfold lin
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left k.1 u.1,mul_le_mul_of_nonneg_left k.2 u.1,
    mul_le_mul_of_nonneg_left j.1 v,mul_le_mul_of_nonneg_left j.2 v]

theorem lin_close (u : Unit r) (m : Joint e a A) (n : Joint e b B) :
    Joint e (lin a b r) (lin A B r) := by
  refine ⟨lin_bound u m.l n.l,lin_bound u m.r n.r,?_⟩
  unfold Near
  rw [show lin a b r-lin A B r = lin (a-A) (b-B) r by unfold lin;ring]
  exact lin_bound u m.err n.err

theorem prob_joint (h : Unit a) (k : Unit b) (p : Near e a b) :
    Joint e a b ∧ Joint e (1-a) (1-b) := by
  have f (x : ℝ) (w : Unit x) : |x| ≤ 1 ∧ |1-x| ≤ 1 := by
    rw [abs_of_nonneg w.1,abs_of_nonneg (sub_nonneg.mpr w.2)]
    exact ⟨w.2,sub_le_self _ w.1⟩
  refine ⟨⟨(f a h).1,(f b k).1,p⟩,⟨(f a h).2,(f b k).2,?_⟩⟩
  rwa [Near,show 1-a-(1-b) = -(a-b) by ring,abs_neg]

theorem pop_error (p : Close e P S) (q : Close e Q T) (u : Unit r) :
    Joint e (aa P Q r) (aa S T r) ∧ Joint e (bb P Q r) (bb S T r) ∧
    Joint e (cc P Q r) (cc S T r) ∧ Joint e (dd P Q r) (dd S T r) := by
  have m := prob_joint p.first.1 p.second.1 p.up
  have n := prob_joint q.first.1 q.second.1 q.up
  have a := prob_joint p.first.2.1 p.second.2.1 p.down
  have b := prob_joint q.first.2.1 q.second.2.1 q.down
  exact ⟨lin_close u m.2 n.2,lin_close u m.1 n.1,lin_close u a.1 b.1,lin_close u a.2 b.2⟩

theorem amp_cap (p : Law P) : ‖P.amp‖ ≤ 1 := by
  have w := mul_le_of_le_one_right (sub_nonneg.mpr p.1.2) (sub_le_self 1 p.2.1.1)
  nlinarith only [p.2.2,w,p.1.1,sq_nonneg (‖P.amp‖-1)]

theorem mix_gate {x y : ℂ} (u : Unit r) (p : ‖x‖ ≤ e) (q : ‖y‖ ≤ e) :
    ‖(r:ℂ)*x-(1-(r:ℂ))*y‖ ≤ e := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg u.1,
    abs_of_nonneg (sub_nonneg.mpr u.2)]
  linarith only [mul_le_mul_of_nonneg_left p u.1,mul_le_mul_of_nonneg_left q (sub_nonneg.mpr u.2)]

theorem zz_close (p : Close e P S) (q : Close e Q T) (u : Unit r) :
    Joint e ‖zz P Q r‖ ‖zz S T r‖ := by
  refine ⟨?_,?_,(abs_norm_sub_norm_le _ _).trans ?_⟩
  · rw [abs_of_nonneg (norm_nonneg _)]
    exact mix_gate u (amp_cap p.first) (amp_cap q.first)
  · rw [abs_of_nonneg (norm_nonneg _)]
    exact mix_gate u (amp_cap p.second) (amp_cap q.second)
  rw [show zz P Q r-zz S T r = (r:ℂ)*(P.amp-S.amp)-(1-(r:ℂ))*(Q.amp-T.amp) by unfold zz;ring]
  exact mix_gate u p.amp q.amp

theorem uniform_margin (p : Close e P S) (q : Close e Q T) (u : Unit r) :
    |margin P Q r-margin S T r| ≤ 7*e := by
  obtain ⟨a,b,c,d⟩ := pop_error p q u
  exact margin_error a b c d (zz_close p q u)

end Probe
