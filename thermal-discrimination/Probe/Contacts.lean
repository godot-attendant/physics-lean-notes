module

public import Probe.Envelope
public import Probe.Orbit

/-! A convex value meets any one affine lower bound on a single interval. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

variable {P Q : Process}

def Interval (H : ℝ → Prop) :=
  ∀ {i j k : ℝ}, i < j → j < k → H i → H k → H j

def meet (P Q : Process) (f : ℝ → ℝ) (r : ℝ) := bayes P Q r ≤ f r

theorem between (u : a < b) (v : b < c) :
    ∃ x y, Split x y ∧ b=x*a+y*c := by
  have h := sub_pos.mpr (u.trans v)
  refine ⟨(c-b)/(c-a),(b-a)/(c-a),
    ⟨div_nonneg (sub_nonneg.mpr v.le) h.le,div_nonneg (sub_nonneg.mpr u.le) h.le,?_⟩,?_⟩
  · rw [← add_div,show c-b+(b-a)=c-a by ring,div_self h.ne']
  · field_simp
    ring

theorem meet_interval (P Q : Process) {f : ℝ → ℝ} (e : Straight f) :
    Interval (meet P Q f) := by
  intro i j k u v d h
  obtain ⟨x,y,w,rfl⟩ := between u v
  rw [meet,e i k x y w]
  exact (bayes_convex P Q i k w).trans (add_le_add (mul_le_mul_of_nonneg_left d w.left)
    (mul_le_mul_of_nonneg_left h w.right))

theorem quiet_interval (P Q : Process) : Interval (quiet P Q) := by
  intro i j k u v d h
  obtain ⟨x,y,t,w⟩ := between u v
  have f (a b : ℝ) (m : lin a b i=0) (n : lin a b k=0) : lin a b j=0 := by
    rw [w]
    unfold lin at *
    linear_combination x*m+y*n+b*t.total
  exact ⟨f _ _ d.1 h.1,f _ _ d.2 h.2⟩

theorem straight_bias : Straight bias := by
  intro p q x y h
  unfold bias
  linear_combination h.total

theorem straight_neg : Straight (fun x => -bias x) := by
  intro p q x y h
  dsimp only
  rw [straight_bias p q x y h]
  ring

theorem prior_bound (P Q : Process) (r : ℝ) : |bias r| ≤ endpoints P Q r := by
  rw [← (columns P Q r).1]
  exact (abs_add_le _ _).trans (le_max_left _ _)

theorem Win.strict {r : ℝ} (e : Win P Q r) : |bias r| < bayes P Q r :=
  (prior_bound P Q r).trans_lt ((win_edge P Q r).mp e).1

theorem interior_bias (e : Law P) (f : Law Q)
    (p : Unit a) (q : Unit c) (u : a < b) (v : b < c)
    (m : Win P Q a) (n : Win P Q c) : |bias b| < bayes P Q b := by
  by_contra! k
  rcases le_total 0 (bias b) with j|j
  · rw [abs_of_nonneg j] at k
    have r : meet P Q bias 1 := by rw [meet,extreme_one e,bias];norm_num
    rcases q.2.eq_or_lt with t|t
    · subst c
      have w := n.strict
      norm_num [extreme_one e,bias] at w
    have h := meet_interval P Q straight_bias v t k r
    exact n.strict.not_ge (le_trans h (le_abs_self _))
  · rw [abs_of_nonpos j] at k
    have r : meet P Q (fun x => -bias x) 0 := by rw [meet,extreme_zero f,bias];norm_num
    rcases p.1.eq_or_lt with t|t
    · subst a
      have w := m.strict
      norm_num [extreme_zero f,bias] at w
    have h := meet_interval P Q straight_neg t u r k
    exact m.strict.not_ge (le_trans h (neg_le_abs _))

end Probe
