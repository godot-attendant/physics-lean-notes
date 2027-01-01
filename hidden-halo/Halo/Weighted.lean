module

public import Halo.Compare

/-! Continuity of integrated envelopes with a common shape Lipschitz bound. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

def radial (S : ℝ → ℝ) (x : ℝ) := S x*x^2

theorem radial_response (r : Response W) : Response (radial W) :=
  ⟨r.continuous.mul (continuousOn_id.pow 2),fun x hx => mul_nonneg (r.nonneg x hx) (sq_nonneg _)⟩

theorem move_shell (W f : ℝ → ℝ) :
    first (radial W) f = first W (fun x => x^2*f x) := by
  simp only [first,radial,mul_assoc]

theorem first_congr (e : ∀ x ∈ unit, f x = g x) : first W f = first W g := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  exact congrArg (W x * ·) (e _ hx)

theorem bound_diff (r : Response W) (p : ContinuousOn f unit) (q : ContinuousOn g unit)
    (u : ∀ x ∈ unit, f x-g x ≤ t) :
    first W f - first W g ≤ t*first W (fun _ => 1) := by
  have c : ContinuousOn (fun _ : ℝ => t*(1:ℝ)) unit := continuousOn_const
  have e := first_mono (g := fun x => t*1+g x) r p (c.add q) (fun x h => by linarith only [u x h])
  rw [first_add r c q,first_scale W (fun _ => 1)] at e
  linarith only [e]

theorem param_cont (r : Response W) {F : ℝ → ℝ → ℝ}
    (c : ∀ t : ℝ, ContinuousOn (F t) unit)
    (h : ∀ a b : ℝ, ∀ x ∈ unit, |F a x-F b x| ≤ |a-b|) :
    ContinuousOn (fun t => first W (F t)) (Set.Icc u v) := by
  let B := first W (fun _ => 1)
  have z : 0 ≤ B := first_nonneg r (fun _ _ => zero_le_one)
  have s : 0 < B+1 := by linarith
  apply Metric.continuousOn_iff.mpr
  intro b _ ε e
  refine ⟨ε/(B+1),div_pos e s,?_⟩
  intro a _ d
  rw [Real.dist_eq,lt_div_iff₀ s] at d
  rw [Real.dist_eq]
  have j : |a-b| * B < ε := by linarith only [d,abs_nonneg (a-b)]
  have j' : |b-a| * B < ε := by rw [abs_sub_comm]; exact j
  exact abs_lt.mpr ⟨by linarith only [(bound_diff r (c b) (c a)
    (fun x hx => (le_abs_self _).trans (h _ _ x hx))).trans_lt j'],
    (bound_diff r (c a) (c b) (fun x hx => (le_abs_self _).trans (h _ _ x hx))).trans_lt j⟩

def broadCap (k x : ℝ) := min (k*x^2) 1

def narrowCap (L z x : ℝ) := max (min z (L^2*x^2)) (x^2)

theorem min_lip (a b c : ℝ) : |min a c-min b c| ≤ |a-b| := by
  rcases le_total a c with h|h <;> rcases le_total b c with k|k
  · rw [min_eq_left h,min_eq_left k]
  · rw [min_eq_left h,min_eq_right k,abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [k,neg_le_abs (a-b)]
  · rw [min_eq_right h,min_eq_left k,abs_of_nonneg (sub_nonneg.mpr k)]
    linarith only [h,le_abs_self (a-b)]
  · rw [min_eq_right h,min_eq_right k,sub_self,abs_zero]
    exact abs_nonneg _

theorem broad_cont (r : Response W) : ContinuousOn
    (fun k => first W (broadCap k)) (Set.Icc u v) := by
  refine param_cont r (fun _ => (continuousOn_const.mul (continuousOn_id.pow 2)).inf
    continuousOn_const) ?_
  intro a b x hx
  apply (min_lip (a*x^2) (b*x^2) 1).trans
  rw [← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg x)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)

theorem narrow_cont (r : Response W) (L : ℝ) : ContinuousOn
    (fun z => first W (narrowCap L z)) unit := by
  refine param_cont r (fun _ => (continuousOn_const.inf
    (continuousOn_const.mul (continuousOn_id.pow 2))).sup (continuousOn_id.pow 2)) ?_
  intro a b x _
  exact (abs_max_sub_max_le_abs _ _ _).trans (min_lip _ _ _)

end Halo
