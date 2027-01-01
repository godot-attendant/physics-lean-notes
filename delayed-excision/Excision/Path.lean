module

public import Excision.Game

/-! A bound on every realized growth trace, including the final delayed reading. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

def critical (p : Limits) := cost p*p.lag/(p.hi-p.lo)

def expansion (p : Limits) := p.hi/p.lo

theorem expansion_gt (p : Limits) : 1 < expansion p := by
  rw [expansion,lt_div_iff₀ p.positive,one_mul]
  exact p.ordered

theorem critical_fact (p : Limits) : (p.hi-p.lo)*critical p = cost p*p.lag :=
  mul_div_cancel₀ _ (sub_pos.mpr p.ordered).ne'

theorem critical_width (p : Limits) (R : ℝ) :
    width p R = (p.hi-p.lo)*(R-critical p) := by
  rw [width_formula,mul_sub,critical_fact]

theorem max_step {f : ℝ → ℝ} (h : 0 < R) (k : 0 ≤ d) (q : guards p R d f) :
    cost p*d ≤ width p R := by
  obtain ⟨a,b⟩ := (stage_iff h).mp q d k le_rfl
  unfold width
  linarith

theorem report_increment {f H : ℝ → ℝ} (k : 0 ≤ d) (q : guards p R d f)
    (h : compatible p R H) :
    H d-critical p ≤ expansion p*(R-critical p) := by
  have z := max_step (h.2 ▸ h.1.positive 0 : 0 < R) k q
  rw [critical_width] at z
  have a := mul_le_mul_of_nonneg_left (horizon_bounds h k).2 p.positive.le
  unfold cost at z
  rw [expansion,div_mul_eq_mul_div,le_div_iff₀ p.positive]
  linarith only [z,a]

def trace (p : Limits) : ℕ → ℝ → ℝ → Prop
  | 0, R,y => R=y
  | n+1, R,y => ∃ d f H, 0 < d ∧ guards p R d f ∧ compatible p R H ∧ trace p n (H d) y

theorem trace_bound (h : trace p n R y) :
    y-critical p ≤ expansion p ^ n * (R-critical p) := by
  induction n generalizing R with
  | zero =>
    rw [trace] at h
    rw [h,pow_zero,one_mul]
  | succ n ih =>
    obtain ⟨d,f,H,k,q,a,b⟩ := h
    rw [pow_succ, mul_assoc]
    exact (ih b).trans (mul_le_mul_of_nonneg_left (report_increment k.le q a)
      (pow_nonneg (by linarith [expansion_gt p]) _))

theorem trace_exclusion {m : ℕ} (h : trace p n R y) (r : critical p ≤ R)
    (gap : expansion p ^ m * (R-critical p) < y-critical p) : m < n := by
  by_contra! bad
  exact (not_lt.mpr ((trace_bound h).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (expansion_gt p).le bad) (sub_nonneg.mpr r)))) gap

theorem example_trace (a : p.lo = 7/10) (b : p.hi = 49/50) (z : p.lag = 0)
    (h : trace p n R y) (r : 0 < R) (u : R ≤ 2.54) (v : 7.22 ≤ y) : 3 < n := by
  have c : critical p = 0 := by simp [critical,z]
  apply trace_exclusion h (c.symm ▸ r.le : critical p ≤ R)
  rw [c,expansion,a,b]
  linarith

end Excision
