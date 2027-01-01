module

public import Excision.Strategy
public import Mathlib.Algebra.BigOperators.Fin

/-! Closed geometric sum and optimal duration including minimum spacing. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

def countSum (q : ℝ) (n : ℕ) := ∑ j ∈ Finset.range n, q^j

theorem count_recur (q : ℝ) (n : ℕ) :
    countSum q (n+1) = 1+q*countSum q n := by
  induction n with
  | zero => simp [countSum]
  | succ n ih =>
    have a : countSum q (n+1+1) = countSum q (n+1)+q^(n+1) :=
      Finset.sum_range_succ _ _
    have b : countSum q (n+1) = countSum q n+q^n := Finset.sum_range_succ _ _
    rw [a, pow_succ]
    linear_combination ih - q*b

theorem geometric (p : Limits) (W : ℝ) (n : ℕ) :
    horizon p W n = W/cost p*countSum (ratio p) n := by
  induction n with
  | zero => simp [horizon,countSum]
  | succ n ih =>
    rw [horizon,count_recur,ih]
    ring

theorem count_telescopes (q : ℝ) (n : ℕ) :
    (1-q)*countSum q n = 1-q^n := by
  induction n with
  | zero => simp [countSum]
  | succ n ih =>
    rw [count_recur,pow_succ]
    linear_combination q*ih

theorem horizon_tight (p : Limits) (W : ℝ) (n : ℕ) :
    loss p*horizon p W n = W*(1-(ratio p)^n) := by
  rw [geometric,← count_telescopes]
  have h : loss p = cost p * (1-ratio p) := by linarith only [loss_split p,ratio_spec p]
  rw [h]
  have c := cost_pos p
  field_simp

theorem fast_actuator (p : Limits) (h : cost p ≤ p.cap) (W : ℝ) (n : ℕ) :
    ratio p = 1 ∧ loss p = 0 ∧ horizon p W n = (n:ℝ)*(W/cost p) := by
  have a : ratio p = 1 := by rw [ratio,gain,min_eq_right h,div_self (cost_pos p).ne']
  refine ⟨a,by rw [loss,gain,min_eq_right h,sub_self],?_⟩
  rw [geometric,a]
  simp [countSum,mul_comm]

def dwellBound (p : Limits) (W : ℝ) :=
  max (W/cost p) ((W-gain p*p.dwell)/loss p)

def slowEnd (p : Limits) (R E : ℝ) (n : ℕ) :=
  min (room p R E/loss p) (min (horizon p (width p R) n) (dwellBound p (width p R)))

theorem dwell_equiv (a : 0 < loss p) :
    spacingOK p W T ↔ T ≤ dwellBound p W := by
  rw [spacingOK,dwellBound,le_max_iff,le_div_iff₀ (cost_pos p),le_div_iff₀ a]
  constructor <;> rintro (b|b)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

theorem slow_end_iff (a : 0 < loss p) (q : ready p R E) (t0 : 0 ≤ T) :
    adaptive p n R E T ↔ T ≤ slowEnd p R E n := by
  rw [feasible_iff q t0,slowEnd,le_min_iff,le_min_iff,le_div_iff₀ a,← dwell_equiv a]
  rw [mul_comm T]
  rfl

theorem slow_attains (a : 0 < loss p) (q : ready p R E) (n : ℕ) :
    adaptive p n R E (slowEnd p R E n) := by
  have w := ready_width q
  have u := div_nonneg (ready_room q) a.le
  have z := div_nonneg w (cost_pos p).le
  have t : 0 ≤ slowEnd p R E n :=
    le_min u (le_min (horizon_nn p w n) (le_max_of_le_left z))
  exact (slow_end_iff a q t).mpr le_rfl

end Excision
