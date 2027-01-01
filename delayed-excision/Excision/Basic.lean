module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! Dimensionless radius band, report latency, and the budget spent per hold. -/

@[expose] public section

noncomputable section
namespace Excision

structure Limits where
  lo : ℝ
  hi : ℝ
  rate : ℝ
  cap : ℝ
  lag : ℝ
  dwell : ℝ
  positive : 0 < lo
  ordered : lo < hi
  interior : hi < 1
  growing : 0 < rate
  speed : 0 ≤ cap
  delay : 0 ≤ lag
  spacing : 0 ≤ dwell

def cost (p : Limits) := p.lo*p.rate
def gain (p : Limits) := min p.cap (cost p)
def loss (p : Limits) := cost p - gain p
def ratio (p : Limits) := gain p / cost p
def lower (p : Limits) (R : ℝ) := p.lo*(R + p.rate*p.lag)
def upper (p : Limits) (R : ℝ) := p.hi*R
def width (p : Limits) (R : ℝ) := upper p R - lower p R
def room (p : Limits) (R E : ℝ) := E - lower p R
def ready (p : Limits) (R E : ℝ) : Prop := 0 < R ∧ lower p R ≤ E ∧ E ≤ upper p R

variable {p : Limits} {R E T d t r s W y : ℝ}

theorem cost_pos (p : Limits) : 0 < cost p := mul_pos p.positive p.growing

theorem hi_pos (p : Limits) : 0 < p.hi := p.positive.trans p.ordered

theorem gain_nn (p : Limits) : 0 ≤ gain p := le_min p.speed (cost_pos p).le
theorem gain_cap (p : Limits) : gain p ≤ p.cap := min_le_left _ _
theorem gain_cost (p : Limits) : gain p ≤ cost p := min_le_right _ _
theorem loss_nn (p : Limits) : 0 ≤ loss p := sub_nonneg.mpr (gain_cost p)
theorem loss_split (p : Limits) : loss p + gain p = cost p := sub_add_cancel _ _
theorem loss_eq (p : Limits) : loss p = max (cost p - p.cap) 0 := by
  unfold loss gain
  rcases le_total p.cap (cost p) with h|h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_self]

theorem ratio_nn (p : Limits) : 0 ≤ ratio p := div_nonneg (gain_nn p) (cost_pos p).le

theorem ratio_bound (p : Limits) : ratio p ≤ 1 :=
  (div_le_iff₀ (cost_pos p)).mpr (by simpa using gain_cost p)

theorem ratio_spec (p : Limits) : cost p * ratio p = gain p :=
  mul_div_cancel₀ _ (cost_pos p).ne'

theorem width_formula (p : Limits) (R : ℝ) :
    width p R = (p.hi-p.lo)*R - cost p*p.lag := by
  unfold width upper lower cost
  ring

theorem width_mono (p : Limits) (h : R ≤ y) : width p R ≤ width p y := by
  rw [width_formula,width_formula]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr p.ordered.le)) _

theorem lower_pos (p : Limits) (hr : 0 < R) : 0 < lower p R :=
  mul_pos p.positive (add_pos_of_pos_of_nonneg hr (mul_nonneg p.growing.le p.delay))

theorem ready_room (h : ready p R E) : 0 ≤ room p R E := sub_nonneg.mpr h.2.1

theorem room_width (h : ready p R E) : room p R E ≤ width p R := sub_le_sub_right h.2.2 _

theorem ready_width (h : ready p R E) : 0 ≤ width p R :=
  (ready_room h).trans (room_width h)

theorem ready_excision (h : ready p R E) : 0 < E ∧ E < R :=
  ⟨(lower_pos p h.1).trans_le h.2.1,
    h.2.2.trans_lt ((mul_lt_mul_of_pos_right p.interior h.1).trans_eq (one_mul R))⟩

theorem lower_grows (p : Limits) (R d : ℝ) :
    lower p (R+p.rate*d) = lower p R + cost p*d := by
  unfold lower cost
  ring

theorem lower_mono (p : Limits) (h : R ≤ y) : lower p R ≤ lower p y :=
  mul_le_mul_of_nonneg_left (show R+p.rate*p.lag ≤ y+p.rate*p.lag by linarith) p.positive.le

theorem upper_mono (p : Limits) (h : R ≤ y) : upper p R ≤ upper p y :=
  mul_le_mul_of_nonneg_left h (hi_pos p).le

end Excision
