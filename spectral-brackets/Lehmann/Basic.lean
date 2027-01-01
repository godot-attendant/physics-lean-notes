module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity

/-! A normalized pole at zero and arbitrary satellites in inverse energy coordinates. -/

@[expose] public section

noncomputable section
namespace Lehmann

structure Spectrum (A B w : ℝ) (n : ℕ) where
  a : Fin n → ℝ
  y : Fin n → ℝ
  left : 0 < A
  right : 0 < B
  pos : 0 < w
  wt : ∀ i, 0 ≤ a i
  total : ∑ i, a i = 1-w
  lo : ∀ i, -1 ≤ A*y i
  hi : ∀ i, B*y i ≤ 1

variable {A B w t d : ℝ} {n : ℕ}

def inGap (A B t : ℝ) : Prop := -A < t ∧ t < B

def Q (s : Spectrum A B w n) (t : ℝ) : ℝ :=
  1 - ∑ i, s.a i / (1-t*s.y i)

def green (s : Spectrum A B w n) (t : ℝ) : ℝ :=
  w/t + ∑ i, s.a i / (t - 1/s.y i)

def residual (s : Spectrum A B w n) (t : ℝ) : ℝ := -t / Q s t

def mu (s : Spectrum A B w n) : ℝ := ∑ i, s.a i * s.y i

def tilt (s : Spectrum A B w n) : ℝ := w*(B-A) - A*B*mu s

theorem from_offset (hA : 0 < A) (hB : 0 < B) (hd : d ≤ -A ∨ B ≤ d) :
    d ≠ 0 ∧ -1 ≤ A*(1/d) ∧ B*(1/d) ≤ 1 := by
  simp only [← mul_div_assoc, mul_one]
  rcases hd with h|h
  · have hn : d < 0 := by linarith
    exact ⟨hn.ne, (le_div_iff_of_neg hn).mpr (by linarith),
      (div_le_iff_of_neg hn).mpr (by linarith)⟩
  · have hp : 0 < d := by linarith
    exact ⟨hp.ne', (le_div_iff₀ hp).mpr (by linarith),
      (div_le_iff₀ hp).mpr (by linarith)⟩

theorem residual_weight (s : Spectrum A B w n) : w ≤ 1 :=
  sub_nonneg.mp (s.total ▸ Finset.sum_nonneg (s := Finset.univ) (fun i _ => s.wt i))

theorem mu_left (s : Spectrum A B w n) : -(1-w) ≤ A*mu s := by
  rw [mu, Finset.mul_sum, ← s.total, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (s.lo i) (s.wt i)]

theorem mu_right (s : Spectrum A B w n) : B*mu s ≤ 1-w := by
  rw [mu, Finset.mul_sum, ← s.total]
  apply Finset.sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (s.hi i) (s.wt i)]

theorem regular (s : Spectrum A B w n) (ht : inGap A B t) (i : Fin n) :
    0 < 1-t*s.y i := by
  rcases lt_trichotomy (s.y i) 0 with h|h|h
  · linarith only [mul_lt_mul_of_neg_right ht.1 h, s.lo i]
  · simp [h]
  · linarith only [mul_lt_mul_of_pos_right ht.2 h, s.hi i]

theorem Q_zero (s : Spectrum A B w n) : Q s 0 = w := by simp [Q, s.total]

theorem Q_green (s : Spectrum A B w n) (ht : inGap A B t) (ht0 : t ≠ 0)
    (hy : ∀ i, s.y i ≠ 0) : Q s t = t * green s t := by
  have hx (i : Fin n) : t * (s.a i / (t - 1/s.y i)) =
      s.a i - s.a i/(1-t*s.y i) := by
    have hi := (regular s ht i).ne'
    have hyi := hy i
    have hd : t - 1/s.y i ≠ 0 := by
      intro h
      exact hi (by rw [sub_eq_zero.mp h]; field_simp; ring)
    rw [← mul_div_assoc, div_eq_iff hd]
    field_simp
    ring
  rw [green, mul_add, mul_div_cancel₀ _ ht0, Finset.mul_sum]
  simp_rw [hx]
  rw [Finset.sum_sub_distrib, s.total, Q]
  ring

theorem physical_residual (s : Spectrum A B w n) (ht : inGap A B t) (ht0 : t ≠ 0)
    (hy : ∀ i, s.y i ≠ 0) : residual s t = -1 / green s t := by
  rw [residual, Q_green s ht ht0 hy]
  rw [neg_div, neg_div, ← mul_div_mul_left (1:ℝ) (green s t) ht0, mul_one]

end Lehmann
