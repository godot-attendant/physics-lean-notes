module

public import Modal.Base

/-! A diagnostic density with a per-step phase offset changes the residual
by a discrete time difference. This distinction persists after folding. -/

@[expose] public section

noncomputable section
namespace Modal

def diagnostic (w : Shape) (p : Phase) (previous : ℂ) := w.b * p.mid - w.a * previous

theorem diagnostic_delta (w : Shape) (p : Phase) (previous : ℂ) :
    diagnostic w p previous - delta w p =
      w.b * (p.mid - p.new) - w.a * (previous - p.old) := by
  unfold diagnostic delta
  ring

def residualAt (Q F : ℕ → ℂ) (n : ℕ) := Q (n+1) - Q n + F n

theorem residual_difference (Q D F : ℕ → ℂ) (n : ℕ) :
    residualAt D F n - residualAt Q F n = (D (n+1)-Q (n+1)) - (D n-Q n) := by
  unfold residualAt
  ring

theorem sum_difference (Q D F : ℕ → ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range n, residualAt D F k) - (∑ k ∈ Finset.range n, residualAt Q F k) =
      (D n - Q n) - (D 0 - Q 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
        add_sub_add_comm, ih, residual_difference]
    ring

theorem same_cycle (Q D F : ℕ → ℂ) (n : ℕ) (hq : Q n = Q 0) (hd : D n = D 0) :
    (∑ k ∈ Finset.range n, residualAt D F k) = (∑ k ∈ Finset.range n, residualAt Q F k) := by
  apply sub_eq_zero.mp
  rw [sum_difference, hq, hd, sub_self]

end Modal
