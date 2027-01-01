module

public import Excision.Basic

/-! The finite-hold capacity and the residual-duration test. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

def horizon (p : Limits) (W : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => W / cost p + ratio p * horizon p W n

def spacingOK (p : Limits) (W T : ℝ) : Prop :=
  cost p*T ≤ W ∨ loss p*T + gain p*p.dwell ≤ W

def scheduleOK (p : Limits) (W : ℝ) (n : ℕ) (T : ℝ) : Prop :=
  0 ≤ T ∧ T ≤ horizon p W n ∧ spacingOK p W T

def funded (p : Limits) (R E T : ℝ) (n : ℕ) : Prop :=
  ready p R E ∧ loss p*T ≤ room p R E ∧ scheduleOK p (width p R) n T

def slot (p : Limits) (T d : ℝ) : Prop := 0 < d ∧ d ≤ T ∧ (d=T ∨ p.dwell ≤ d)

theorem recurrence (p : Limits) (n : ℕ) (W : ℝ) :
    cost p*horizon p W (n+1) = W+gain p*horizon p W n := by
  rw [horizon,mul_add,mul_div_cancel₀ _ (cost_pos p).ne', ← mul_assoc,ratio_spec]

theorem horizon_nn (p : Limits) (hW : 0 ≤ W) (n : ℕ) : 0 ≤ horizon p W n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_nonneg (div_nonneg hW (cost_pos p).le) (mul_nonneg (ratio_nn p) ih)

theorem horizon_mono (p : Limits) (h : W ≤ y) (n : ℕ) :
    horizon p W n ≤ horizon p y n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_le_add (div_le_div_of_nonneg_right h (cost_pos p).le)
      (mul_le_mul_of_nonneg_left ih (ratio_nn p))

theorem spacing_mono (p : Limits) (h : y ≤ T) (z : spacingOK p W T) :
    spacingOK p W y := by
  rcases z with u|u
  · exact Or.inl ((mul_le_mul_of_nonneg_left h (cost_pos p).le).trans u)
  · exact Or.inr (by linarith [mul_le_mul_of_nonneg_left h (loss_nn p)])

theorem hold_cost (p : Limits) (T d : ℝ) :
    cost p*d+loss p*(T-d) = loss p*T+gain p*d := by
  unfold loss
  ring

theorem slot_spacing (h : slot p T d) (z : cost p*d+loss p*(T-d) ≤ W) :
    spacingOK p W T := by
  rcases h.2.2 with e|e
  · exact Or.inl (by simpa [e] using z)
  · rw [hold_cost] at z
    exact Or.inr (by linarith [mul_le_mul_of_nonneg_left e (gain_nn p)])

theorem one_more (z : cost p*d+loss p*(T-d) ≤ W) (h : T-d ≤ horizon p W n) :
    T ≤ horizon p W (n+1) := by
  apply le_of_mul_le_mul_left _ (cost_pos p)
  rw [recurrence]
  have a := mul_le_mul_of_nonneg_left h (gain_nn p)
  unfold loss at z
  linarith only [a,z]

theorem null_schedule (p : Limits) (hW : 0 ≤ W) (n : ℕ) : scheduleOK p W n 0 :=
  ⟨le_rfl,horizon_nn p hW n,Or.inl (by simpa)⟩

theorem null_budget (h : ready p R E) (n : ℕ) : funded p R E 0 n :=
  ⟨h,by simpa using ready_room h, null_schedule p (ready_width h) n⟩

end Excision
