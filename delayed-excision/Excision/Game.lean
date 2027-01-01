module

public import Excision.Histories
public import Excision.Budget

/-! Adaptive report times versus a prescribed calendar. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

def motion (p : Limits) (E d : ℝ) (f : ℝ → ℝ) : Prop :=
  f 0 = E ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ d → |f b-f a| ≤ p.cap*(b-a)

def band (p : Limits) (H E : ℝ) : Prop := p.lo*H ≤ E ∧ E ≤ p.hi*H

def guards (p : Limits) (R d : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ H, compatible p R H → ∀ t, 0 ≤ t → t ≤ d → band p (H (p.lag+t)) (f t)

def adaptive (p : Limits) : ℕ → ℝ → ℝ → ℝ → Prop
  | 0, R,E,T => ready p R E ∧ T=0
  | n+1, R,E,T => ready p R E ∧ (T=0 ∨
      ∃ (d : ℝ) (f : ℝ → ℝ), slot p T d ∧ motion p E d f ∧ guards p R d f ∧
        ∀ H, compatible p R H → adaptive p n (H d) (f d) (T-d))

def velocity (p : Limits) (R E d : ℝ) := min p.cap ((upper p R - E)/d)
def segment (p : Limits) (R E d x : ℝ) := E+velocity p R E d*x

def fixedPlan (p : Limits) : List ℝ → ℝ → ℝ → ℝ → Prop
  | [], R,E,T => ready p R E ∧ T=0
  | d::tail, R,E,T => ready p R E ∧ slot p T d ∧
      motion p E d (segment p R E d) ∧ guards p R d (segment p R E d) ∧
      ∀ H, compatible p R H → fixedPlan p tail (H d) (segment p R E d d) (T-d)

theorem stage_iff (hr : 0 < R) {f : ℝ → ℝ} :
    guards p R d f ↔
      ∀ t, 0 ≤ t → t ≤ d → lower p R+cost p*t ≤ f t ∧ f t ≤ upper p R := by
  constructor
  · intro z t a b
    have k := (z (surge p R) (surge_ok p hr) t a b).1
    rw [surge_after p R (add_nonneg p.delay a)] at k
    refine ⟨?_,(z _ (quiet_ok p hr) t a b).2⟩
    unfold lower cost
    linarith only [k]
  · intro z H h t a b
    have ⟨l,r⟩ := z t a b
    obtain ⟨u,v⟩ := horizon_bounds h (add_nonneg p.delay a)
    unfold lower cost at l
    exact ⟨by linarith only [l,mul_le_mul_of_nonneg_left v p.positive.le],
      r.trans (upper_mono p u)⟩

theorem motion_cap {f : ℝ → ℝ} (q : motion p E d f) (hd : 0 ≤ d) :
    f d ≤ E+p.cap*d := by
  have z := (abs_le.mp (q.2 0 d le_rfl hd le_rfl)).2
  rw [q.1,sub_zero] at z
  linarith

theorem adaptive_of_fixed {xs : List ℝ} (k : xs.length ≤ n)
    (h : fixedPlan p xs R E T) : adaptive p n R E T := by
  induction xs generalizing R E T n with
  | nil =>
    rw [fixedPlan] at h
    cases n with
    | zero => exact h
    | succ n => exact ⟨h.1,Or.inl h.2⟩
  | cons d tail ih =>
    cases n with
    | zero => simp at k
    | succ n =>
      rw [fixedPlan] at h
      obtain ⟨r,a,b,c,u⟩ := h
      exact ⟨r,Or.inr ⟨d,segment p R E d,a,b,c,fun H hH =>
        ih (Nat.le_of_succ_le_succ k) (u H hH)⟩⟩

end Excision
