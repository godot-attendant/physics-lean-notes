module

public import Excision.Budget

/-! A fixed list of hold lengths independent of all future horizon reports. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

def charged (p : Limits) (W : ℝ) : List ℝ → ℝ → Prop
  | [], T => T = 0
  | d::tail, T => slot p T d ∧ cost p*d+loss p*(T-d) ≤ W ∧ charged p W tail (T-d)

theorem split_time (hw : 0 ≤ W) (q : scheduleOK p W (n+1) T) (ht : 0 < T)
    (big : horizon p W n < T) :
    ∃ d, slot p T d ∧ cost p*d+loss p*(T-d) ≤ W ∧ scheduleOK p W n (T-d) := by
  by_cases h : cost p*T ≤ W
  · refine ⟨T,⟨ht,le_rfl,Or.inl rfl⟩,by simpa using h,?_⟩
    rw [sub_self]
    exact null_schedule p hw n
  have v := q.2.2.resolve_left h
  have a := mul_le_mul_of_nonneg_left q.2.1 (cost_pos p).le
  rw [recurrence] at a
  have b : p.dwell < T := by
    by_contra! bad
    have m := mul_le_mul_of_nonneg_left bad (gain_nn p)
    unfold loss at v
    exact h (by linarith)

  let d := max p.dwell (T-horizon p W n)
  have hp : 0 < d := (sub_pos.mpr big).trans_le (le_max_right _ _)
  have hd : d ≤ T := max_le b.le (sub_le_self T (horizon_nn p hw n))
  have hrem : T-d ≤ horizon p W n := by
    have m : T-horizon p W n ≤ d := le_max_right _ _
    linarith
  refine ⟨d,⟨hp,hd,Or.inr (le_max_left _ _)⟩,?_,
    ⟨sub_nonneg.mpr hd,hrem,spacing_mono p (sub_le_self T hp.le) q.2.2⟩⟩
  rw [hold_cost]
  rcases max_choice p.dwell (T-horizon p W n) with l|l
  · unfold d
    rw [l]
    exact v
  · unfold d loss
    rw [l]
    linarith only [a]

theorem schedule_exists (hw : 0 ≤ W) (q : scheduleOK p W n T) :
    ∃ xs : List ℝ, xs.length ≤ n ∧ charged p W xs T := by
  induction n generalizing T with
  | zero =>
    have h : T = 0 := le_antisymm q.2.1 q.1
    exact ⟨[],le_rfl,h⟩
  | succ n ih =>
    rcases le_or_gt T (horizon p W n) with u|u
    · obtain ⟨xs,k,j⟩ := ih (T := T) ⟨q.1,u,q.2.2⟩
      exact ⟨xs,k.trans (Nat.le_succ _),j⟩
    · obtain ⟨d,k,l,r⟩ := split_time hw q ((horizon_nn p hw n).trans_lt u) u
      obtain ⟨xs,sz,m⟩ := ih r
      exact ⟨d::xs,Nat.succ_le_succ sz,k,l,m⟩

theorem charged_mono (a : W ≤ y) {xs : List ℝ} (z : charged p W xs T) :
    charged p y xs T := by
  induction xs generalizing T with
  | nil => exact z
  | cons d xs ih =>
    rw [charged] at z
    exact ⟨z.1,z.2.1.trans a,ih z.2.2⟩

theorem charged_time {xs : List ℝ} (z : charged p W xs T) : xs.sum = T := by
  induction xs generalizing T with
  | nil => exact (show T = 0 from z).symm
  | cons d xs ih =>
    rw [charged] at z
    rw [List.sum_cons,ih z.2.2]
    ring

end Excision
