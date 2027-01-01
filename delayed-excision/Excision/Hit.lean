module

public import Excision.Passage

/-! The minimizing history grows exponentially up to the first rate cap, then linearly. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

variable {k g x a b z : ℝ} {h : ℝ → ℝ} {forward : Prop}


theorem stay_put (k g : ℝ) (r : 0 < R) : Passage k g True R R 0 := by
  apply Passage.leg (h := fun _ => R)
  refine ⟨le_rfl,fun _ _ => r,continuousOn_const,?_⟩
  intro x hx
  exact False.elim (hx.1.not_ge hx.2.le)

theorem exponential_leg (a : 0 < k) (r : 0 < R) (u : R ≤ x) (c : x ≤ g/k) :
    Passage k g True R x ((Real.log x-Real.log R)/k) := by
  let h := fun t : ℝ => Real.exp (k*t + Real.log R)
  let z := (Real.log x-Real.log R)/k
  have xp := r.trans_le u
  have z0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr (Real.log_le_log r u)) a.le
  have l : h 0 = R := by simp [h,Real.exp_log r]
  have m : h z = x := by
    unfold h z
    rw [mul_div_cancel₀ _ a.ne',sub_add_cancel,Real.exp_log xp]
  have der (t : ℝ) : HasDerivAt h (h t*k) t := by
    simpa only [mul_one] using ((((hasDerivAt_id' t).const_mul k).add_const (Real.log R)).exp)
  have arc : Arc k g True h z := by
    refine ⟨z0,fun _ _ => Real.exp_pos _,(continuous_iff_continuousAt.mpr
      (fun t => (der t).continuousAt)).continuousOn,?_⟩
    intro t ht
    have e : h t ≤ h z :=
      Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left ht.2.le a.le) le_rfl)
    rw [m] at e
    exact ⟨_,der t,(le_div_iff₀ a).mp (e.trans c),by rw [mul_comm],
      fun _ => mul_nonneg (Real.exp_pos _).le a.le⟩
  have b := Passage.leg arc
  rw [l,m] at b
  exact b

theorem linear_leg (a : 0 < k) (b : 0 < g) (r : 0 < x) (u : x ≤ y) (c : g/k ≤ x) :
    Passage k g True x y ((y-x)/g) := by
  let h := fun t : ℝ => g*t+x
  let z := (y-x)/g
  have l : h 0 = x := by simp [h]
  have m : h z = y := by unfold h z; rw [mul_div_cancel₀ _ b.ne',sub_add_cancel]
  have e (t : ℝ) (ht : 0 ≤ t) : x ≤ h t := le_add_of_nonneg_left (mul_nonneg b.le ht)
  have arc : Arc k g True h z := by
    refine ⟨div_nonneg (sub_nonneg.mpr u) b.le,fun t ht => r.trans_le (e t ht.1),
      (continuousOn_const.mul continuousOn_id).add continuousOn_const,?_⟩
    intro t ht
    refine ⟨g,?_,le_rfl,?_,fun _ => b.le⟩
    · simpa only [mul_one] using (((hasDerivAt_id' t).const_mul g).add_const x)
    · rw [mul_comm]
      exact (div_le_iff₀ a).mp (c.trans (e t ht.1.le))
  have f := Passage.leg arc
  rw [l,m] at f
  exact f

theorem sharp_hit (a : 0 < k) (b : 0 < g) (r : 0 < R) (u : R ≤ y) :
    Passage k g True R y (firstHit k g R y) := by
  let x := switchAt k g R y
  have l : R ≤ x := le_min u (le_max_left _ _)
  have m : x ≤ y := min_le_left _ _
  apply Passage.chain (x := x) (t := (Real.log x-Real.log R)/k) (s := (y-x)/g)
  · rcases le_total R (g/k) with c|c
    · exact exponential_leg a r l (by unfold x switchAt; rw [max_eq_right c]; exact min_le_right _ _)
    · have eq : x = R := by unfold x switchAt; rw [max_eq_left c,min_eq_right u]
      rw [eq,sub_self,zero_div]
      exact stay_put _ _ r
  · rcases le_total (g/k) y with c|c
    · exact linear_leg a b (r.trans_le l) m (le_min c (le_max_right _ _))
    · have eq : x = y := min_eq_left (c.trans (le_max_right _ _))
      rw [eq,sub_self,zero_div]
      exact stay_put _ _ (r.trans_le u)

theorem hitting_minimum (a : 0 < k) (b : 0 < g) (r : 0 < R) (u : R ≤ y) :
    IsLeast {t | Passage k g False R y t} (firstHit k g R y) :=
  ⟨passage_forget (sharp_hit a b r u),fun _ q => hit_bound a b q u⟩

end Excision
