module

public import Excision.Basic

/-! Bounded growth without assumptions on future derivatives. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

structure Trend (g : ℝ) (H : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ g
  positive : ∀ x, 0 < H x
  mono : Monotone H
  rise : ∀ x y, x ≤ y → H y - H x ≤ g*(y-x)

def compatible (p : Limits) (R : ℝ) (H : ℝ → ℝ) : Prop :=
  Trend p.rate H ∧ H 0 = R

def quiet (R : ℝ) (_ : ℝ) := R
def surge (p : Limits) (R x : ℝ) := R+p.rate*max 0 x

variable {H F : ℝ → ℝ} {g : ℝ}

theorem trend_band (q : Trend g H) (h : t ≤ s) : H t ≤ H s ∧ H s ≤ H t + g*(s-t) :=
  ⟨q.mono h, by linarith [q.rise t s h]⟩

theorem horizon_bounds (h : compatible p R H) (ht : 0 ≤ t) :
    R ≤ H t ∧ H t ≤ R + p.rate*t := by
  have b := trend_band h.1 ht
  simpa only [h.2, sub_zero] using b

theorem quiet_ok (p : Limits) (hr : 0 < R) : compatible p R (quiet R) := by
  refine ⟨⟨p.growing.le,fun _ => hr,fun _ _ _ => le_rfl,?_⟩,rfl⟩
  intro x y h
  unfold quiet
  rw [sub_self]
  exact mul_nonneg p.growing.le (sub_nonneg.mpr h)

theorem surge_ok (p : Limits) (hr : 0 < R) : compatible p R (surge p R) := by
  refine ⟨⟨p.growing.le,?_,?_,?_⟩,by simp [surge]⟩
  · intro x
    exact add_pos_of_pos_of_nonneg hr (mul_nonneg p.growing.le (le_max_left _ _))
  · intro x y h
    unfold surge
    linarith only [mul_le_mul_of_nonneg_left (max_le_max (le_refl 0) h) p.growing.le]
  · intro x y h
    have d : max 0 y-max 0 x ≤ y-x := by
      apply sub_le_iff_le_add.mpr
      have a := le_max_left (0:ℝ) x
      have b := le_max_right (0:ℝ) x
      exact max_le (by linarith) (by linarith)
    unfold surge
    linarith only [mul_le_mul_of_nonneg_left d p.growing.le]

theorem surge_after (p : Limits) (R : ℝ) (h : 0 ≤ t) : surge p R t = R+p.rate*t := by
  simp [surge,max_eq_right h]

theorem same_past (p : Limits) (R : ℝ) (h : t ≤ 0) : surge p R t = quiet R t := by
  simp [surge,quiet,max_eq_left h]

def join (H F : ℝ → ℝ) (d x : ℝ) := if x ≤ d then H x else F (x-d)

theorem join_past (H F : ℝ → ℝ) (h : t ≤ d) : join H F d t = H t := ite_eq_left h

theorem join_future (glue : F 0 = H d) (h : d ≤ t) : join H F d t = F (t-d) := by
  rcases h.eq_or_lt with rfl|a
  · simp [join,glue]
  · exact ite_eq_right (not_le.mpr a)

theorem join_trend (q : Trend g H) (u : Trend g F) (glue : F 0 = H d) :
    Trend g (join H F d) := by
  have bound (x y : ℝ) (l : x ≤ y) :
      join H F d x ≤ join H F d y ∧ join H F d y - join H F d x ≤ g*(y-x) := by
    rcases le_total y d with a|a
    · rw [join_past _ _ a, join_past _ _ (l.trans a)]
      exact ⟨q.mono l,q.rise x y l⟩
    rw [join_future glue a]
    rcases le_total x d with b|b
    · rw [join_past _ _ b]
      have h := trend_band q b
      have k := trend_band u (sub_nonneg.mpr a)
      rw [glue] at k
      exact ⟨h.1.trans k.1, by linarith [h.2,k.2]⟩
    · rw [join_future glue b]
      have m := sub_le_sub_right l d
      exact ⟨u.mono m,by linarith [u.rise _ _ m]⟩
  refine ⟨q.nonneg,?_,fun _ _ l => (bound _ _ l).1,fun x y l => (bound x y l).2⟩
  intro x
  unfold join
  split
  · exact q.positive _
  · exact u.positive _

theorem advance (q : Trend g H) (d : ℝ) : Trend g (fun t => H (t+d)) := by
  refine ⟨q.nonneg,fun _ => q.positive _,?_,?_⟩
  · intro x y h
    exact q.mono (by linarith : x+d ≤ y+d)
  · intro x y h
    linarith [q.rise (x+d) (y+d) (by linarith)]

end Excision
