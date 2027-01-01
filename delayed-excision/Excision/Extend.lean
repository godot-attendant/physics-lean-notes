module

public import Excision.Passage
public import Excision.Histories

/-! Extension by constants turns an increasing arc into a global bounded history. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

variable {k g x a b z : ℝ} {h : ℝ → ℝ} {forward : Prop}


def pin (T x : ℝ) := max 0 (min T x)

theorem pin_range (d : 0 ≤ T) (x : ℝ) : pin T x ∈ Set.Icc 0 T :=
  ⟨le_max_left _ _,max_le d (min_le_left _ _)⟩

theorem pin_fixed (t : x ∈ Set.Icc 0 T) : pin T x = x := by
  rw [pin,min_eq_right t.2,max_eq_right t.1]

theorem pin_lip (T : ℝ) (l : x ≤ y) :
    pin T x ≤ pin T y ∧ pin T y-pin T x ≤ y-x := by
  have a := min_le_left T y
  have b := min_le_right T y
  have c := le_max_left (0:ℝ) (min T x)
  have d := le_max_right (0:ℝ) (min T x)
  refine ⟨max_le_max le_rfl (min_le_min le_rfl l),?_⟩
  rw [pin,pin,sub_le_iff_le_add]
  rcases min_choice T x with u|u <;> apply max_le <;> linarith

theorem arc_rising (q : Arc k g True h T) (l : 0 ≤ a) (m : a ≤ b) (u : b ≤ T) :
    h a ≤ h b := by
  have v := q.continuous.mono (Set.Icc_subset_Icc l u)
  have z : -h b - -h a ≤ 0*(b-a) := by
    apply linear_estimate (h := fun x => -h x) m v.neg
    intro x hx
    obtain ⟨d,e,_,_,w⟩ := q.slope x ⟨l.trans_lt hx.1,hx.2.trans_le u⟩
    exact ⟨_,e.neg,neg_nonpos.mpr (w trivial)⟩
  linarith

theorem extended (q : Arc k g True h T) (b : 0 < g) :
    Trend g (fun x => h (pin T x)) := by
  have v := pin_range q.duration
  refine ⟨b.le,fun x => q.positive _ (v x),?_,?_⟩
  · intro x y l
    exact arc_rising q (v x).1 (pin_lip T l).1 (v y).2
  · intro x y l
    exact (arc_estimates q (v x).1 (pin_lip T l).1 (v y).2).1.trans
      (mul_le_mul_of_nonneg_left (pin_lip T l).2 b.le)

end Excision
