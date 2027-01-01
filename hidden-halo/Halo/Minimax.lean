module

public import Halo.Basic

/-! Exact relative minimax error with a common measurement record. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

def center (a b : ℝ) := 2*a*b/(a+b)
def risk (a b : ℝ) := (b-a)/(a+b)
def loss (s x : ℝ) := |s-x|/x

theorem risk_nn (z : 0 < a) (q : a ≤ b) : 0 ≤ risk a b :=
  div_nonneg (sub_nonneg.mpr q) (add_pos z (z.trans_le q)).le

theorem risk_lt_one (z : 0 < a) (q : a ≤ b) : risk a b < 1 := by
  rw [risk,div_lt_iff₀ (add_pos z (z.trans_le q))]
  linarith

theorem left_contact (z : 0 < a) (q : a ≤ b) : center a b = (1+risk a b)*a := by
  have k := z.trans_le q
  unfold center risk
  field_simp
  ring

theorem right_contact (z : 0 < a) (q : a ≤ b) : center a b = (1-risk a b)*b := by
  have k := z.trans_le q
  unfold center risk
  field_simp
  ring

theorem center_bound (z : 0 < a) (h : x ∈ Set.Icc a b) :
    loss (center a b) x ≤ risk a b := by
  have q := h.1.trans h.2
  rw [loss,div_le_iff₀ (z.trans_le h.1),abs_le]
  have r := risk_nn z q
  constructor
  · have k := mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr (risk_lt_one z q).le)
    linarith only [right_contact z q,k]
  · have k := mul_le_mul_of_nonneg_left h.1 (by linarith : 0 ≤ 1+risk a b)
    linarith only [left_contact z q,k]

theorem contact_lower (z : 0 < a) (q : a ≤ b) (s : ℝ) :
    risk a b ≤ loss s a ∨ risk a b ≤ loss s b := by
  rcases le_total (center a b) s with j|j
  · left
    rw [loss,le_div_iff₀ z]
    exact le_trans (by linarith only [left_contact z q,j]) (le_abs_self (s-a))
  · right
    rw [loss,le_div_iff₀ (z.trans_le q)]
    exact le_trans (by linarith only [right_contact z q,j]) (neg_le_abs (s-b))

theorem unique_center (z : 0 < a) (q : a ≤ b) {s : ℝ}
    (l : loss s a ≤ risk a b) (h : loss s b ≤ risk a b) : s = center a b := by
  rw [loss,div_le_iff₀ z,abs_le] at l
  rw [loss,div_le_iff₀ (z.trans_le q),abs_le] at h
  linarith only [left_contact z q,right_contact z q,l.2,h.1]

theorem certificate (z : 0 < a) (q : a ≤ b) (t : ℝ) :
    (∃ s, ∀ x ∈ Set.Icc a b, loss s x ≤ t) ↔ (1-t)*b ≤ (1+t)*a := by
  have e : risk a b ≤ t ↔ (1-t)*b ≤ (1+t)*a := by
    rw [risk,div_le_iff₀ (add_pos z (z.trans_le q))]
    constructor <;> intro h <;> linarith
  rw [← e]
  constructor
  · rintro ⟨s,h⟩
    exact (contact_lower z q s).elim (fun p => p.trans (h _ ⟨le_rfl,q⟩))
      (fun p => p.trans (h _ ⟨q,le_rfl⟩))
  · intro u
    exact ⟨_,fun _ hx => (center_bound z hx).trans u⟩

end Halo
