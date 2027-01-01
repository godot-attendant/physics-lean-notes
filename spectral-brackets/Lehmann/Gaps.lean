module

public import Lehmann.Stagger

/-! Any fixed pattern of K phases has a gap at least as large as their mean. -/

@[expose] public section

noncomputable section
namespace Lehmann

variable {A B w t L R g m h u v : ℝ} {n : ℕ}

variable {p : ℝ} {k i j : ℕ} {x : ℕ → ℝ}

theorem first_gap (e : x 0 = 0) (l : ∀ i, i < k → x (i+1)-x i < p) (hk : 0 < k) :
    x k < k*p := by
  induction k with
  | zero => exact False.elim ((Nat.lt_irrefl _) hk)
  | succ k ih =>
    have last := l k (Nat.lt_succ_self _)
    push_cast
    rcases k.eq_zero_or_pos with h|h
    · subst k
      norm_num at last ⊢
      linarith
    · have z := ih (fun i hi => l i (hi.trans (Nat.lt_succ_self k))) h
      linarith

theorem large_gap (e : x 0 = 0) (f : x k = k*p) (hk : 0 < k) :
    ∃ j < k, p ≤ x (j+1)-x j := by
  by_contra! h
  exact (first_gap e h hk).ne f

theorem avoid {a b : ℝ} (hm : Monotone x) (e : x 0 = 0) (f : x k = h) (hh : 0 < h)
    (hj : j < k) (gap : b-a ≤ x (j+1)-x j) (hi : i < k) (m : ℤ) :
    ¬ (a < a-x j+x i+m*h ∧ a-x j+x i+m*h < b) := by
  rintro ⟨l,r⟩
  have e₁ : x i ≤ h := (hm hi.le).trans_eq f
  have e₂ : x (j+1) ≤ h := (hm hj).trans_eq f
  have e₃ : 0 ≤ x i := e.symm.trans_le (hm (Nat.zero_le _))
  have e₄ : 0 ≤ x j := e.symm.trans_le (hm (Nat.zero_le _))
  rcases lt_trichotomy m 0 with z|z|z
  · have v : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right v hh.le]
  · subst m
    simp only [Int.cast_zero,zero_mul,add_zero] at l r
    rcases le_or_gt i j with q|q
    · linarith [hm q]
    · linarith [hm (show j+1 ≤ i from q)]
  · have v : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    linarith [mul_le_mul_of_nonneg_right v hh.le]

theorem no_better_phases (hm : Monotone x) (e : x 0 = 0) (f : x k = h)
    (hk : 0 < k) (hp : h = k*p) (hh : 0 < h) (ha : h ≤ A) (hb : h ≤ B)
    (hw : 0 < w) (hw1 : w ≤ 1) (small : worst A B w h ≤ p) :
    ∃ (s : Spectrum A B w 2) (u : ℝ), atEnds s ∧
      ∀ i < k, ∀ m : ℤ, ¬ captures s h (u+x i+m*h) := by
  obtain ⟨s,L,R,q,_,z,c⟩ := sharp_width hh ha hb hw hw1
  obtain ⟨j,hj,gap⟩ := large_gap e (f.trans hp) hk
  have step : endAt h L-startAt h R ≤ x (j+1)-x j :=
    (le_max_right _ _).trans (z.trans_le (small.trans gap))
  refine ⟨s,startAt h R-x j,q,?_⟩
  intro i hi m a
  exact avoid hm e f hh hj step hi m ((c _).mp a)

end Lehmann
