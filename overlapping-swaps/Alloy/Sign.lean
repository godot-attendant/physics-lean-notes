module

public import Alloy.Independent

/-! Strict sign of the one-step stationarity defect. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

variable {w : Four}

theorem strict_sum (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : b*c < a*d) :
    coin a b c + coin d c b < coin b a d + coin c d a := by
  let w := Four.mk a b c d
  let m := w.floor
  have mp : 0 < m := Four.Pos.floor_pos (v:=w) ⟨ha,hb,hc,hd⟩
  have ms : m ≤ a ∧ m ≤ b ∧ m ≤ c ∧ m ≤ d := w.floor_le
  obtain ⟨ma,mb,mc,md⟩ := ms
  have ta : coin a b c ≤ m := coin_le ha hb hc he.le
  have td : coin d c b ≤ m := by
    have h := coin_le hd hc hb (show c*b ≤ d*a by linarith only [he])
    simpa only [m,w,Four.floor,min_comm,min_left_comm] using h
  have tb := le_coin hb ha hd he.le mb ma md mc
  have tc := le_coin hc hd ha (show c*b ≤ d*a by linarith only [he]) mc md ma mb
  by_contra! h
  have am : m < a := by
    have k : m ≤ coin d c b := by linarith only [h,ta,tb,tc]
    rw [coin_formula hd hc hb] at k
    exact ((le_min_iff.mp (le_min_iff.mp k).2).2).trans_lt ((div_lt_iff₀ hd).mpr
      (by linarith only [he]))
  have dm : m < d := by
    have k : m ≤ coin a b c := by linarith only [h,td,tb,tc]
    rw [coin_formula ha hb hc] at k
    exact ((le_min_iff.mp (le_min_iff.mp k).2).2).trans_lt ((div_lt_iff₀ ha).mpr
      (by linarith only [he]))
  have bm : b = m := by
    by_contra h'
    have k : m < coin b a d := by
      rw [coin_formula hb ha hd]
      exact lt_min (lt_min (lt_of_le_of_ne mb (Ne.symm h')) am)
        (lt_min dm (mc.trans_lt ((lt_div_iff₀ hb).mpr (by linarith only [he]))))
    linarith only [h,ta,td,k,tc]
  have cm : c = m := by
    by_contra h'
    have k : m < coin c d a := by
      rw [coin_formula hc hd ha]
      exact lt_min (lt_min (lt_of_le_of_ne mc (Ne.symm h')) dm)
        (lt_min am (mb.trans_lt ((lt_div_iff₀ hc).mpr (by linarith only [he]))))
    linarith only [h,ta,td,tb,k]
  have k : m ≤ coin a b c := by linarith only [h,td,tb,tc]
  rw [coin_formula ha hb hc,bm,cm] at k
  exact (not_lt.mpr ((le_min_iff.mp (le_min_iff.mp k).2).2))
    ((div_lt_iff₀ ha).mpr (mul_lt_mul_of_pos_left am mp))

theorem negative_bias (hw : w.Pos) (hp : 0 < p) (hq : 0 < q)
    (he : w.b*w.c < w.a*w.d) : (independent w p q).parity < 0 := by
  obtain ⟨a,b,c,d⟩ := hw
  have h := mul_lt_mul_of_pos_left (strict_sum a b c d he) (mul_pos hp hq)
  simp only [Four.parity,independent]
  linarith only [h]

theorem positive_bias (hw : w.Pos) (hp : 0 < p) (hq : 0 < q)
    (he : w.a*w.d < w.b*w.c) : 0 < (independent w p q).parity := by
  obtain ⟨a,b,c,d⟩ := hw
  have h := mul_lt_mul_of_pos_left (strict_sum b a d c he) (mul_pos hp hq)
  simp only [Four.parity,independent]
  linarith only [h]

theorem independent_exact_iff (hw : w.Pos) (hp : 0 < p) (hq : 0 < q) :
    Balanced w (metro w p q) (independent w p q) ↔ w.a*w.d=w.b*w.c := by
  rw [balance_iff]
  constructor
  · intro h
    rcases lt_trichotomy (w.a*w.d) (w.b*w.c) with h'|h'|h'
    · have e := positive_bias hw hp hq h'
      unfold Four.parity at e
      linarith only [h,e]
    · exact h'
    · have e := negative_bias hw hp hq h'
      unfold Four.parity at e
      linarith only [h,e]
  · intro e
    rw [ind_factor hw e]
    rfl

end Alloy
