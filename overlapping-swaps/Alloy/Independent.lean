module

public import Alloy.Square

/-! The independent joint event and the four-corner minimum. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

def coin (a b c : ℝ) := min a b * min a c / a
def independent (w : Four) (p q : ℝ) : Four :=
  ⟨p*q*coin w.a w.b w.c, p*q*coin w.b w.a w.d,
   p*q*coin w.c w.d w.a, p*q*coin w.d w.c w.b⟩

theorem coin_prob (ha : 0 < a) (b c p q : ℝ) :
    p*q*coin a b c / a = (p*min a b/a)*(q*min a c/a) := by
  unfold coin
  field_simp

theorem coin_formula (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    coin a b c = min (min a b) (min c (b*c/a)) := by
  rw [coin,div_eq_iff ha.ne',min_mul_of_nonneg _ _ ha.le,
    min_mul_of_nonneg _ _ ha.le,min_mul_of_nonneg _ _ ha.le,div_mul_cancel₀ _ ha.ne',
    mul_min_of_nonneg _ _ (le_min ha.le hb.le),min_mul_of_nonneg _ _ hc.le,mul_comm a c,min_mul_of_nonneg _ _ ha.le]

theorem coin_le (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : b*c ≤ a*d) : coin a b c ≤ Four.floor ⟨a,b,c,d⟩ := by
  rw [coin_formula ha hb hc,Four.floor]
  exact min_le_min le_rfl (min_le_min le_rfl ((div_le_iff₀ ha).mpr (by linarith only [he])))

theorem le_coin (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : a*d ≤ b*c) (ma : m ≤ a) (mb : m ≤ b) (mc : m ≤ c) (md : m ≤ d) :
    m ≤ coin a b c := by
  rw [coin_formula ha hb hc]
  exact le_min (le_min ma mb)
    (le_min mc (md.trans ((le_div_iff₀ ha).mpr (by linarith only [he]))))

theorem coin_eq (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : a*d=b*c) :
    coin a b c = min (min a b) (min c d) := by
  rw [coin_formula ha hb hc,← he,mul_div_cancel_left₀ _ ha.ne']

theorem ind_factor {w : Four} (hw : w.Pos) (he : w.a*w.d = w.b*w.c) (p q : ℝ) :
    independent w p q = Four.flat (p*q*w.floor) := by
  obtain ⟨a,b,c,d⟩ := hw
  simp only [independent,Four.flat,Four.floor,coin_eq a b c he,coin_eq b a d he.symm,
    coin_eq c d a (show w.c*w.b=w.d*w.a by linarith only [he]),
    coin_eq d c b (show w.d*w.a=w.c*w.b by linarith only [he]),
    min_comm,min_left_comm]

end Alloy
