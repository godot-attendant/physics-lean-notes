module

public import Alloy.Common
public import Alloy.Independent

/-! Odds band and a sharp deficit estimate at one corner. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

structure Rates (p q : ℝ) : Prop where
  p0 : 0 ≤ p
  q0 : 0 ≤ q
  p1 : p ≤ 1
  q1 : q ≤ 1

def Band (w : Four) (r : ℝ) :=
  r*w.b*w.c ≤ w.a*w.d ∧ r*w.a*w.d ≤ w.b*w.c

def deficit (a b c p q : ℝ) := max 0 (p*min a b+q*min a c-a)

theorem bill (hp : p ≤ 1) (hq : q ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : x ≤ a) (hya : y ≤ a) :
    (p*x+q*y-a)*a ≤ (p+q-1)*x*y := by
  have z := mul_nonneg (sub_nonneg.mpr hxa) (sub_nonneg.mpr hya)
  have u := mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) hx) (sub_nonneg.mpr hya)
  have v := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq) hy) (sub_nonneg.mpr hxa)
  linarith only [z,u,v]

theorem deficit_cap (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : p ≤ 1) (hq : q ≤ 1) (hs : p+q ≤ 1+x) (hx : 0 ≤ x) :
    deficit a b c p q ≤ x*coin a b c := by
  have u := le_min ha.le hb.le
  have v := le_min ha.le hc.le
  rw [deficit,coin,←mul_div_assoc]
  refine max_le (div_nonneg (mul_nonneg hx (mul_nonneg u v)) ha.le) ((le_div_iff₀ ha).mpr ?_)
  have t := mul_le_mul_of_nonneg_right (show p+q-1 ≤ x by linarith only [hs]) (mul_nonneg u v)
  linarith only [t,bill hp hq u v (min_le_left _ _) (min_le_left _ _)]

theorem coin_scaled (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (_hd : 0 < d)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (he : r*b*c ≤ a*d) :
    r*coin a b c ≤ min (min a b) (min c d) := by
  rw [coin_formula ha hb hc]
  have s : 0 ≤ min (min a b) (min c (b*c/a)) :=
    le_min (le_min ha.le hb.le) (le_min hc.le (div_nonneg (mul_nonneg hb.le hc.le) ha.le))
  have k := mul_le_mul_of_nonneg_right hr1 s
  rw [one_mul] at k
  refine le_min (k.trans (min_le_left _ _)) (le_min
    (k.trans ((min_le_right _ _).trans (min_le_left _ _))) ?_)
  refine (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (min_le_right _ _)) hr).trans ?_
  rw [←mul_div_assoc,div_le_iff₀ ha]
  linarith only [he]

theorem floor_bound (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : Rates p q) (hx : 0 ≤ x) (hs : p+q ≤ 1+x*r)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (he : r*b*c ≤ a*d) :
    deficit a b c p q ≤ x*min (min a b) (min c d) := by
  refine (deficit_cap ha hb hc h.p1 h.q1 hs (mul_nonneg hx hr)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (coin_scaled ha hb hc hd hr hr1 he) hx

end Alloy
