module

public import Alloy.Reserve

/-! Sensitivity bound across arbitrary completions of the same local inputs. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

theorem cap_changed (ha : 0 < a) (hd : 0 < d) (hr1 : r ≤ 1)
    (ma : r*x ≤ a) (side : x ≤ a ∨ (x ≤ b ∧ x ≤ c)) (he : r*a*d ≤ b*c) :
    x-(1-r)*a ≤ slopeCap r d b c := by
  have e : r*a ≤ b*c/d := (le_div_iff₀ hd).mpr he
  have k := sub_nonneg.mpr hr1
  rw [slopeCap]
  rcases side with h|h
  · linarith only [h,e,mul_nonneg k hd.le]
  rcases le_total x d with h'|h'
  · linarith only [e,ma,mul_le_mul_of_nonneg_left h' k]
  have f : x ≤ b*c/d := (le_div_iff₀ hd).mpr
    (mul_le_mul h.1 (h'.trans h.2) hd.le (hd.le.trans (h'.trans h.1)))
  linarith only [f,mul_nonneg k ha.le,mul_nonneg k hd.le]


def estimate (r a b c : ℝ) :=
  min (min a (min b c) / r) (min (max a (min b c)) (slopeCap r a b c))

structure Seen (r a b c x : ℝ) : Prop where
  A : r*x ≤ a
  B : r*x ≤ b
  C : r*x ≤ c
  side : x ≤ a ∨ (x ≤ b ∧ x ≤ c)
  fa : x ≤ slopeCap r a b c

theorem seen_iff (hr : 0 < r) : x ≤ estimate r a b c ↔ Seen r a b c x := by
  simp only [estimate,le_min_iff,le_div_iff₀ hr,mul_comm x r,le_max_iff]
  constructor
  · rintro ⟨⟨A,B,C⟩,s,f⟩
    exact ⟨A,B,C,s,f⟩
  · intro h
    exact ⟨⟨h.A,h.B,h.C⟩,h.side,h.fa⟩

theorem visible_upper (hr : 0 < r) : reserve r a b c d ≤ estimate r a b c := by
  have e : Safe r a b c d (reserve r a b c d) := (safe_iff hr).mp le_rfl
  exact (seen_iff hr).mpr ⟨e.A,e.B,e.C,e.side.imp And.left id,e.fa⟩

theorem stable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hr : 0 < r) (hr1 : r ≤ 1) (he : r*b*c ≤ a*d) (hg : r*a*d ≤ b*c)
    (e : Seen r a b c x) : Safe r a b c d (x-(1-r)*a) := by
  let y := x-(1-r)*a
  have h : y ≤ x := sub_le_self _ (mul_nonneg (sub_nonneg.mpr hr1) ha.le)
  have u := mul_le_mul_of_nonneg_left h hr.le
  have l : y ≤ b ∧ y ≤ c := by
    rcases e.side with f|f
    · have v : y ≤ r*x := by
        unfold y
        linarith only [mul_le_mul_of_nonneg_left f (sub_nonneg.mpr hr1)]
      exact ⟨v.trans e.B,v.trans e.C⟩
    exact ⟨h.trans f.1,h.trans f.2⟩
  have m : y ≤ b*c/a := by
    have w := e.fa
    unfold y
    rw [slopeCap] at w
    linarith only [w]
  have n : r*y ≤ d := (mul_le_mul_of_nonneg_left m hr.le).trans (by
    rw [←mul_div_assoc,div_le_iff₀ ha]
    linarith only [he])
  have side : x ≤ a ∨ (x ≤ b ∧ x ≤ c) := e.side
  have u1 := mul_le_mul_of_nonneg_left l.2 (mul_pos hr hb).le
  have u2 := mul_le_mul_of_nonneg_left l.1 (mul_pos hr hc).le
  exact ⟨u.trans e.A,u.trans e.B,u.trans e.C,n,.inr l,h.trans e.fa,
    cap_changed ha hd hr1 e.A side hg,cap_two hb hr hr1 (u1.trans he) l.1,
    cap_two hc hr hr1 (by linarith only [u2,he] : r*c*y ≤ a*d) l.2⟩


theorem visible_lower (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hr : 0 < r) (hr1 : r ≤ 1) (he : r*b*c ≤ a*d) (hg : r*a*d ≤ b*c) :
    estimate r a b c - (1-r)*a ≤ reserve r a b c d :=
  (safe_iff hr).mpr (stable ha hb hc hd hr hr1 he hg ((seen_iff hr).mp le_rfl))

theorem reserve_width (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hr : 0 < r) (hr1 : r ≤ 1) (he : r*b*c ≤ a*d) (hg : r*a*d ≤ b*c) (t : ℝ) :
    reserve r a b c t - reserve r a b c d ≤ (1-r)*a := by
  have k := visible_lower ha hb hc hd hr hr1 he hg
  linarith only [k,visible_upper (a:=a) (b:=b) (c:=c) (d:=t) hr]

end Alloy
