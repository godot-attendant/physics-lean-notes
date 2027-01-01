module

public import Alloy.Odds

/-! A symmetric flux with a small variation under changes of one corner. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

def slopeCap (r a b c : ℝ) := b*c/a + (1-r)*a

def reserve (r a b c d : ℝ) :=
  min ((min (min a d) (min b c))/r)
    (min (max (min a d) (min b c))
      (min (min (slopeCap r a b c) (slopeCap r d b c))
           (min (slopeCap r b a d) (slopeCap r c a d))))

structure Safe (r a b c d x : ℝ) : Prop where
  A : r*x ≤ a
  B : r*x ≤ b
  C : r*x ≤ c
  D : r*x ≤ d
  side : (x ≤ a ∧ x ≤ d) ∨ (x ≤ b ∧ x ≤ c)
  fa : x ≤ slopeCap r a b c
  fd : x ≤ slopeCap r d b c
  fb : x ≤ slopeCap r b a d
  fc : x ≤ slopeCap r c a d

theorem safe_iff (hr : 0 < r) : x ≤ reserve r a b c d ↔ Safe r a b c d x := by
  simp only [reserve,le_min_iff,le_div_iff₀ hr,mul_comm x r,le_max_iff]
  constructor
  · rintro ⟨⟨⟨A,D⟩,B,C⟩,s,⟨f,g⟩,i,j⟩
    exact ⟨A,B,C,D,s,f,g,i,j⟩
  · intro h
    exact ⟨⟨⟨h.A,h.D⟩,h.B,h.C⟩,h.side,⟨h.fa,h.fd⟩,h.fb,h.fc⟩

theorem cap_symm (r a b c : ℝ) : slopeCap r a b c=slopeCap r a c b := by
  rw [slopeCap,slopeCap,mul_comm b c]

theorem flipX (r a b c d : ℝ) : reserve r b a d c = reserve r a b c d := by
  rw [reserve,reserve,min_comm (min b c) (min a d),max_comm (min b c) (min a d),
    min_comm (min (slopeCap r b a d) (slopeCap r c a d))]

theorem flipD (r a b c d : ℝ) : reserve r d c b a = reserve r a b c d := by
  simp only [reserve,min_comm,cap_symm]

theorem flipY (r a b c d : ℝ) : reserve r c d a b = reserve r a b c d := by
  rw [flipD r b a d c,flipX]

theorem cap_two (ha : 0 < a) (_hr : 0 < r) (hr1 : r ≤ 1)
    (he : r*a*x ≤ b*c) (xa : x ≤ a) : x ≤ slopeCap r a b c := by
  have e : r*x ≤ b*c/a := (le_div_iff₀ ha).mpr (by linarith only [he])
  rw [slopeCap]
  linarith only [e,mul_le_mul_of_nonneg_left xa (sub_nonneg.mpr hr1)]

theorem cap_far (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (he : r*a*x ≤ b*c) (xb : x ≤ b) (xc : x ≤ c) : x ≤ slopeCap r a b c := by
  rcases le_total x a with h|h
  · exact cap_two ha hr hr1 he h
  have e : x ≤ b*c/a := (le_div_iff₀ ha).mpr (mul_le_mul xb (h.trans xc) ha.le
    (ha.le.trans (h.trans xb)))
  exact e.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hr1) ha.le))

theorem coin_reserve (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hr : 0 < r) (hr1 : r ≤ 1) (he : r*b*c ≤ a*d) (hg : r*a*d ≤ b*c) :
    coin a b c ≤ reserve r a b c d := by
  have k := coin_scaled ha hb hc hd hr.le hr1 he
  simp only [le_min_iff] at k
  have ll : coin a b c ≤ min (min a b) (min c (b*c/a)) := (coin_formula ha hb hc).le
  simp only [le_min_iff] at ll
  obtain ⟨⟨xa,xb⟩,xc,xv⟩ := ll
  have e := mul_le_mul_of_nonneg_left xa (mul_pos hr hd).le
  have f := mul_le_mul_of_nonneg_left xc (mul_pos hr hb).le
  have g := mul_le_mul_of_nonneg_left xb (mul_pos hr hc).le
  exact (safe_iff hr).mpr ⟨k.1.1,k.1.2,k.2.1,k.2.2,.inr ⟨xb,xc⟩,
    xv.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hr1) ha.le)),
    cap_far hd hr hr1 (by linarith only [e,hg]) xb xc,
    cap_two hb hr hr1 (f.trans he) xb,
    cap_two hc hr hr1 (by linarith only [g,he]) xc⟩

end Alloy
