module

public import Alloy.Bounds
public import Alloy.Query

/-! Certified endpoint rows for an adaptive joint-energy query. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

def star (b c d : ℝ) : Four := ⟨1,b,c,d⟩
def joint (b c d x : ℝ) := x * (star b c d).floor

theorem star_inside (hb : 0 < b) (hc : 0 < c) (hr : 0 < r)
    (hd : r*b*c ≤ d) (hu : d ≤ b*c/r) :
    (star b c d).Pos ∧ Band (star b c d) r := by
  have t := (le_div_iff₀ hr).mp hu
  exact ⟨⟨one_pos,hb,hc,lt_of_lt_of_le (by positivity) hd⟩,
    by simp only [Band,star,mul_one,one_mul];exact ⟨hd,by linarith only [t]⟩⟩

theorem endpoints_ordered (hb : 0 < b) (hc : 0 < c) (hr : 0 < r) (hr1 : r ≤ 1) :
    r*b*c ≤ b*c/r := by
  rw [le_div_iff₀ hr]
  have h : r^2 ≤ 1 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right h (mul_pos hb hc).le]

theorem star_valid (hb : 0 < b) (hc : 0 < c) (hr : 0 < r) (hr1 : r ≤ 1)
    (hd : r*b*c ≤ d) (hu : d ≤ b*c/r)
    (h : Rates p q) (hx : 0 ≤ x) (hs : p+q ≤ 1+x*r) (hp : x ≤ p) (hq : x ≤ q) :
    allowed 1 (p*min 1 b) (q*min 1 c) (joint b c d x) :=
  (simultaneous_valid (star_inside hb hc hr hd hu).1 h hr.le hr1
    (star_inside hb hc hr hd hu).2 hx hs hp hq).1

theorem joint_mono (b c : ℝ) (hx : 0 ≤ x) (h : d ≤ t) :
    joint b c d x ≤ joint b c t x :=
  mul_le_mul_of_nonneg_left (min_le_min le_rfl (min_le_min le_rfl h)) hx

theorem star_screen (hb : 0 < b) (hc : 0 < c) (hr : 0 < r) (hr1 : r ≤ 1)
    (h : Rates p q) (hx : 0 ≤ x) (hs : p+q ≤ 1+x*r) (hp : x ≤ p) (hq : x ≤ q) :
    let u := p*min 1 b
    let v := q*min 1 c
    ∃ z, Nonnegative z ∧ 1-z.total = 2*(joint b c (b*c/r) x - joint b c (r*b*c) x) ∧
      ∀ d : ℝ, r*b*c ≤ d → d ≤ b*c/r →
        ∃ y, Nonnegative y ∧ y.total=1-z.total ∧ sum4 z y=row 1 u v (joint b c d x) := by
  have t := endpoints_ordered hb hc hr hr1
  have L := star_valid hb hc hr hr1 le_rfl t h hx hs hp hq
  have H := star_valid hb hc hr hr1 t le_rfl h hx hs hp hq
  obtain ⟨z,a,e,k⟩ := query_attained L H
  refine ⟨z,a,e,?_⟩
  intro d l u
  obtain ⟨y,f,g,j⟩ := (k _ (joint_mono b c hx l) (joint_mono b c hx u)).2
  exact ⟨y,f,g.trans e.symm,j⟩

end Alloy
