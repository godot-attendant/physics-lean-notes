module

public import Alloy.Query
public import Alloy.Stability
public import Alloy.Smoothed

/-! Explicit sampler requiring only the three visible weights until it queries. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

def clipLow (u v s r e : ℝ) := max (max 0 (u+v-1)) (s*(e-(1-r)))
def clipHigh (u v s e : ℝ) := min (min u v) (s*e)

theorem clipped (ht : allowed 1 u v t) (ha : s*(x-(1-r)) ≤ t) (hb : t ≤ s*x) :
    let l := clipLow u v s r x
    let h := clipHigh u v s x
    allowed 1 u v l ∧ allowed 1 u v h ∧ l ≤ t ∧ t ≤ h ∧ 2*(h-l) ≤ 2*s*(1-r) := by
  have l := max_le ht.1 ha
  have h := le_min ht.2 hb
  have e : s*(x-(1-r)) ≤ clipLow u v s r x := le_max_right _ _
  have f : clipHigh u v s x ≤ s*x := min_le_right _ _
  exact ⟨⟨le_max_left _ _,l.trans ht.2⟩,⟨ht.1.trans h,min_le_left _ _⟩,l,h,
    by linarith only [e,f]⟩

theorem smooth_screen (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hr : 0 < r) (hr1 : r ≤ 1) (he : Band ⟨1,b,c,d⟩ r)
    (h : Rates p q) (hs : 0 ≤ s) (h1 : p+q ≤ 1+s) (h2 : s ≤ min p q*r) :
    let u := p*min 1 b
    let v := q*min 1 c
    let t := s*reserve r 1 b c d
    let l := clipLow u v s r (estimate r 1 b c)
    let k := clipHigh u v s (estimate r 1 b c)
    Nonnegative (shared u v l k) ∧ Nonnegative (residual l k t) ∧
    sum4 (shared u v l k) (residual l k t)=row 1 u v t ∧
    1-(shared u v l k).total ≤ 2*s*(1-r) := by
  have va : allowed 1 (p*min 1 b) (q*min 1 c) (s*reserve r 1 b c d) :=
    (smooth_valid ⟨one_pos,hb,hc,hd⟩ hr hr1 he h hs h1 h2).1
  have L := visible_lower one_pos hb hc hd hr hr1 he.1 he.2
  rw [mul_one] at L
  obtain ⟨a,k,i,j,m⟩ := clipped va (mul_le_mul_of_nonneg_left L hs)
    (mul_le_mul_of_nonneg_left (visible_upper hr) hs)
  exact ⟨shared_valid a k,residual_valid i j,split_row _ _ _ _ _,(common_mass _ _ _ _).le.trans m⟩

end Alloy
