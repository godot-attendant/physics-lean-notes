module

public import Alloy.Reserve
public import Alloy.Budget

/-! Constructive weighted marginals with reduced query variation. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

variable {v : Four}

def smooth (s r : ℝ) (v : Four) := s*reserve r v.a v.b v.c v.d

theorem reserve_deficit (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hr : 0 < r) (hr1 : r ≤ 1) (he : r*b*c ≤ a*d) (hg : r*a*d ≤ b*c)
    (h : Rates p q) (hs : 0 ≤ s) (h1 : p+q ≤ 1+s) :
    deficit a b c p q ≤ s*reserve r a b c d :=
  (deficit_cap ha hb hc h.p1 h.q1 h1 hs).trans
    (mul_le_mul_of_nonneg_left (coin_reserve ha hb hc hd hr hr1 he hg) hs)

theorem smooth_valid (hv : v.Pos) (hr : 0 < r) (hr1 : r ≤ 1) (he : Band v r)
    (h : Rates p q) (hs : 0 ≤ s) (h1 : p+q ≤ 1+s) (h2 : s ≤ min p q*r) :
    Valid v (metro v p q) (Four.flat (smooth s r v)) := by
  apply (interval_iff hv h).mpr
  obtain ⟨a,b,c,d⟩ := hv
  obtain ⟨f,g⟩ := he
  constructor
  · have A := reserve_deficit a b c d hr hr1 f g h hs h1
    have B := reserve_deficit b a d c hr hr1 g f h hs h1
    have C := reserve_deficit c d a b hr hr1 (by linarith only [g]) (by linarith only [f]) h hs h1
    have D := reserve_deficit d c b a hr hr1 (by linarith only [f]) (by linarith only [g]) h hs h1
    rw [flipX] at B
    rw [flipY] at C
    rw [flipD] at D
    simp only [jointLower,smooth,Edges.lower,metro,max_le_iff]
    simp only [deficit,max_le_iff,min_comm] at A B C D
    exact ⟨⟨A,B⟩,C,D⟩
  · have base : reserve r v.a v.b v.c v.d ≤ v.floor/r := by
      unfold reserve Four.floor
      have eq : min (min v.a v.d) (min v.b v.c)=min (min v.a v.b) (min v.c v.d) := by
        simp only [min_comm,min_left_comm]
      rw [eq]
      exact min_le_left _ _
    have top : 0 < v.floor := Four.Pos.floor_pos ⟨a,b,c,d⟩
    have j := mul_le_mul_of_nonneg_right h2 (div_pos top hr).le
    rw [mul_assoc,mul_div_cancel₀ _ hr.ne'] at j
    exact (mul_le_mul_of_nonneg_left base hs).trans j

end Alloy
