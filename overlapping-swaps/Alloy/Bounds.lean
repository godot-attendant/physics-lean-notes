module

public import Alloy.Traffic
public import Alloy.Odds

/-! Regularity and simultaneous control of four local lower bounds. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

variable {w : Four} {e : Edges}

theorem regular_row (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : x ≤ a) (hya : y ≤ a) :
    allowed a x y (min x y) :=
  ⟨max_le (le_min hx hy) (le_min (by linarith) (by linarith)),le_rfl⟩

theorem met_regular (hw : w.Pos) (h : Rates p q) : Regular w (metro w p q) := by
  obtain ⟨a,b,c,d⟩ := hw
  have ab := cap a b h.p1
  have ac := cap a c h.q1
  have bd := cap b d h.q1
  have cd := cap c d h.p1
  have X := mul_nonneg h.p0 (le_min a.le b.le)
  have Y := mul_nonneg h.q0 (le_min a.le c.le)
  have Z := mul_nonneg h.q0 (le_min b.le d.le)
  have W := mul_nonneg h.p0 (le_min c.le d.le)
  exact ⟨regular_row X Y ab.1 ac.1,regular_row X Z ab.2 bd.1,
    regular_row W Y cd.1 ac.2,regular_row W Z cd.2 bd.2⟩

theorem cross_bound {w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (xa : x ≤ a) (ya : y ≤ a) (zd : z ≤ d) (wd : w ≤ d)
    (hd : x+y-a ≤ d) (ha : w+z-d ≤ a)
    (h1 : x+y-a ≤ z+w) (h2 : w+z-d ≤ x+y) :
    max 0 (x+y-a)+max 0 (w+z-d) ≤ min x z + min w y := by
  rw [add_min,min_add,min_add]
  simp only [le_min_iff]
  rcases le_total 0 (x+y-a) with A|A <;> rcases le_total 0 (w+z-d) with B|B <;>
    (first | rw [max_eq_left A] | rw [max_eq_right A]) <;>
    (first | rw [max_eq_left B] | rw [max_eq_right B]) <;>
    repeat' first | constructor | linarith

theorem minimum_sum (h : Rates p q) (hm : 0 ≤ m) (hs : 1 ≤ p+q)
    (hx : m ≤ x) (hy : m ≤ y) : m ≤ p*x+q*y := by
  have k := mul_le_mul_of_nonneg_right hs hm
  exact le_trans (by linarith only [k] : m ≤ p*m + q*m)
    (add_le_add (mul_le_mul_of_nonneg_left hx h.p0) (mul_le_mul_of_nonneg_left hy h.q0))

theorem all_lower (hw : w.Pos) (h : Rates p q) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (he : Band w r) (hx : 0 ≤ x) (hs : p+q ≤ 1+x*r) :
    let l := (metro w p q).lower w
    l.a ≤ x*w.floor ∧ l.b ≤ x*w.floor ∧ l.c ≤ x*w.floor ∧ l.d ≤ x*w.floor := by
  obtain ⟨a,b,c,d⟩ := hw
  obtain ⟨f,g⟩ := he
  have L := floor_bound a b c d h hx hs hr hr1 f
  have M := floor_bound b a d c h hx hs hr hr1 g
  have N := floor_bound c d a b h hx hs hr hr1 (by linarith only [g])
  have O := floor_bound d c b a h hx hs hr hr1 (by linarith only [f])
  simp only [Four.floor,Edges.lower,metro]
  refine ⟨L,?_,?_,?_⟩
  · simpa only [deficit,min_comm,min_left_comm] using M
  · simpa only [deficit,min_comm,min_left_comm] using N
  · simpa only [deficit,min_comm,min_left_comm] using O

theorem simultaneous_valid (hw : w.Pos) (h : Rates p q) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (he : Band w r) (hx : 0 ≤ x) (hs : p+q ≤ 1+x*r)
    (hp : x ≤ p) (hq : x ≤ q) : Valid w (metro w p q) (Four.flat (x*w.floor)) := by
  obtain ⟨A,B,C,D⟩ := all_lower hw h hr hr1 he hx hs
  obtain ⟨a,b,c,d⟩ := w.floor_le
  have X := mul_le_mul hp (le_min a b) hw.floor_pos.le h.p0
  have Y := mul_le_mul hq (le_min a c) hw.floor_pos.le h.q0
  have Z := mul_le_mul hq (le_min b d) hw.floor_pos.le h.q0
  have W := mul_le_mul hp (le_min c d) hw.floor_pos.le h.p0
  exact ⟨⟨A,le_min X Y⟩,⟨B,le_min X Z⟩,⟨C,le_min W Y⟩,⟨D,le_min W Z⟩⟩

end Alloy
