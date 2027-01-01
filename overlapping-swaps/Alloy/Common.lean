module

public import Alloy.Rules

/-! Common double flux, validity and the maximal reversible endpoint. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

variable {w z : Four}

theorem sparse_row (ha : 0 < a)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q ≤ 1)
    (hx : 0 ≤ x) (hxp : x ≤ p) (hxq : x ≤ q)
    (hm : 0 ≤ m) (hma : m ≤ a) (hmb : m ≤ b) (hmc : m ≤ c) :
    allowed a (p*min a b) (q*min a c) (x*m) := by
  have p1 := mul_le_mul_of_nonneg_left (min_le_left a b) hp
  have q1 := mul_le_mul_of_nonneg_left (min_le_left a c) hq
  have s := mul_le_mul_of_nonneg_right hs ha.le
  exact ⟨max_le (mul_nonneg hx hm) (by linarith only [p1,q1,s,mul_nonneg hx hm]),
    le_min (mul_le_mul hxp (le_min hma hmb) hm hp)
      (mul_le_mul hxq (le_min hma hmc) hm hq)⟩

theorem common_valid (hw : w.Pos) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q ≤ 1)
    (hx : 0 ≤ x) (hxp : x ≤ p) (hxq : x ≤ q) :
    Valid w (metro w p q) (Four.flat (x*w.floor)) := by
  have m := hw.floor_pos.le
  obtain ⟨a,b,c,d⟩ := hw
  obtain ⟨A,B,C,D⟩ := w.floor_le
  simp only [Valid,metro,Four.flat]
  exact ⟨sparse_row a hp hq hs hx hxp hxq m A B C,
    by simpa only [min_comm w.b w.a] using sparse_row b hp hq hs hx hxp hxq m B A D,
    by simpa only [min_comm w.c w.a] using sparse_row c hp hq hs hx hxp hxq m C D A,
    by simpa only [min_comm w.d w.c,min_comm w.d w.b] using
      sparse_row d hp hq hs hx hxp hxq m D C B⟩

theorem flat_detailed (e : Edges) (t : ℝ) : Detailed e (Four.flat t) := by
  rw [detailed_iff]
  rfl

theorem common_upper (hw : w.Pos) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hv : Valid w (metro w p q) (Four.flat t)) : t ≤ min p q * w.floor := by
  simp only [Valid,metro,Four.flat,allowed,le_min_iff] at hv
  obtain ⟨⟨_,ab,ac⟩,⟨_,_,bd⟩,⟨_,cd,_⟩,_⟩ := hv
  rw [min_mul_of_nonneg _ _ hw.floor_pos.le]
  refine le_min ?_ ?_
  · rw [Four.floor,mul_min_of_nonneg _ _ hp]
    exact le_min ab cd
  · simp only [Four.floor,mul_min_of_nonneg _ _ hq,le_min_iff] at ac bd ⊢
    exact ⟨⟨ac.1,bd.1⟩,ac.2,bd.2⟩

theorem common_extremal (hw : w.Pos) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hv : Valid w (metro w p q) z) (hd : Detailed (metro w p q) z) :
    z.a ≤ min p q*w.floor := by
  rw [(detailed_iff _ _).mp hd] at hv
  exact common_upper hw hp hq hv

def exclusive : LocalRule := ⟨fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0⟩

theorem exclusive_exact (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q ≤ 1) (hw : w.Pos) :
    ExactAt exclusive p q w := by
  have v := common_valid hw hp hq hs le_rfl hp hq
  rw [zero_mul] at v
  exact ⟨v,(flat_detailed _ 0).balanced w⟩

end Alloy
