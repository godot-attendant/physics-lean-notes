module

public import Alloy.Square

/-! Local information and consequences of the prescribed marginals. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

/-- Four arbitrary functions. Each argument list omits exactly the opposite weight. -/
structure LocalRule where
  A : ℝ → ℝ → ℝ → ℝ
  B : ℝ → ℝ → ℝ → ℝ
  C : ℝ → ℝ → ℝ → ℝ
  D : ℝ → ℝ → ℝ → ℝ

def LocalRule.apply (F : LocalRule) (w : Four) : Four :=
  ⟨F.A w.a w.b w.c,F.B w.a w.b w.d,F.C w.a w.c w.d,F.D w.b w.c w.d⟩

def ExactAt (F : LocalRule) (p q : ℝ) (w : Four) :=
  Valid w (metro w p q) (F.apply w) ∧ Balanced w (metro w p q) (F.apply w)

def Universal (F : LocalRule) (p q k r : ℝ) :=
  ∀ w : Four, w.Pos → (w.a*w.d=k*w.b*w.c ∨ r*w.a*w.d=k*w.b*w.c) → ExactAt F p q w

structure Control (w z : Four) : Prop where
  nonneg : Nonnegative z
  parity : z.a+z.d=z.b+z.c
  smallA : z.d ≤ 2*w.a
  smallB : z.c ≤ 2*w.b
  smallC : z.a+z.d ≤ 2*w.c

theorem cap (hx : 0 < x) (hy : 0 < y) (hp : p ≤ 1) :
    p * min x y ≤ x ∧ p * min x y ≤ y := by
  have e := mul_le_mul_of_nonneg_right hp (le_min hx.le hy.le)
  rw [one_mul] at e
  exact le_min_iff.mp e

theorem control {w z : Four} (hw : w.Pos) (hp : p ≤ 1) (hq : q ≤ 1)
    (hv : Valid w (metro w p q) z) (hb : Balanced w (metro w p q) z) :
    Control w z := by
  obtain ⟨ha,hb',hc,hd⟩ := hw
  have ab := cap ha hb' hp
  have ac := cap ha hc hq
  have bd := cap hb' hd hq
  have cd := cap hc hd hp
  simp only [Valid,metro,allowed,max_le_iff,le_min_iff] at hv
  obtain ⟨⟨⟨a0,_⟩,aa,ab'⟩,⟨⟨b0,_⟩,ba,_⟩,⟨⟨c0,_⟩,_,cb⟩,⟨⟨d0,_⟩,da,db⟩⟩ := hv
  rw [balance_iff] at hb
  exact ⟨⟨a0,b0,c0,d0⟩,hb,by linarith only [hb,ba,ab.1,cb,ac.1,a0],
    by linarith only [hb,aa,ab.2,db,bd.1,b0], by linarith only [ab',ac.2,da,cd.1]⟩

theorem control_zero {w z : Four} (c : Control w z) (h : z.a+z.d ≤ 0) :
    z = Four.flat 0 := by
  obtain ⟨⟨a0,b0,c0,d0⟩,hb,_,_,_⟩ := c
  cases z
  simp only [Four.flat,Four.mk.injEq] at *
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end Alloy
