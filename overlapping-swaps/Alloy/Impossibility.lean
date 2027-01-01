module

public import Alloy.Escape
public import Alloy.Common

/-! The exact two-odds obstruction for rules with three visible corners. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

variable {F : LocalRule} {w : Four}

theorem two_odds_zero (hp : p ≤ 1) (hq : q ≤ 1) (hk : 0 < k)
    (hr : 0 < r) (hr1 : r < 1) (hu : Universal F p q k r) (hw : w.Pos) :
    F.apply w = Four.flat 0 := by
  have hz : ∀ v : Four, v.Pos → v.a*v.d=k*v.b*v.c → F.apply v = Four.flat 0 :=
    fun _ h e => base_zero hp hq hu h e hr hr1
  obtain ⟨a,b,c,d⟩ := hw
  have eA := congrArg Four.a (hz ⟨w.a,w.b,w.c,k*w.b*w.c/w.a⟩
    ⟨a,b,c,by positivity⟩ (by dsimp; field_simp))
  have eB := congrArg Four.b (hz ⟨w.a,w.b,w.a*w.d/(k*w.b),w.d⟩
    ⟨a,b,by positivity,d⟩ (by dsimp; field_simp))
  have eC := congrArg Four.c (hz ⟨w.a,w.a*w.d/(k*w.c),w.c,w.d⟩
    ⟨a,by positivity,c,d⟩ (by dsimp; field_simp))
  have eD := congrArg Four.d (hz ⟨k*w.b*w.c/w.d,w.b,w.c,w.d⟩
    ⟨by positivity,b,c,d⟩ (by dsimp; field_simp))
  rw [LocalRule.apply,Four.flat,Four.mk.injEq]
  exact ⟨eA,eB,eC,eD⟩

theorem local_feasible (hp : 0 ≤ p) (hq : 0 ≤ q) (hp1 : p ≤ 1) (hq1 : q ≤ 1)
    (hk : 0 < k) (hr : 0 < r) (hr1 : r < 1) :
    (∃ F, Universal F p q k r) ↔ p+q ≤ 1 := by
  constructor
  · rintro ⟨F,hu⟩
    have w : Four.Pos ⟨1,1,1,k⟩ := ⟨one_pos,one_pos,one_pos,hk⟩
    have e := (hu _ w (.inl (by simp))).1.1.1
    rw [two_odds_zero hp1 hq1 hk hr hr1 hu w] at e
    simp only [metro,Four.flat,min_self,mul_one,max_le_iff] at e
    linarith
  · exact fun hs => ⟨exclusive,fun _ hw _ => exclusive_exact hp hq hs hw⟩

theorem known_odds (hk : 0 < k) (hw : w.Pos) (he : w.a*w.d=k*w.b*w.c) :
    k*w.b*w.c/w.a=w.d ∧ w.a*w.d/(k*w.b)=w.c ∧
    w.a*w.d/(k*w.c)=w.b ∧ k*w.b*w.c/w.d=w.a := by
  obtain ⟨a,b,c,d⟩ := hw
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> linarith only [he]

def informed (k x : ℝ) : LocalRule :=
  ⟨fun a b c => x * Four.floor ⟨a,b,c,k*b*c/a⟩,fun a b d => x * Four.floor ⟨a,b,a*d/(k*b),d⟩,
    fun a c d => x * Four.floor ⟨a,a*d/(k*c),c,d⟩,fun b c d => x * Four.floor ⟨k*b*c/d,b,c,d⟩⟩

theorem informed_exact (hk : 0 < k) (hw : w.Pos) (he : w.a*w.d=k*w.b*w.c)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q ≤ 1)
    (hx : 0 ≤ x) (hxp : x ≤ p) (hxq : x ≤ q) :
    ExactAt (informed k x) p q w ∧ (informed k x).apply w = Four.flat (x*w.floor) := by
  obtain ⟨a,b,c,d⟩ := known_odds hk hw he
  have h : (informed k x).apply w = Four.flat (x*w.floor) := by
    simp only [informed,LocalRule.apply,a,b,c,d,Four.flat]
  rw [ExactAt,h]
  exact ⟨⟨common_valid hw hp hq hs hx hxp hxq,(flat_detailed _ _).balanced _⟩,rfl⟩

end Alloy
