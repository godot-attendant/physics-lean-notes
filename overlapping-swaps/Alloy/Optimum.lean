module

public import Alloy.Stability
public import Alloy.Smoothed

/-! Sharp minimax query probability at the maximal reversible rate. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

variable {v w : Four}

theorem blind_width (hv : v.Pos) (hr : 0 < r) (hr1 : r ≤ 1) (e : Band v r)
    (b : Blind v w u) : reserve r w.a w.b w.c w.d - reserve r v.a v.b v.c v.d ≤ (1-r)*u := by
  obtain ⟨A,B,C,D⟩ := hv
  obtain ⟨m,n⟩ := e
  cases b with
  | A i j k =>
    rw [←i,←j,←k]
    exact reserve_width A B C D hr hr1 m n _
  | B i j k =>
    rw [←i,←j,←k,← flipX r v.a v.b w.c v.d,← flipX r v.a v.b v.c v.d]
    exact reserve_width B A D C hr hr1 n m _
  | C i j k =>
    rw [←i,←j,←k,← flipY r v.a w.b v.c v.d,← flipY r v.a v.b v.c v.d]
    exact reserve_width C D A B hr hr1 (by linarith only [n]) (by linarith only [m]) _
  | D i j k =>
    rw [←i,←j,←k,← flipD r w.a v.b v.c v.d,← flipD r v.a v.b v.c v.d]
    exact reserve_width D C B A hr hr1 (by linarith only [m]) (by linarith only [n]) _

def budgetAll (p q r H : ℝ) :=
  ∃ f : Four → ℝ, (∀ v : Four, v.Pos → Band v r → Valid v (metro v p q) (Four.flat (f v))) ∧
    ∀ v w : Four, v.Pos → w.Pos → Band v r → Band w r →
      ∀ u, Blind v w u → 2*(f w-f v) ≤ H*u

theorem upper_price (h : Rates p q) (hr : 0 < r) (hr1 : r ≤ 1)
    (hs : 0 ≤ s) (h1 : p+q ≤ 1+s) (h2 : s ≤ min p q*r) :
    budgetAll p q r (2*s*(1-r)) := by
  refine ⟨smooth s r,fun _ hv e => smooth_valid hv hr hr1 e h hs h1 h2,?_⟩
  intro v w hv _ ev _ u b
  have k := mul_le_mul_of_nonneg_left (blind_width hv hr hr1 ev b) hs
  unfold smooth
  linarith only [k]

theorem lower_price (h : Rates p q) (hr : 0 < r) (hr1 : r ≤ 1)
    (U : budgetAll p q r H) : 2*(p+q-1-min p q*r^2) ≤ H := by
  let v : Four := ⟨1,1,r,r^2⟩
  let w : Four := ⟨1,1,r,1⟩
  have a : v.Pos := ⟨one_pos,one_pos,hr,pow_pos hr _⟩
  have b : w.Pos := ⟨one_pos,one_pos,hr,one_pos⟩
  have e : Band v r := by
    simp only [Band,v,mul_one,one_mul]
    exact ⟨by linarith,mul_le_of_le_one_right hr.le (by nlinarith)⟩
  have f : Band w r := by simp [Band,w,show r*r ≤ 1 by nlinarith]
  obtain ⟨F,hv,k⟩ := U
  have small := common_upper a h.p0 h.q0 (hv v a e)
  have cap : F v ≤ min p q*r^2 := small.trans
    (mul_le_mul_of_nonneg_left v.floor_le.2.2.2 (le_min h.p0 h.q0))
  have big := (hv w b f).2.1.1
  have upper := k v w a b e f 1 (.A rfl rfl rfl)
  simp only [metro,w,Four.flat,min_self,mul_one,max_le_iff] at big
  change 0 ≤ F w ∧ p+q-1 ≤ F w at big
  linarith only [upper,cap,big.2]

theorem optimal_at_limit (h : Rates p q) (hr : 0 < r) (hr1 : r ≤ 1)
    (sat : p+q=1+min p q*r) :
    budgetAll p q r (2*min p q*r*(1-r)) ∧
      ∀ H, budgetAll p q r H → 2*min p q*r*(1-r) ≤ H := by
  constructor
  · rw [mul_assoc 2 (min p q) r]
    exact upper_price h hr hr1 (mul_nonneg (le_min h.p0 h.q0) hr.le) sat.le le_rfl
  intro H hH
  linarith only [sat,lower_price h hr hr1 hH]

end Alloy
