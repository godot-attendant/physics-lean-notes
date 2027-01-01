module

public import Alloy.Bounds

/-! Sharp phase diagram with access to the joint energy. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

variable {w : Four} {e : Edges}

theorem band_fits (hw : w.Pos) (h : Rates p q) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (he : Band w r) (hs : p+q ≤ 1+r) : Fits w (metro w p q) := by
  rcases le_total (p+q) 1 with t|t
  · have ex := exclusive_exact h.p0 h.q0 t hw
    exact (traffic_cap ex.1 ex.2).1
  have rg := met_regular hw h
  obtain ⟨A,B,C,D⟩ := all_lower hw h hr hr1 he (x := 1) zero_le_one (by simpa using hs)
  simp only [one_mul,Edges.lower,metro] at A B C D
  have la := (le_max_right _ _).trans A
  have lb := (le_max_right _ _).trans B
  have lc := (le_max_right _ _).trans C
  have ld := (le_max_right _ _).trans D
  obtain ⟨ma,mb,mc,md⟩ := w.floor_le
  have m := hw.floor_pos.le
  have ma' := minimum_sum h m t (le_min ma mb) (le_min ma mc)
  have mb' := minimum_sum h m t (le_min ma mb) (le_min mb md)
  have mc' := minimum_sum h m t (le_min mc md) (le_min ma mc)
  have md' := minimum_sum h m t (le_min mc md) (le_min mb md)
  obtain ⟨a,b,c,d⟩ := hw
  have ab := cap a b h.p1
  have ac := cap a c h.q1
  have bd := cap b d h.q1
  have cd := cap c d h.p1
  have X := mul_nonneg h.p0 (le_min a.le b.le)
  have Y := mul_nonneg h.q0 (le_min a.le c.le)
  have Z := mul_nonneg h.q0 (le_min b.le d.le)
  have W := mul_nonneg h.p0 (le_min c.le d.le)
  have one := cross_bound X Y Z W ab.1 ac.1 bd.2 cd.2 (la.trans md) (ld.trans ma)
    (la.trans (by rw [add_comm]; exact md')) (ld.trans ma')
  have two := cross_bound X Z Y W ab.2 bd.1 ac.2 cd.1 (lb.trans mc) (lc.trans mb)
    (lb.trans (by rw [add_comm]; exact mc')) (lc.trans mb')
  exact ⟨le_min (add_le_add rg.1.1 rg.2.2.2.1) one,
    le_min two (add_le_add rg.2.1.1 rg.2.2.1.1)⟩

def tight (r : ℝ) : Four := ⟨1,1,1,r⟩

theorem tight_band (hr : 0 < r) (hr1 : r ≤ 1) : (tight r).Pos ∧ Band (tight r) r := by
  exact ⟨⟨one_pos,one_pos,one_pos,hr⟩,by simp [tight,Band,show r*r ≤ 1 by nlinarith]⟩

theorem tight_stationary {z : Four} (hr1 : r ≤ 1)
    (hv : Valid (tight r) (metro (tight r) p q) z)
    (hb : Balanced (tight r) (metro (tight r) p q) z) : p+q ≤ 1+r := by
  rw [balance_iff] at hb
  simp only [Valid,tight,metro,allowed,max_le_iff,le_min_iff,min_self,min_eq_right hr1,mul_one] at hv
  linarith only [hb,hv.1.1.2,hv.2.2.2.1.2,hv.2.1.2.2,hv.2.2.1.2.1]

theorem tight_detailed {z : Four} (hr : 0 < r) (hr1 : r ≤ 1)
    (hv : Valid (tight r) (metro (tight r) p q) z)
    (hb : Detailed (metro (tight r) p q) z) : p+q ≤ 1+min p q*r := by
  rw [(detailed_iff _ _).mp hb] at hv
  simp only [Valid,tight,metro,allowed,max_le_iff,le_min_iff,min_self,min_eq_right hr1,
    mul_one,Four.flat] at hv
  rw [min_mul_of_nonneg _ _ hr.le]
  linarith only [hv.1.1.2,le_min hv.2.2.2.2.1 hv.2.2.2.2.2]

theorem stationary_iff (h : Rates p q) (hr : 0 < r) (hr1 : r ≤ 1) :
    (∀ w : Four, w.Pos → Band w r → ∃ z, Valid w (metro w p q) z ∧ Balanced w (metro w p q) z)
    ↔ p+q ≤ 1+r := by
  constructor
  · intro H
    obtain ⟨z,hv,hb⟩ := H _ (tight_band hr hr1).1 (tight_band hr hr1).2
    exact tight_stationary hr1 hv hb
  · intro hs w hw he
    exact (feasible_iff (met_regular hw h)).mpr (band_fits hw h hr.le hr1 he hs)

theorem reversible_iff (h : Rates p q) (hr : 0 < r) (hr1 : r ≤ 1) :
    (∀ w : Four, w.Pos → Band w r → ∃ z, Valid w (metro w p q) z ∧ Detailed (metro w p q) z)
    ↔ p+q ≤ 1+min p q*r := by
  constructor
  · intro H
    obtain ⟨z,hv,hb⟩ := H _ (tight_band hr hr1).1 (tight_band hr hr1).2
    exact tight_detailed hr hr1 hv hb
  · intro hs w hw he
    exact ⟨_,simultaneous_valid hw h hr.le hr1 he (le_min h.p0 h.q0) hs
      (min_le_left _ _) (min_le_right _ _),flat_detailed _ _⟩

end Alloy
