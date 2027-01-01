module

public import Alloy.Rules
public import Alloy.Rectangle

/-! Alternating squares in a geometric array. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

open Finset Filter Topology
variable {F : LocalRule} {w : Four}

def low (a r : ℝ) (i : ℕ) := a*r^i
def high (a r : ℝ) (n i : ℕ) := a*r^n/r^i

theorem high_step (a : ℝ) (hr : 0 < r) (n i : ℕ) :
    high a r (n+1) (i+1) = high a r n i := by
  simp only [high,pow_succ]
  field_simp

def layer (w : Four) (r : ℝ) (n i j : ℕ) : Four :=
  ⟨low w.a r i, low w.b r j, high w.c r n j, high w.d r n i⟩
def cross (w : Four) (r : ℝ) (n i j : ℕ) : Four :=
  ⟨low w.a r i, low w.b r j, high w.c r (n+1) j, high w.d r n i⟩
def stream (F : LocalRule) (w : Four) (r : ℝ) (n i j : ℕ) := F.apply (layer w r n i j)

theorem layer_zero (w : Four) (r : ℝ) : layer w r 0 0 0 = w := by
  simp [layer,low,high]

theorem layer_control (hp : p ≤ 1) (hq : q ≤ 1) (hu : Universal F p q k r)
    (hw : w.Pos) (he : w.a*w.d=k*w.b*w.c) (hr : 0 < r) (n i j : ℕ) :
    Control (layer w r n i j) (stream F w r n i j) := by
  have pos : (layer w r n i j).Pos := by
    obtain ⟨ha,hb,hc,hd⟩ := hw
    simp only [layer,Four.Pos,low,high]
    exact ⟨by positivity,by positivity,by positivity,by positivity⟩
  have rat : (layer w r n i j).a*(layer w r n i j).d =
      k*(layer w r n i j).b*(layer w r n i j).c := by
    simp only [layer,low,high]
    field_simp
    linear_combination he
  have e := hu _ pos (.inl rat)
  exact control pos hp hq e.1 e.2

theorem cross_control (hp : p ≤ 1) (hq : q ≤ 1) (hu : Universal F p q k r)
    (hw : w.Pos) (he : w.a*w.d=k*w.b*w.c) (hr : 0 < r) (n i j : ℕ) :
    Control (cross w r n i j) (F.apply (cross w r n i j)) := by
  have pos : (cross w r n i j).Pos := by
    obtain ⟨ha,hb,hc,hd⟩ := hw
    simp only [cross,Four.Pos,low,high]
    exact ⟨by positivity,by positivity,by positivity,by positivity⟩
  have rat : r*(cross w r n i j).a*(cross w r n i j).d =
      k*(cross w r n i j).b*(cross w r n i j).c := by
    simp only [cross,low,high,pow_succ]
    field_simp
    linear_combination he
  have e := hu _ pos (.inr rat)
  exact control pos hp hq e.1 e.2

theorem bridge (hp : p ≤ 1) (hq : q ≤ 1) (hu : Universal F p q k r)
    (hw : w.Pos) (he : w.a*w.d=k*w.b*w.c) (hr : 0 < r) (n i j : ℕ) :
    (stream F w r n i (j+1)).b + (stream F w r n i j).c =
    (stream F w r (n+1) i (j+1)).a + (stream F w r (n+1) (i+1) (j+1)).d := by
  have e := (cross_control hp hq hu hw he hr n i (j+1)).parity.symm
  simpa only [stream,layer,cross,LocalRule.apply, high_step _ hr] using e

theorem boundary (hp : p ≤ 1) (hq : q ≤ 1) (hu : Universal F p q k r)
    (hw : w.Pos) (he : w.a*w.d=k*w.b*w.c) (hr : 0 < r) (n i : ℕ) :
    (stream F w r n i 0).b ≤
    (stream F w r (n+1) i 0).a + (stream F w r (n+1) (i+1) 0).d := by
  have e := cross_control hp hq hu hw he hr n i 0
  have f := le_trans (le_add_of_nonneg_right e.nonneg.2.2.1) e.parity.symm.le
  simpa only [stream,layer,cross,LocalRule.apply,high_step _ hr] using f

theorem high_cap (hc : 0 < c) (hr : 0 < r) (hr1 : r ≤ 1)
    {N j : ℕ} (hj : j ≤ N) : high c r (2*N) j ≤ c*r^N := by
  unfold high
  rw [div_le_iff₀ (by positivity),mul_assoc,←pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1 (by omega)) hc.le

end Alloy
