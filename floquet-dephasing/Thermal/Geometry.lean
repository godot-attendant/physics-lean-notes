module

public import Thermal.Basic

/-!
Translate the least diagonal value to zero and let L be the largest.
Remove one labelled copy of each endpoint. The remaining values lie in
[a,b] and attain the two bounds. Repetitions are allowed.
-/

@[expose] public section

noncomputable section
namespace Thermal.Star

structure Frame where
  L : ℝ
  a : ℝ
  b : ℝ
  ha : 0 ≤ a
  hab : a ≤ b
  hb : b ≤ L

namespace Frame

variable (f : Frame)

theorem b_nonneg : 0 ≤ f.b := f.ha.trans f.hab
theorem length_nonneg : 0 ≤ f.L := f.b_nonneg.trans f.hb
theorem a_le : f.a ≤ f.L := f.hab.trans f.hb

def tri := (f.L^2 - f.a^2 - (f.L-f.b)^2) / 3
def quad := f.b * (f.L - f.a) / 2
def tiltL := 2 * (f.L * (f.L-f.a) - (f.L-f.b)^2) / 5
def tiltR := 2 * (f.L * f.b - f.a^2) / 5

def optimum : ℝ := max (max f.tri f.quad) (max f.tiltL f.tiltR)

theorem optimum_le_iff (e : ℝ) :
    f.optimum ≤ e ↔ (f.tri ≤ e ∧ f.quad ≤ e) ∧ (f.tiltL ≤ e ∧ f.tiltR ≤ e) := by
  simp only [optimum, max_le_iff]

theorem optimum_nonneg : 0 ≤ f.optimum := by
  have h := ((f.optimum_le_iff f.optimum).mp le_rfl).1.2
  exact le_trans (div_nonneg (mul_nonneg f.b_nonneg (sub_nonneg.mpr f.a_le))
    (by norm_num : (0:ℝ) ≤ 2)) h

theorem optimum_upper : f.optimum ≤ f.L^2 := by
  have h₀ := sq_nonneg f.L
  have h₁ := sq_nonneg f.a
  have h₂ := sq_nonneg (f.L-f.b)
  have h₃ := mul_nonneg f.length_nonneg f.ha
  have h₄ := mul_nonneg f.length_nonneg (sub_nonneg.mpr f.hb)
  have h₅ := mul_nonneg f.b_nonneg f.ha
  rw [optimum_le_iff]
  unfold tri quad tiltL tiltR
  constructor <;> constructor <;> linarith

/-- The zero-error cases have at most one exceptional labelled value. -/
theorem optimum_zero_iff : f.optimum = 0 ↔ f.b = 0 ∨ f.a = f.L := by
  constructor
  · intro h
    have hq := ((f.optimum_le_iff 0).mp h.le).1.2
    unfold quad at hq
    have hh : f.b * (f.L-f.a) = 0 := by
      apply le_antisymm (by linarith)
      exact mul_nonneg f.b_nonneg (sub_nonneg.mpr f.a_le)
    rw [mul_eq_zero, sub_eq_zero] at hh
    exact hh.imp_right Eq.symm
  · intro h
    apply le_antisymm _ f.optimum_nonneg
    rw [optimum_le_iff]
    unfold tri quad tiltL tiltR
    rcases h with h | h
    · have ha : f.a = 0 := le_antisymm (by linarith [f.hab]) f.ha
      rw [ha,h]
      constructor <;> constructor <;> linarith
    · have hb : f.b = f.L := le_antisymm f.hb (by linarith [f.hab])
      rw [h,hb]
      constructor <;> constructor <;> linarith

end Frame

structure Interior (ι : Type*) (f : Frame) where
  x : ι → ℝ
  first : ι
  last : ι
  left : x first = f.a
  right : x last = f.b
  inside : ∀ i, f.a ≤ x i ∧ x i ≤ f.b

/-- Labelled independent dephasing strengths at the endpoints and in between. -/
structure Rates (ι : Type*) where
  u : ℝ
  v : ℝ
  p : ι → ℝ

def within (e value target : ℝ) := |value-target| ≤ e

theorem within_iff (e value target : ℝ) :
    within e value target ↔ target-e ≤ value ∧ value ≤ target+e := by
  rw [within, abs_le]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

structure Fits {ι : Type*} {f : Frame} (z : Interior ι f) (r : Rates ι) (e : ℝ) : Prop where
  u0 : 0 ≤ r.u
  v0 : 0 ≤ r.v
  p0 : ∀ i, 0 ≤ r.p i
  outer : within e (r.u+r.v) (f.L^2)
  left : ∀ i, within e (r.u+r.p i) ((z.x i)^2)
  right : ∀ i, within e (r.v+r.p i) ((f.L-z.x i)^2)
  inner : ∀ i j, i ≠ j → within e (r.p i+r.p j) ((z.x i-z.x j)^2)

theorem necessary {ι : Type*} {f : Frame} (z : Interior ι f) (r : Rates ι) (e : ℝ)
    (h : Fits z r e) : f.optimum ≤ e := by
  have ho := ((within_iff _ _ _).mp h.outer).1
  have ha := (within_iff _ _ _).mp (h.left z.first)
  have hb := (within_iff _ _ _).mp (h.right z.last)
  have hc := (within_iff _ _ _).mp (h.right z.first)
  have hd := (within_iff _ _ _).mp (h.left z.last)
  rw [z.left] at ha hc
  rw [z.right] at hb hd
  have ht : f.tri ≤ e := by
    unfold Frame.tri
    linarith only [ho,ha.2,hb.2,h.p0 z.first,h.p0 z.last]
  rw [Frame.optimum_le_iff]
  refine ⟨⟨ht,?_⟩,?_,?_⟩
  · unfold Frame.quad
    by_cases hij : z.first = z.last
    · have hab : f.a = f.b := z.left.symm.trans ((congrArg z.x hij).trans z.right)
      unfold Frame.tri at ht
      rw [hab] at ht ⊢
      linarith only [ht, mul_nonneg f.b_nonneg (sub_nonneg.mpr f.hb)]
    · have hi := ((within_iff _ _ _).mp (h.inner _ _ hij)).1
      rw [z.left,z.right] at hi
      linarith only [ho,ha.2,hb.2,hi]
  · unfold Frame.tiltL
    linarith only [ho,hc.1,ha.2,hb.2,h.p0 z.last]
  · unfold Frame.tiltR
    linarith only [ho,hd.1,hb.2,ha.2,h.p0 z.first]

end Thermal.Star
