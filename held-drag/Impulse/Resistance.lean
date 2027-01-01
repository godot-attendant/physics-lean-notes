module

public import Impulse.Basic

/-! Realization by symmetric positive definite planar resistances.
The two coefficients parametrize a traceless symmetric reflection times a scale. -/

@[expose] public section

noncomputable section
namespace Impulse

theorem Band.passive {m : ℕ} {s d : V m} {a b : ℝ} (h : Band a b s d) (hb : 0 ≤ b) :
    Passive (a-b) s d := by
  rcases hb.eq_or_lt with hz | hp
  · subst b
    have he := (norm_zero _).mp (le_antisymm (by simpa only [Band, zero_pow (by decide : 2 ≠ 0),
      zero_mul] using h) (norm_nonneg (s-a • d)))
    rw [sub_eq_zero.mp he]
    simp [Passive, dot_scaleL, Q]
  have hl := norm_nonneg (s-(a-b) • d)
  unfold Band at h
  simp only [norm_sub, dot_scaleR, norm_scale] at h hl
  apply le_of_mul_le_mul_left _ hp
  linarith only [hl,h]

namespace Resistance

abbrev Plane := V 2

def reflect (u v : ℝ) (x : Plane) : Plane :=
  ![u*x 0 + v*x 1, v*x 0 - u*x 1]

def drag (a u v : ℝ) (x : Plane) : Plane :=
  (a^2-(u^2+v^2))⁻¹ • (a • x - reflect u v x)

def Spectrum (a t : ℝ) (f : Plane → Plane) :=
  ∃ u v, u^2 + v^2 = t ∧ f = drag a u v

theorem dot2 (x y : Plane) : dot x y = x 0*y 0 + x 1*y 1 := by
  simp [dot, Fin.sum_univ_two]

theorem q2 (x : Plane) : Q x = x 0^2 + x 1^2 := by
  rw [Q,dot2]
  ring

theorem reflection_norm (u v : ℝ) (x : Plane) :
    Q (reflect u v x) = (u^2 + v^2)*Q x := by
  simp [q2, reflect]
  ring

theorem symmetric (a u v : ℝ) (x y : Plane) :
    dot (drag a u v x) y = dot x (drag a u v y) := by
  simp [dot2, drag, reflect]
  ring

theorem linear (a u v c : ℝ) (x y : Plane) :
    drag a u v (x + c • y) = drag a u v x + c • drag a u v y := by
  funext i
  fin_cases i <;> simp [drag, reflect] <;> ring

theorem left_inverse (a u v : ℝ) (h : u^2+v^2 < a^2) (x : Plane) :
    drag a u v (a • x + reflect u v x) = x := by
  have hne := (sub_pos.mpr h).ne'
  funext i
  fin_cases i <;> simp [drag, reflect] <;> field_simp <;> ring

theorem right_inverse (a u v : ℝ) (h : u^2+v^2 < a^2) (x : Plane) :
    x - a • drag a u v x = reflect u v (drag a u v x) := by
  have hne := (sub_pos.mpr h).ne'
  funext i
  fin_cases i <;> simp [drag, reflect] <;> field_simp <;> ring

theorem realizes_reflection (x w : Plane) (hx : 0 < Q x) :
    ∃ u v, reflect u v x = w := by
  refine ⟨(x 0*w 0 - x 1*w 1)/Q x, (x 1*w 0 + x 0*w 1)/Q x, ?_⟩
  rw [q2] at hx
  funext i
  fin_cases i <;> simp [reflect, q2] <;> field_simp <;> ring

theorem realize {a t : ℝ} {s d : Plane} (ht : t < a^2) (hd : 0 < Q d)
    (h : Q (s-a • d) = t*Q d) :
    ∃ f, Spectrum a t f ∧ f s = d := by
  obtain ⟨u,v,hw⟩ := realizes_reflection d (s-a • d) hd
  rw [←hw, reflection_norm] at h
  have he := mul_right_cancel₀ hd.ne' h
  refine ⟨drag a u v, ⟨u,v,he,rfl⟩, ?_⟩
  have hs : a • d + reflect u v d = s := by rw [hw, add_sub_cancel]
  exact hs ▸ left_inverse a u v (he.trans_lt ht) d

theorem sector {a b t : ℝ} {f : Plane → Plane} (hs : Spectrum a t f)
    (ht : t ≤ b^2) (ha : b^2 < a^2) (z : Plane) : Band a b z (f z) := by
  obtain ⟨u,v,hu,rfl⟩ := hs
  unfold Band
  rw [right_inverse a u v (hu.trans_lt (ht.trans_lt ha)),reflection_norm,hu]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

theorem positive {a b t : ℝ} {f : Plane → Plane} (hs : Spectrum a t f)
    (ht : t ≤ b^2) (hb : 0 ≤ b) (ha : b < a) {z : Plane} (hz : z ≠ 0) :
    0 < dot z (f z) := by
  have h := sector hs ht (by nlinarith) z
  have hd : 0 < Q (f z) := by
    by_contra! hh
    have he := (norm_zero _).mp (le_antisymm hh (norm_nonneg _))
    unfold Band at h
    rw [he, smul_zero, sub_zero, (norm_zero _).mpr rfl, mul_zero] at h
    exact hz ((norm_zero _).mp (le_antisymm h (norm_nonneg _)))
  exact (mul_pos (sub_pos.mpr ha) hd).trans_le (h.passive hb)

end Resistance
end Impulse
