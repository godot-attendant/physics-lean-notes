module

public import Impulse.Boundary

/-! The unstable realization can use both prescribed endpoint gains exactly. -/

@[expose] public section

noncomputable section
namespace Impulse.Principal

open Orbit Resistance Contrast

def Uses (n r a t : ℝ) (X Y : ℕ → Plane) :=
  Moves (fun _ => n) X Y ∧
    ∃ f : ℕ → Plane → Plane, (∀ k, Spectrum a t (f k)) ∧
    ∀ k, Y (k+1) = f k (sample r (X k) (Y k))

theorem root (A B C : ℝ) (hA : 0 < A) (hC : C < 0) :
    ∃ t, 0 < t ∧ A*t^2+B*t+C = 0 := by
  let D := B^2 - 4*A*C
  have hs : B^2 < D := by
    unfold D
    nlinarith [mul_neg_of_pos_of_neg hA hC]
  have hd : 0 < D := (sq_nonneg B).trans_lt hs
  have hu := Real.sq_sqrt hd.le
  have hv := Real.sqrt_nonneg D
  have hp : B < Real.sqrt D := by
    by_contra! hb
    nlinarith
  refine ⟨(Real.sqrt D-B)/(2*A),div_pos (sub_pos.mpr hp) (by positivity),?_⟩
  have hx : (Real.sqrt D)^2 = B^2 - 4*A*C := hu
  field_simp
  nlinarith only [hx]

theorem equality {n r a b c : ℝ} (ha : b^2 < a^2) (h : cost n r a c 1 < b^2*gap c 1) :
    ∃ R, 1 < R ∧ cost n r a c R = b^2*(gap c R*R) := by
  let F := fun R => cost n r a c R - b^2*(gap c R*R)
  have hn : F 1 < 0 := by unfold F; rw [mul_one];exact sub_neg.mpr h
  obtain ⟨t,ht,hh⟩ := root (a^2-b^2) (F 2-F 1-(a^2-b^2)) (F 1) (sub_pos.mpr ha) hn
  refine ⟨1+t,by linarith,?_⟩
  apply sub_eq_zero.mp
  change F (1+t) = 0
  calc
    _ = (a^2-b^2)*t^2+(F 2-F 1-(a^2-b^2))*t+F 1 := by
      unfold F cost work signal gap
      ring
    _ = 0 := hh

theorem realize_path {n r a b c R : ℝ}
    (hR : 0 < R) (hc : c^2 ≤ R) (hg : 0 < gap c R)
    (ha : b^2 < a^2)
    (he : cost n r a c R = b^2 * (gap c R*R)) :
    ∃ X Y, Uses n r a (b^2) X Y ∧ ∀ k, Q (X k) = n^2*R*R^k := by
  let s := Real.sqrt (R-c^2)
  have hs : c^2+s^2=R := by
    unfold s
    rw [Real.sq_sqrt (sub_nonneg.mpr hc)]
    ring
  have hv (k : ℕ) : ∃ f, Spectrum a (b^2) f ∧
      f (sample r (x n c s k) (y c s k)) = y c s (k+1) := by
    apply realize ha
    · rw [y_norm hs]
      exact mul_pos hg (pow_pos hR _)
    rw [error n r a hs, he, y_norm hs, pow_succ]
    ring
  choose f hf hd using hv
  exact ⟨x n c s, y c s, ⟨dynamics n c s, f,hf, fun k => (hd k).symm⟩,x_norm n hs⟩

variable {n r a b w : ℝ}

theorem neutral (h : Active n r a w) (ha : b^2 < a^2) (he : radiusSq n r a w = b^2) :
    ∃ X Y, Uses n r a (b^2) X Y ∧ ∀ k, Q (X k) = n^2 := by
  obtain ⟨c,hc,hg,hi⟩ := minimizer h
  obtain ⟨X,Y,hm,hx⟩ := realize_path (n := n) (r := r) zero_lt_one hc hg ha
    (by rw [hi,he,mul_one])
  exact ⟨X,Y,hm,fun k => by simp [hx]⟩

theorem unstable (h : Active n r a w) (ha : b^2 < a^2) (he : radiusSq n r a w < b^2) :
    ∃ R, 1 < R ∧ ∃ X Y, Uses n r a (b^2) X Y ∧
      ∀ k, Q (X k) = n^2*R*R^k := by
  obtain ⟨c,hc,hg,hi⟩ := minimizer h
  obtain ⟨R,hR,hr⟩ := equality ha (hi.trans_lt (mul_lt_mul_of_pos_right he hg))
  have hv : 0 < gap c R := by unfold gap at hg ⊢; linarith only [hg,hR]
  exact ⟨R,hR,realize_path (zero_lt_one.trans hR) (hc.trans hR.le) hv ha hr⟩

end Impulse.Principal
