module

public import Lehmann.Bias

/-! Attainment and the exact safety test for a strict cut on the weight. -/

@[expose] public section

noncomputable section
namespace Lehmann

variable {A B w t L R g m h u v : ℝ} {n : ℕ}

def single (ha : 0 < A) (hb : 0 < B) (hw : 0 < w) (hw1 : w ≤ 1)
    (x : ℝ) (lo : -1 ≤ A*x) (hi : B*x ≤ 1) : Spectrum A B w 1 where
  left := ha
  right := hb
  pos := hw
  a _ := 1-w
  wt _ := sub_nonneg.mpr hw1
  total := by simp
  y _ := x
  lo _ := lo
  hi _ := hi

theorem near_end_exists (ha : 0 < A) (hb : 0 < B) (hw : 0 < w) (hw1 : w ≤ 1)
    (hg : g = min A B) :
    ∃ s : Spectrum A B w 1, g*s.y 0 = -1 ∨ g*s.y 0 = 1 := by
  rcases le_total A B with h|h
  · rw [min_eq_left h] at hg
    have z : A*(-(1/A)) = -1 := by field_simp
    exact ⟨single ha hb hw hw1 (-(1/A)) z.ge (by linarith [show 0 < B*(1/A) by positivity]),
      Or.inl (by change g*(-(1/A)) = -1; rw [hg,z])⟩
  · rw [min_eq_right h] at hg
    have z : B*(1/B) = 1 := by field_simp
    exact ⟨single ha hb hw hw1 (1/B) (by linarith [show 0 < A*(1/B) by positivity]) z.le,
      Or.inr (by change g*(1/B) = 1; rw [hg,z])⟩

theorem single_extreme (s : Spectrum g g w 1) (e : g*s.y 0 = -1 ∨ g*s.y 0 = 1)
    (ht : 0 < t) (hx : t < w*g) : stencil s t = zFloor g w t := by
  have f : atEnds s := by intro i; fin_cases i; exact e
  have a : s.a 0 = 1-w := by simpa using s.total
  have b : tilt s = -((1-w)*g)*(g*s.y 0) := by
    simp [tilt, mu, a]
    ring
  rw [edge_stencil s f ht hx, ← extrema_cancel s.left (residual_weight s) ht hx, b]
  rcases e with z|z <;> rw [z] <;> ring

theorem attain_bias (ha : 0 < A) (hb : 0 < B) (hw : 0 < w) (hw1 : w ≤ 1)
    (ht : 0 < t) (hx : t < w*min A B) :
    ∃ s : Spectrum A B w 1, s.y 0 ≠ 0 ∧ stencil s t = zFloor (min A B) w t := by
  obtain ⟨s,e⟩ := near_end_exists ha hb hw hw1 (g := min A B) rfl
  refine ⟨s,?_,single_extreme (narrow s (lt_min ha hb) (min_le_left _ _) (min_le_right _ _)) e ht hx⟩
  intro z
  simp [z] at e

theorem cutoff_iff (hg : 0 < g) (hw1 : w ≤ 1) (ht : 0 < t) (hx : t < w*g) (u : ℝ) :
    u < zFloor g w t ↔ (1-u)*t^2 < w*(w-u)*g^2 := by
  rw [zFloor,lt_div_iff₀ (scale_bound hg hw1 ht hx).2.1]
  constructor <;> intro z <;> linarith

theorem cutoff_all (ha : 0 < A) (hb : 0 < B) (hw : 0 < w) (hw1 : w ≤ 1)
    (ht : 0 < t) (hx : t < w*min A B) (u : ℝ) :
    (∀ (n : ℕ) (s : Spectrum A B w n), u < stencil s t) ↔
      (1-u)*t^2 < w*(w-u)*(min A B)^2 := by
  rw [← cutoff_iff (lt_min ha hb) hw1 ht hx u]
  constructor
  · intro all
    obtain ⟨s,_,z⟩ := attain_bias ha hb hw hw1 ht hx
    exact (all 1 s).trans_eq z
  · intro l n s
    exact l.trans_le (bias_bounds s ht (lt_min ha hb) (min_le_left _ _) (min_le_right _ _) hx).1

theorem gap_error (hg : 0 < g) (hw1 : w ≤ 1) (ht : 0 < t) (hx : t < w*g) :
    w-zFloor g w t = (1-w)*t^2/(w*g^2-t^2) := by
  have hm := (scale_bound hg hw1 ht hx).2.1
  unfold zFloor
  field_simp
  ring

end Lehmann
