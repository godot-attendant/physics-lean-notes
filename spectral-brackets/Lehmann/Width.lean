module

public import Lehmann.Bracket

/-! The sharp universal width of the protected set of phases. -/

@[expose] public section

noncomputable section
namespace Lehmann

variable {A B w t L R g m h u v : ℝ} {n : ℕ}

def radius (A B w : ℝ) : ℝ := Real.sqrt (w*A*B)
def worst (A B w h : ℝ) : ℝ :=
  max 0 (min h (min (w*A) (min (w*B) (2*radius A B w-h))))

theorem length_eq (h L R : ℝ) :
    lengthOf h L R = max 0 (min h (min L (min R (L+R-h)))) := by
  have aux : endAt h L-startAt h R = min h (min L (min R (L+R-h))) := by
    unfold endAt startAt
    apply le_antisymm
    · have a := min_le_left h L
      have b := min_le_right h L
      have c := le_max_left (0:ℝ) (h-R)
      have d := le_max_right (0:ℝ) (h-R)
      exact le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith)))
    · let x := min h (min L (min R (L+R-h)))
      have he : x ≤ min h (min L (min R (L+R-h))) := le_rfl
      obtain ⟨a,b,c,d⟩ := (show x ≤ h ∧ x ≤ L ∧ x ≤ R ∧ x ≤ L+R-h by
        simpa only [le_min_iff] using he)
      apply le_sub_iff_add_le.mpr
      apply le_min
      · apply le_sub_iff_add_le'.mp
        exact max_le (by linarith) (by linarith)
      · apply le_sub_iff_add_le'.mp
        exact max_le (by linarith) (by linarith)
  rw [lengthOf, aux]

theorem radius_spec (hA : 0 < A) (hB : 0 < B) (hw : 0 < w) :
    0 < radius A B w ∧ radius A B w * radius A B w = w*A*B := by
  unfold radius
  exact ⟨by positivity, Real.mul_self_sqrt (by positivity)⟩

theorem spread_sum {s : Spectrum A B w n} (e : Spans s L R) :
    2*radius A B w ≤ L+R := by
  have p := (radius_spec s.left s.right s.pos).2
  have q : (2*radius A B w)^2 ≤ (L+R)^2 := by
    linarith only [sq_nonneg (L-R),e.prod,p]
  nlinarith only [q,e.l,e.r, add_pos e.l e.r]

theorem width_lower {s : Spectrum A B w n} (e : Spans s L R) (h : ℝ) :
    worst A B w h ≤ lengthOf h L R := by
  rw [worst, length_eq]
  exact max_le_max le_rfl (min_le_min le_rfl (min_le_min (left_guard e)
    (min_le_min (right_guard e) (sub_le_sub_right (spread_sum e) h))))

theorem width_upper (h0 : 0 ≤ h) (hl : 0 ≤ L) (hr : 0 ≤ R) :
    lengthOf h L R ≤ h ∧ lengthOf h L R ≤ L ∧ lengthOf h L R ≤ R := by
  rw [length_eq]
  exact ⟨max_le h0 (min_le_left _ _), max_le hl ((min_le_right _ _).trans (min_le_left _ _)),
    max_le hr ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩

theorem balanced_width (gh : g ≤ h) :
    lengthOf h g g = max 0 (2*g-h) := by
  rw [length_eq]
  simp only [← two_mul, min_eq_right (show 2*g-h ≤ g by linarith),
    min_eq_right (show 2*g-h ≤ h by linarith)]

end Lehmann
