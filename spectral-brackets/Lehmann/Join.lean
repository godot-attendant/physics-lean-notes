module

public import Lehmann.Basic

/-! Coarse cells, the skip criterion and exact coverage after clipping. -/

@[expose] public section

noncomputable section
namespace Lehmann

variable {A B w t L R g m h u v : ℝ} {n : ℕ}

def skipped (a b r : ℝ) := |(a+b)/2| < r

def keptOutside (a b r cap x : ℝ) : Prop :=
  x ≤ cap ∧ a ≤ x ∧ x ≤ b ∧ r < |x|

def clipped (a b r cap x : ℝ) : Prop :=
  if a < -r then a ≤ x ∧ x ≤ min (min b cap) (-r) ∧ x < -r
  else if r < min b cap then max a r ≤ x ∧ x ≤ min b cap ∧ r < x
  else False

theorem clip_iff {a b r cap x : ℝ} (length : b-a ≤ 2*r) :
    clipped a b r cap x ↔ keptOutside a b r cap x := by
  unfold clipped keptOutside
  rw [lt_abs]
  split_ifs with h k
  · simp only [le_min_iff]
    constructor
    · rintro ⟨l,⟨⟨u,c⟩,_⟩,z⟩
      exact ⟨c,l,u,Or.inr (by linarith)⟩
    · rintro ⟨c,l,u,q|q⟩
      · linarith
      exact ⟨l,⟨⟨u,c⟩,by linarith⟩,by linarith⟩
  · simp only [max_le_iff,le_min_iff]
    constructor
    · rintro ⟨⟨l,_⟩,⟨u,c⟩,z⟩
      exact ⟨c,l,u,Or.inl z⟩
    · rintro ⟨c,l,u,q|q⟩
      · exact ⟨⟨l,q.le⟩,⟨u,c⟩,q⟩
      · linarith
  · constructor
    · exact False.elim
    · rintro ⟨c,l,u,q|q⟩
      · exact k (lt_min (q.trans_le u) (q.trans_le c))
      · linarith

theorem skipped_distance {a b r x : ℝ} (k : skipped a b r) (hu : x ≤ b) (hl : a ≤ x) :
    |x|-r < (b-a)/2 := by
  obtain ⟨a₁,a₂⟩ := abs_lt.mp k
  rw [sub_lt_iff_lt_add]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem worst_skip {r h d : ℝ} (hh : h ≤ 2*r)
    (hd : 0 < d) (hz : d < h/2) :
    ∃ a b, b-a = h ∧ a < r ∧ r+d < b ∧ skipped a b r := by
  let e := (h/2-d)/2
  refine ⟨r-e-h/2,r-e+h/2,by ring,?_,?_,?_⟩
  · unfold e
    linarith
  · unfold e
    linarith
  · unfold skipped e
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem cap_excess {x h d : ℝ} {k : ℕ}
    (hl : (k:ℝ)*h ≤ d) (hu : d < ((k:ℝ)+1)*h)
    (hx : x ≤ ((k:ℝ)+1)*h) :
    x-d ≤ h ∧ d < ((k:ℝ)+1)*h := by
  exact ⟨by linarith,hu⟩

theorem endpoints_unique {a b r cap x : ℝ} (length : b-a ≤ 2*r)
    (h : clipped a b r cap x) : ¬ |x| ≤ r := by
  exact not_le.mpr ((clip_iff length).mp h).2.2.2

theorem clip_covers {a b r cap x : ℝ} (length : b-a ≤ 2*r)
    (lo : a ≤ x) (hi : x ≤ b) (top : x ≤ cap) :
    |x| ≤ r ∨ clipped a b r cap x := by
  rcases le_or_gt |x| r with h|h
  · exact Or.inl h
  · exact Or.inr ((clip_iff length).mpr ⟨top,lo,hi,h⟩)

end Lehmann
