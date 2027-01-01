module

public import Lehmann.Width

/-! Every branch of the minimum is attained by a finite causal spectrum. -/

@[expose] public section

noncomputable section
namespace Lehmann

variable {A B w t L R g m h u v : ℝ} {n : ℕ}

def attained (A B w h : ℝ) : Prop :=
  ∃ (s : Spectrum A B w 2) (L R : ℝ), atEnds s ∧ Spans s L R ∧
    lengthOf h L R = worst A B w h ∧
    ∀ u, captures s h u ↔ startAt h R < u ∧ u < endAt h L

theorem attain_if {s : Spectrum A B w 2} (f : atEnds s) (e : Spans s L R)
    (ha : h ≤ A) (hb : h ≤ B) (hs : lengthOf h L R ≤ worst A B w h) :
    attained A B w h :=
  ⟨s,L,R,f,e,le_antisymm hs (width_lower e h),fun _ => exact_phases e f ha hb⟩

theorem left_example (hA : 0 < A) (hB : 0 < B) (hw : 0 < w) (hw1 : w ≤ 1) :
    ∃ s : Spectrum A B w 2, atEnds s ∧ Spans s (w*A) B :=
  realize hA hB hw (mul_pos hw hA) hB (by nlinarith) le_rfl rfl

theorem right_example (hA : 0 < A) (hB : 0 < B) (hw : 0 < w) (hw1 : w ≤ 1) :
    ∃ s : Spectrum A B w 2, atEnds s ∧ Spans s A (w*B) :=
  realize hA hB hw hA (mul_pos hw hB) le_rfl (by nlinarith) (by ring)

theorem sharp_width (h0 : 0 < h) (ha : h ≤ A) (hb : h ≤ B)
    (hw : 0 < w) (hw1 : w ≤ 1) : attained A B w h := by
  have hA := h0.trans_le ha
  have hB := h0.trans_le hb
  obtain ⟨s,f,e⟩ := left_example hA hB hw hw1
  obtain ⟨p,k,r⟩ := right_example hA hB hw hw1
  have l := width_upper h0.le e.l.le e.r.le
  have t := width_upper h0.le r.l.le r.r.le
  have low : min h (min (w*A) (min (w*B) (2*radius A B w-h))) ≤ worst A B w h := le_max_right _ _
  rcases min_choice h (min (w*A) (min (w*B) (2*radius A B w-h))) with a|a
  · rw [a] at low
    exact attain_if f e ha hb (l.1.trans low)
  rw [a] at low
  rcases min_choice (w*A) (min (w*B) (2*radius A B w-h)) with b|b
  · rw [b] at low
    exact attain_if f e ha hb (l.2.1.trans low)
  rw [b] at low
  rcases min_choice (w*B) (2*radius A B w-h) with c|c
  · rw [c] at low
    exact attain_if k r ha hb (t.2.2.trans low)
  rw [c] at low
  by_cases gh : radius A B w ≤ h
  · obtain ⟨hg,hp⟩ := radius_spec hA hB hw
    obtain ⟨q,j,v⟩ := realize hA hB hw hg hg (gh.trans ha) (gh.trans hb) hp
    apply attain_if j v ha hb
    rw [balanced_width gh]
    exact max_le (le_max_left _ _) low
  · exact attain_if f e ha hb (l.1.trans ((by linarith : h ≤ 2*radius A B w-h).trans low))

theorem all_phases_iff (h0 : 0 < h) (ha : h ≤ A) (hb : h ≤ B)
    (hw : 0 < w) (hw1 : w ≤ 1) :
    (∀ (n : ℕ) (s : Spectrum A B w n) (u : ℝ), 0 < u → u < h → captures s h u) ↔
      h ≤ w*A ∧ h ≤ w*B := by
  refine ⟨fun all => ?_, fun z _ s _ hu hh => uniform_step s hu hh z.1 z.2⟩
  have hA := h0.trans_le ha
  have hB := h0.trans_le hb
  constructor
  · by_contra! hbad
    obtain ⟨s,f,e⟩ := left_example hA hB hw hw1
    have z := (exact_phases e f ha hb).mp (all 2 s (w*A) e.l hbad)
    exact lt_irrefl _ (phase_iff.mp z).2.2.1
  · by_contra! hbad
    obtain ⟨s,f,e⟩ := right_example hA hB hw hw1
    have z := (exact_phases e f ha hb).mp (all 2 s (h-w*B) (by linarith) (by linarith [e.r]))
    linarith [(phase_iff.mp z).2.2.2]

end Lehmann
