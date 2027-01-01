module

public import Lehmann.Sharp
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Lebesgue length and probability for a uniform grid phase. -/

@[expose] public section

noncomputable section
namespace Lehmann

variable {A B w t L R g m h u v : ℝ} {n : ℕ}

open MeasureTheory Set

def phases (s : Spectrum A B w n) (h : ℝ) := {u : ℝ | captures s h u}
def chance (s : Spectrum A B w n) (h : ℝ) := volume.real (phases s h) / h

theorem phase_subset (s : Spectrum A B w n) (h : ℝ) : phases s h ⊆ Ioo 0 h :=
  fun _ x => ⟨x.1,x.2.1⟩

theorem phase_interval (s : Spectrum A B w n) (h : ℝ) : OrdConnected (phases s h) := by
  constructor
  intro a ha b hb u hu
  obtain ⟨a0,_,ca⟩ := (show captures s h a from ha)
  obtain ⟨_,bh,cb⟩ := (show captures s h b from hb)
  refine ⟨a0.trans_le hu.1,hu.2.trans_lt bh,?_⟩
  intro x l r
  rcases le_total x 0 with hx|hx
  · exact cb x (by linarith [hu.2]) (by linarith)
  · exact ca x (by linarith) (by linarith [hu.1])

theorem measurable_phases (s : Spectrum A B w n) (h : ℝ) : MeasurableSet (phases s h) :=
  (phase_interval s h).measurableSet

theorem phase_finite (s : Spectrum A B w n) (h : ℝ) : volume (phases s h) ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (measure_mono (phase_subset s h))
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

theorem chance_bounds (s : Spectrum A B w n) (hh : 0 < h) :
    0 ≤ chance s h ∧ chance s h ≤ 1 := by
  refine ⟨div_nonneg measureReal_nonneg hh.le, (div_le_iff₀ hh).mpr ?_⟩
  have q := measureReal_mono (μ := volume) (phase_subset s h) (by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  rw [Real.volume_real_Ioo_of_le hh.le, sub_zero] at q
  simpa using q

theorem minimax_lower (s : Spectrum A B w n) (hh : 0 < h) :
    worst A B w h / h ≤ chance s h := by
  obtain ⟨L,R,e⟩ := spans_exist s
  have p : Ioo (startAt h R) (endAt h L) ⊆ phases s h := fun _ x => phase_sufficient e x
  have q := measureReal_mono p (phase_finite s h)
  rw [Real.volume_real_Ioo,max_comm] at q
  exact div_le_div_of_nonneg_right ((width_lower e h).trans q) hh.le

theorem edge_probability {s : Spectrum A B w n} (e : Spans s L R) (f : atEnds s)
    (ha : h ≤ A) (hb : h ≤ B) : chance s h = lengthOf h L R / h := by
  have p : phases s h = Ioo (startAt h R) (endAt h L) := by
    ext x
    exact exact_phases e f ha hb
  rw [chance,p,Real.volume_real_Ioo,max_comm,lengthOf]

theorem minimax_attained (hh : 0 < h) (ha : h ≤ A) (hb : h ≤ B) (hw : 0 < w)
    (hw1 : w ≤ 1) : ∃ s : Spectrum A B w 2, atEnds s ∧ chance s h = worst A B w h / h := by
  obtain ⟨s,L,R,f,e,z,_⟩ := sharp_width hh ha hb hw hw1
  exact ⟨s,f,(edge_probability e f ha hb).trans (by rw [z])⟩

end Lehmann
