module

public import Lehmann.Extremal

/-! An unambiguous bracket and its exact interval of guaranteed phases. -/

@[expose] public section

noncomputable section
namespace Lehmann

variable {A B w t L R g m h u v : ℝ} {n : ℕ}

variable {s : Spectrum A B w n}

def clearCell (s : Spectrum A B w n) (u v : ℝ) : Prop :=
  ∀ t, -u ≤ t → t ≤ v → 0 < Q s t

def captures (s : Spectrum A B w n) (h u : ℝ) : Prop :=
  0 < u ∧ u < h ∧ clearCell s u (h-u)

def startAt (h R : ℝ) := max 0 (h-R)
def endAt (h L : ℝ) := min h L
def lengthOf (h L R : ℝ) := max 0 (endAt h L - startAt h R)

theorem clear_of_bounds (e : Spans s L R) (hl : u < L) (hr : v < R) :
    clearCell s u v := by
  intro x a b
  exact Q_protected e (by linarith) (by linarith)

theorem residual_signs (c : clearCell s u v) (hu : 0 < u) (hv : 0 < v) :
    0 < residual s (-u) ∧ residual s v < 0 := by
  exact ⟨div_pos (by simpa using hu) (c _ le_rfl (by linarith)),
    div_neg_of_neg_of_pos (by linarith) (c _ (by linarith) le_rfl)⟩

theorem unique_zero (c : clearCell s u v) (hl : -u ≤ t) (hr : t ≤ v) :
    residual s t = 0 ↔ t = 0 := by
  simp [residual, (c t hl hr).ne']

theorem clear_restrict (c : clearCell s u v) {x z : ℝ} (hl : x ≤ u) (hr : z ≤ v) :
    clearCell s x z := by
  intro d a b
  exact c d (le_trans (neg_le_neg hl) a) (le_trans b hr)

theorem edge_clear (e : Spans s L R) (f : atEnds s) (hu : 0 < u) (hv : 0 < v)
    (hl : u < A) (hr : v < B) : clearCell s u v ↔ u < L ∧ v < R := by
  refine ⟨fun c => ?_, fun h => clear_of_bounds e h.1 h.2⟩
  constructor
  · have h : inGap A B (-u) := ⟨by linarith, by linarith [s.right]⟩
    have p := mul_pos (den_pos h) (c _ le_rfl (by linarith))
    rw [edge_identity s f h, factor e] at p
    linarith [pos_of_mul_pos_left p (by linarith [e.r])]
  · have h : inGap A B v := ⟨by linarith [s.left], hr⟩
    have p := mul_pos (den_pos h) (c _ (by linarith) le_rfl)
    rw [edge_identity s f h, factor e] at p
    linarith [pos_of_mul_pos_right p (by linarith [e.l])]

theorem phase_iff : startAt h R < u ∧ u < endAt h L ↔
    0 < u ∧ u < h ∧ u < L ∧ h-u < R := by
  rw [startAt, endAt, max_lt_iff, lt_min_iff]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨a,c,d,by linarith⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨a,by linarith⟩,b,c⟩

theorem phase_sufficient (e : Spans s L R) (c : startAt h R < u ∧ u < endAt h L) :
    captures s h u := by
  obtain ⟨a,b,l,r⟩ := phase_iff.mp c
  exact ⟨a,b,clear_of_bounds e l r⟩

theorem exact_phases (e : Spans s L R) (f : atEnds s) (ha : h ≤ A) (hb : h ≤ B) :
    captures s h u ↔ startAt h R < u ∧ u < endAt h L := by
  refine ⟨?_,phase_sufficient e⟩
  rintro ⟨a,b,c⟩
  have z := (edge_clear e f a (by linarith : 0 < h-u) (by linarith) (by linarith)).mp c
  exact phase_iff.mpr ⟨a,b,z⟩

theorem uniform_step (s : Spectrum A B w n) (hu : 0 < u) (hh : u < h)
    (hA : h ≤ w*A) (hB : h ≤ w*B) : captures s h u := by
  obtain ⟨L,R,e⟩ := spans_exist s
  exact ⟨hu,hh,clear_of_bounds e (by linarith [left_guard e]) (by linarith [right_guard e])⟩

end Lehmann
