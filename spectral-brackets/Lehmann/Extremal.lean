module

public import Lehmann.Spans

/-! A two-satellite law attaining the entire lower envelope. -/

@[expose] public section

noncomputable section
namespace Lehmann

variable {A B w t L R g m h u v : ℝ} {n : ℕ}

def edge (hA : 0 < A) (hB : 0 < B) (hw : 0 < w) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hm : u+v = 1-w) : Spectrum A B w 2 where
  a := ![u, v]
  y := ![-(1/A), 1/B]
  left := hA
  right := hB
  pos := hw
  wt i := by fin_cases i <;> simp [hu,hv]
  total := by simpa [Fin.sum_univ_two] using hm
  lo i := by
    fin_cases i
    · simp [hA.ne']
    · change -1 ≤ A*(1/B)
      linarith [show 0 < A*(1/B) by positivity]
  hi i := by
    fin_cases i
    · change B*(-(1/A)) ≤ 1
      linarith [show 0 < B*(1/A) by positivity]
    · simp [hB.ne']

def atEnds (s : Spectrum A B w n) : Prop := ∀ i, A*s.y i = -1 ∨ B*s.y i = 1

theorem ends_finite {s : Spectrum A B w n} (e : atEnds s) (i : Fin n) : s.y i ≠ 0 := by
  intro h
  have hi := e i
  simp [h] at hi

theorem realize (hA : 0 < A) (hB : 0 < B) (hw : 0 < w) (hl : 0 < L)
    (hr : 0 < R) (ul : L ≤ A) (ur : R ≤ B) (pr : L*R = w*A*B) :
    ∃ s : Spectrum A B w 2, atEnds s ∧ Spans s L R := by
  let x := (A-L)*(A+R)/(A*(A+B))
  let y := (B-R)*(B+L)/(B*(A+B))
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (sub_nonneg.mpr ul) (by positivity)) (by positivity)
  have hy : 0 ≤ y := div_nonneg (mul_nonneg (sub_nonneg.mpr ur) (by positivity)) (by positivity)
  have hm : x+y = 1-w := by
    unfold x y
    field_simp
    linear_combination -(A+B)*pr
  let s := edge hA hB hw hx hy hm
  refine ⟨s, ?_, ⟨hl,hr,pr,?_⟩⟩
  · intro i
    fin_cases i <;> simp [s, edge, hA.ne', hB.ne']
  · have hh : R-L = w*(B-A)+B*x-A*y := by
      unfold x y
      field_simp
      linear_combination (B-A)*(A+B)*pr
    rw [hh, tilt, mu, Fin.sum_univ_two]
    simp [edge, s]
    field_simp
    ring

theorem same_moment (s : Spectrum A B w n) :
    ∃ p : Spectrum A B w 2, atEnds p ∧ mu p = mu s ∧
      ∀ t, inGap A B t → Q p t ≤ Q s t := by
  obtain ⟨L,R,e⟩ := spans_exist s
  obtain ⟨p,f,r⟩ := realize s.left s.right s.pos e.l e.r (left_cap e) (right_cap e) e.prod
  have ht : tilt p = tilt s := r.diff.symm.trans e.diff
  refine ⟨p,f,?_,?_⟩
  · unfold tilt at ht
    exact mul_left_cancel₀ (mul_pos s.left s.right).ne' (sub_right_injective ht)
  · intro t h
    apply le_of_mul_le_mul_left _ (den_pos h)
    rw [edge_identity p f h, ht]
    exact floor_poly s h

end Lehmann
