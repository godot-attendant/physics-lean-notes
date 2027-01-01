module

public import Lehmann.Bracket
public import Lehmann.Upper

/-! The symmetric finite-difference weight as a harmonic mean. -/

@[expose] public section

noncomputable section
namespace Lehmann

variable {A B w t L R g m h u v : ℝ} {n : ℕ}

def harmonic (x y : ℝ) := 2*x*y/(x+y)
def stencil (s : Spectrum A B w n) (t : ℝ) :=
  2*t/(residual s (-t)-residual s t)

theorem harmonic_pos (hu : 0 < u) (hv : 0 < v) : 0 < harmonic u v :=
  div_pos (by positivity) (add_pos hu hv)

theorem harmonic_mono_l {x : ℝ} (hu : 0 < u) (hv : 0 < v) (h : u ≤ x) :
    harmonic u v ≤ harmonic x v := by
  have hx := hu.trans_le h
  apply (div_le_div_iff₀ (add_pos hu hv) (add_pos hx hv)).mpr
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg v)]

theorem harmonic_flip (u v : ℝ) : harmonic u v = harmonic v u := by
  unfold harmonic
  rw [add_comm, mul_right_comm]

theorem harmonic_mono {x y : ℝ} (hu : 0 < u) (hv : 0 < v) (hx : u ≤ x) (hy : v ≤ y) :
    harmonic u v ≤ harmonic x y := by
  apply (harmonic_mono_l hu hv hx).trans
  rw [harmonic_flip x v, harmonic_flip x y]
  exact harmonic_mono_l hv (hu.trans_le hx) hy

theorem harmonic_le (hu : 0 < u) (hv : 0 < v) : harmonic u v ≤ (u+v)/2 := by
  apply (div_le_div_iff₀ (add_pos hu hv) (by norm_num : (0:ℝ)<2)).mpr
  linarith only [sq_nonneg (u-v)]

theorem stencil_formula (s : Spectrum A B w n) (ht : 0 < t) (hp : 0 < Q s t)
    (hn : 0 < Q s (-t)) : stencil s t = harmonic (Q s t) (Q s (-t)) := by
  have p : 0 < residual s (-t) - residual s t := by
    exact sub_pos.mpr (lt_trans (div_neg_of_neg_of_pos (neg_neg_of_pos ht) hp)
      (div_pos (neg_pos.mpr (neg_neg_of_pos ht)) hn))
  have q := add_pos hp hn
  rw [stencil, div_eq_iff p.ne']
  unfold harmonic residual
  field_simp
  ring

theorem stencil_ceil (s : Spectrum A B w n) (ht : 0 < t) (gap : t < A) (gap' : t < B)
    (hp : 0 < Q s t) (hn : 0 < Q s (-t)) : stencil s t ≤ w := by
  rw [stencil_formula s ht hp hn]
  apply (harmonic_le hp hn).trans
  have h := symmetric_upper s (t:=t) ⟨by linarith,gap'⟩ ⟨by linarith,by linarith⟩
  linarith

theorem fixed_moment_floor (s : Spectrum A B w n) (ht : 0 < t)
    (la : t < w*A) (rb : t < w*B) :
    ∃ p : Spectrum A B w 2, atEnds p ∧ mu p = mu s ∧
      0 < stencil p t ∧ stencil p t ≤ stencil s t := by
  obtain ⟨p,f,e,h⟩ := same_moment s
  obtain ⟨L,R,q⟩ := spans_exist p
  have ha := left_guard q
  have hb := right_guard q
  have hp := Q_protected q (show -L < t by linarith) (by linarith)
  have hn := Q_protected q (show -L < -t by linarith) (by linarith)
  have sp := h t ⟨by linarith [p.left], by linarith [right_cap q]⟩
  have sn := h (-t) ⟨by linarith [left_cap q], by linarith [p.right]⟩
  refine ⟨p,f,e,?_⟩
  rw [stencil_formula p ht hp hn, stencil_formula s ht (hp.trans_le sp) (hn.trans_le sn)]
  exact ⟨harmonic_pos hp hn,harmonic_mono hp hn sp sn⟩

end Lehmann
