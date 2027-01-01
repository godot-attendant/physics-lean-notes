module

public import Lehmann.Difference

/-! Sharp finite-difference bias using only the nearest distance. -/

@[expose] public section

noncomputable section
namespace Lehmann

variable {A B w t L R g m h u v : ℝ} {n : ℕ}

def zFloor (g w t : ℝ) := ((w*g)^2 - t^2)/(w*g^2 - t^2)

def narrow (s : Spectrum A B w n) (hg : 0 < g) (ha : g ≤ A) (hb : g ≤ B) :
    Spectrum g g w n where
  left := hg
  right := hg
  pos := s.pos
  a := s.a
  y := s.y
  total := s.total
  wt := s.wt
  lo i := by
    rcases le_total 0 (s.y i) with h|h
    · linarith [mul_nonneg hg.le h]
    · exact (s.lo i).trans (mul_le_mul_of_nonpos_right ha h)
  hi i := by
    rcases le_total 0 (s.y i) with h|h
    · exact (mul_le_mul_of_nonneg_right hb h).trans (s.hi i)
    · linarith [mul_nonpos_of_nonneg_of_nonpos hg.le h]

theorem scale_bound (hg : 0 < g) (hw : w ≤ 1) (ht : 0 < t) (hx : t < w*g) :
    t < g ∧ 0 < w*g^2-t^2 ∧ 0 < g^2-t^2 := by
  have l : t < g := hx.trans_le (by nlinarith)
  exact ⟨l, by nlinarith [mul_lt_mul_of_pos_right hx hg],by nlinarith⟩

theorem symmetric_tilt (s : Spectrum g g w n) : (tilt s)^2 ≤ ((1-w)*g)^2 := by
  have a := tilt_low s
  have b := tilt_high s
  linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

theorem harmonic_quad {D M C : ℝ} (hd : 0 < D) (hm : 0 < M) :
    harmonic ((M+C)/D) ((M-C)/D) = (M^2-C^2)/(D*M) := by
  have hh : (M+C)/D+(M-C)/D = (2*M)/D := by
    rw [← add_div]
    ring
  rw [harmonic,hh]
  field_simp
  ring

theorem extrema_cancel (hg : 0 < g) (hw : w ≤ 1) (ht : 0 < t) (hx : t < w*g) :
    ((w*g^2-t^2)^2-(((1-w)*g)*t)^2)/((g^2-t^2)*(w*g^2-t^2)) = zFloor g w t := by
  obtain ⟨_,a,b⟩ := scale_bound hg hw ht hx
  unfold zFloor
  field_simp
  ring

theorem edge_stencil (s : Spectrum g g w n) (f : atEnds s) (ht : 0 < t)
    (hx : t < w*g) :
    stencil s t = ((w*g^2-t^2)^2 - (tilt s*t)^2) / ((g^2-t^2)*(w*g^2-t^2)) := by
  obtain ⟨h,hm,hd⟩ := scale_bound s.left (residual_weight s) ht hx
  obtain ⟨L,R,e⟩ := spans_exist s
  have pp := left_guard e
  have pq := right_guard e
  have ha := Q_protected e (show -L < t by linarith) (by linarith)
  have hb := Q_protected e (show -L < -t by linarith) (by linarith)
  have a := edge_identity s f (show inGap g g t from ⟨by linarith,h⟩)
  have b := edge_identity s f (show inGap g g (-t) from ⟨by linarith,by linarith⟩)
  unfold den poly at a b
  have ea : Q s t = (w*g^2-t^2+tilt s*t)/(g^2-t^2) := by
    apply (eq_div_iff hd.ne').mpr
    linarith only [a]
  have eb : Q s (-t) = (w*g^2-t^2-tilt s*t)/(g^2-t^2) := by
    apply (eq_div_iff hd.ne').mpr
    linarith only [b]
  rw [stencil_formula s ht ha hb,ea,eb,harmonic_quad hd hm]

theorem bounded_stencil (s : Spectrum g g w n) (ht : 0 < t) (hx : t < w*g) :
    zFloor g w t ≤ stencil s t ∧ stencil s t ≤ w := by
  have hw := residual_weight s
  obtain ⟨h,hm,hd⟩ := scale_bound s.left hw ht hx
  constructor
  · obtain ⟨p,f,_,_,q⟩ := fixed_moment_floor s ht hx hx
    apply le_trans _ q
    rw [edge_stencil p f ht hx, ← extrema_cancel s.left hw ht hx]
    apply div_le_div_of_nonneg_right _ (mul_pos hd hm).le
    linarith only [mul_le_mul_of_nonneg_right (symmetric_tilt p) (sq_nonneg t)]
  · obtain ⟨L,R,e⟩ := spans_exist s
    have p := left_guard e
    have q := right_guard e
    exact stencil_ceil s ht h h (Q_protected e (by linarith) (by linarith))
      (Q_protected e (by linarith) (by linarith))

theorem bias_bounds (s : Spectrum A B w n) (ht : 0 < t) (hg : 0 < g) (ha : g ≤ A)
    (hb : g ≤ B) (hx : t < w*g) :
    zFloor g w t ≤ stencil s t ∧ stencil s t ≤ w :=
  bounded_stencil (narrow s hg ha hb) ht hx

end Lehmann
