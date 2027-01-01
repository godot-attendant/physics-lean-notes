module

public import Lehmann.Threshold

/-! A posteriori bounds from a measured stencil, without a small-step assumption on the unknown weight. -/

@[expose] public section

noncomputable section
namespace Lehmann

variable {A B w t L R g m h u v : ℝ} {n : ℕ}

def finiteOffsets (s : Spectrum A B w n) : Prop := ∀ i, s.y i ≠ 0

def allowed (g w t z : ℝ) : Prop := z < w ∧ w*(w-z)*g^2 ≤ (1-z)*t^2

theorem mass_exists (s : Spectrum A B w n) (hw : w < 1) : ∃ i, 0 < s.a i := by
  by_contra! h
  have q := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
  rw [s.total] at q
  linarith

theorem strict_tangent (s : Spectrum A B w n) (hy : finiteOffsets s) (hw : w < 1)
    (ht : 0 < t) (h : inGap A B t) : Q s t < w - t * mu s := by
  obtain ⟨i,hi⟩ := mass_exists s hw
  have v : 0 < excess s 0 t i := by
    apply div_pos _ (regular s h i)
    exact mul_pos hi (sq_pos_of_ne_zero (mul_ne_zero ht.ne' (by simpa using hy i)))
  have z := Finset.sum_pos' (s := Finset.univ) (fun j _ => excess_pos s 0 h j)
    ⟨i,Finset.mem_univ i,v⟩
  rw [tangent_sum s h]
  linarith only [z]

theorem strict_bias (s : Spectrum A B w n) (hy : finiteOffsets s) (hw : w < 1)
    (ht : 0 < t) (ha : t < A) (hb : t < B) (hp : 0 < Q s t) (hn : 0 < Q s (-t)) :
    stencil s t < w := by
  have a := strict_tangent s hy hw ht ⟨by linarith,hb⟩
  have h : inGap A B (-t) := ⟨by linarith, by linarith⟩
  have b := tangent_sum s h
  have c := Finset.sum_nonneg (s := Finset.univ) (fun i _ => excess_pos s 0 h i)
  rw [stencil_formula s ht hp hn]
  exact (harmonic_le hp hn).trans_lt (by linarith only [a,b,c])

theorem infer (s : Spectrum A B w n) (hy : finiteOffsets s) (hw : w < 1)
    (ht : 0 < t) (hg : t < g) (ha : g ≤ A) (hb : g ≤ B)
    (hp : 0 < Q s t) (hn : 0 < Q s (-t)) : allowed g w t (stencil s t) := by
  have l := strict_bias s hy hw ht (hg.trans_le ha) (hg.trans_le hb) hp hn
  have z : 0 < stencil s t := by
    rw [stencil_formula s ht hp hn]
    exact harmonic_pos hp hn
  refine ⟨l,?_⟩
  by_cases k : t < w*g
  · have r := (bias_bounds s ht (ht.trans hg) ha hb k).1
    exact le_of_not_gt (fun h => (not_lt_of_ge r) ((cutoff_iff (ht.trans hg) hw.le ht k _).mpr h))
  · have a : (w*g)^2 ≤ t^2 := by nlinarith [mul_pos s.pos (ht.trans hg)]
    have b : 0 ≤ w*g^2-t^2 ∨ w*g^2-t^2 < 0 := le_or_gt _ _
    rcases b with q|q
    · linarith only [a,mul_nonneg z.le q]
    · have hh := mul_le_mul_of_nonpos_right l.le q.le
      have z₂ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw.le) (sq_nonneg t)
      linarith only [hh,z₂]

theorem ordering {x z : ℝ} (h : allowed g w t z)
    (hzz : 0 < z) (hv : z ≤ x) (hx : (1-z)*t^2 < x*(x-z)*g^2) :
    w < x := by
  by_contra! q
  have z₁ : 0 < w := hzz.trans h.1
  have z₂ := mul_le_mul q (sub_le_sub_right q z) (sub_nonneg.mpr hv) z₁.le
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right z₂ (sq_nonneg g)).trans h.2)) hx

end Lehmann
