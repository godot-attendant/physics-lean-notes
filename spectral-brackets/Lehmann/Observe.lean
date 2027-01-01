module

public import Lehmann.Recovery

/-! Certifying an entire cell from its endpoints, with a margin for residual error. -/

@[expose] public section

noncomputable section
namespace Lehmann

variable {A B w t L R g m h u v : ℝ} {n : ℕ}

variable {l r x y a : ℝ} {s : Spectrum A B w n}

theorem chord_recip (p : 0 < 1-l*y) (q : 0 < 1-r*y) (m : 0 < 1-x*y)
    (lo : l ≤ x) (hi : x ≤ r) (ha : 0 ≤ a) :
    (r-l)*(a/(1-x*y)) ≤ (r-x)*(a/(1-l*y)) + (x-l)*(a/(1-r*y)) := by
  have z := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha (sq_nonneg y))
    (sub_nonneg.mpr lo)) (sub_nonneg.mpr hi)) (sub_nonneg.mpr (lo.trans hi))
  field_simp
  linarith only [z]

theorem concavity (s : Spectrum A B w n) (h : inGap A B l) (k : inGap A B r)
    (lo : l ≤ x) (hi : x ≤ r) :
    (r-x)*Q s l + (x-l)*Q s r ≤ (r-l)*Q s x := by
  have m : inGap A B x := ⟨h.1.trans_le lo,hi.trans_lt k.2⟩
  have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    chord_recip (regular s h i) (regular s k i) (regular s m i) lo hi (s.wt i))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at le
  unfold Q
  linarith only [le]

theorem signs_complete (a : 0 < u) (b : 0 < v) (ha : u < A) (hb : v < B) :
    clearCell s u v ↔ 0 < residual s (-u) ∧ residual s v < 0 := by
  refine ⟨fun c => residual_signs c a b,?_⟩
  rintro ⟨l,r⟩
  have p : 0 < Q s (-u) := by
    by_contra! z
    exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos (by linarith) z)) l
  have q : 0 < Q s v := by
    by_contra! z
    have nn : 0 ≤ -v/Q s v := by
      rw [← neg_div_neg_eq]
      exact div_nonneg (by linarith) (by linarith)
    exact not_lt_of_ge nn r
  intro d dl dr
  have z := concavity s (show inGap A B (-u) from ⟨by linarith,by linarith⟩)
    (show inGap A B v from ⟨by linarith,hb⟩) dl dr
  apply pos_of_mul_pos_right _ (show 0 ≤ v- -u by linarith)
  apply lt_of_lt_of_le _ z
  rcases lt_or_eq_of_le dl with t|t
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr dr) p.le) (mul_pos (sub_pos.mpr t) q)
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) p) (mul_nonneg (sub_nonneg.mpr dl) q.le)

theorem noisy_signs (a : 0 < u) (b : 0 < v) (ha : u < A) (hb : v < B)
    {ε : ℝ} (ll : |l-residual s (-u)| ≤ ε) (rr : |r-residual s v| ≤ ε)
    (lh : ε < l) (rh : r < -ε) : clearCell s u v := by
  apply (signs_complete a b ha hb).mpr
  exact ⟨by linarith [(abs_le.mp ll).2], by linarith [(abs_le.mp rr).1]⟩

theorem measured_set {z : ℝ} (ht : 0 < t) (hg : t < g) (hz : 0 < z)
    (h1 : z < 1) (hw : w < 1) :
    (∃ (k : ℕ) (p : Spectrum g g w k), finiteOffsets p ∧
      (0 < residual p (-t) ∧ residual p t < 0) ∧ stencil p t = z) ↔
      z < w ∧ w ≤ ceilingZ g z t := by
  simp_rw [← signs_complete ht ht hg hg]
  exact (identification ht hg hz hw).trans (allowed_interval ht hg hz h1)

end Lehmann
