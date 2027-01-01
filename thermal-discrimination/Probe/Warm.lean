module

public import Probe.Side

/-! Below the splitting threshold the two operational advantage sets coincide. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

theorem Bath.late_free (h : Bath p u v) (m : lastHole u v ≤ r) (w : live p u v r) :
    freeAt p u v r := by
  obtain ⟨i,j⟩ := h.late m
  have l : (lineD p u v r)^2 < ‖zz (damp p u) (damp p v) r‖^2 := by
    rw [sq (lineD p u v r)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right j i) (sub_pos.mp w.1)
  rw [h.free]
  refine ⟨w,?_⟩
  rw [sq_lt_sq₀ i (norm_nonneg _),damp_amp,Complex.norm_real,Real.norm_eq_abs] at l
  exact l

theorem between_affine {F : ℝ → ℝ} (m : Straight F) (k : a < b) (j : b < c)
    (p : 0 ≤ F a) (q : 0 < F c) : 0 < F b := by
  obtain ⟨x,y,u,e⟩ := between k j
  have v : 0 < y := by
    rcases u.right.eq_or_lt with z|z
    · subst y
      rw [show x=1 by linarith only [u.total],one_mul,zero_mul,add_zero] at e
      exact (k.ne e.symm).elim
    exact z
  rw [e,m _ _ _ _ u]
  exact add_pos_of_nonneg_of_pos (mul_nonneg u.left p) (mul_pos v q)

theorem straights (p u v : ℝ) : Straight (fun r => pol u v r-lineD p u v r) := by
  intro a b x y w
  dsimp only
  simp only [pol,line_formula,bias,jump]
  rw [show y=1-x by linarith only [w.total]]
  ring

theorem Bath.same (h : Bath p u v) (k : p*(1+u*v) ≤ 1) (r : ℝ) :
    freeAt p u v r ↔ live p u v r := by
  refine ⟨fun w => ((h.free r).mp w).1,?_⟩
  intro w
  rcases le_or_gt (lastHole u v) r with m|m
  · exact h.late_free m w
  have e : lineD p u v (firstHole u v) ≤ 0 := by
    rw [h.early]
    exact mul_nonpos_of_nonneg_of_nonpos (div_pos (sub_pos.mpr h.order) h.pos).le (sub_nonpos.mpr k)
  have z : pol u v (firstHole u v)=0 := by
    have f := (h.first_zero _).mpr rfl
    rwa [damp_amp,Complex.ofReal_eq_zero] at f
  rw [h.free,and_iff_right w]
  rcases le_or_gt r (firstHole u v) with j|j
  · have n := le_trans j ((not_lt.mp ((h.touch_lt _).not.mpr (not_lt.mpr e))))
    have b := not_lt.mp ((h.touch_lt _).not.mp (not_lt.mpr n))
    have t := norm_pos_iff.mpr w.2.1
    rw [damp_amp,Complex.norm_real,Real.norm_eq_abs] at t
    exact b.trans_lt t
  · have t := between_affine (straights p u v) j m
      (sub_nonneg.mpr (e.trans_eq z.symm)) (sub_pos.mpr h.away)
    exact (sub_pos.mp t).trans_le (le_abs_self _)

end Probe
