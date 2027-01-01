module

public import Probe.Bath

/-! Both exceptional priors and the exact transition in bath temperature. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

theorem Bath.pos (h : Bath p u v) : 0 < u+v := add_pos (h.fast.trans h.order) h.fast

theorem Bath.squares (h : Bath p u v) : v^2 < u^2 ∧ u^2 < 1 := by
  have a := h.fast.trans h.order
  exact ⟨(sq_lt_sq₀ h.fast.le a.le).mpr h.order,
    by simpa using (sq_lt_sq₀ a.le zero_le_one).mpr h.slow⟩

theorem Bath.flow (h : Bath p u v) : 0 < 2-u^2-v^2 := by linarith only [h.squares]

theorem Bath.positions (h : Bath p u v) :
    0 < firstHole u v ∧ firstHole u v < 1/2 ∧
    1/2 < lastHole u v ∧ lastHole u v < 1 := by
  rw [firstHole,lastHole,div_lt_iff₀ h.pos,lt_div_iff₀ h.flow,div_lt_iff₀ h.flow]
  exact ⟨div_pos h.fast h.pos,by linarith only [h.order],by linarith only [h.squares],
    by linarith only [h.squares]⟩

theorem Bath.first_zero (h : Bath p u v) (r : ℝ) :
    zz (damp p u) (damp p v) r = 0 ↔ r=firstHole u v := by
  rw [damp_amp,Complex.ofReal_eq_zero,pol,firstHole,eq_div_iff h.pos.ne']
  constructor <;> intro w <;> linarith only [w]

theorem Bath.last_zero (h : Bath p u v) (r : ℝ) :
    quiet (damp p u) (damp p v) r ↔ r=lastHole u v := by
  rw [damp_quiet,jump,lastHole,eq_div_iff h.flow.ne']
  constructor <;> intro w <;> linarith only [w]

theorem Bath.character (h : Bath p u v) (r : ℝ) :
    live p u v r ↔ 0 < cut (damp p u) (damp p v) r ∧
      r ≠ firstHole u v ∧ r ≠ lastHole u v := by
  simp only [live,activeAt,ne_eq,h.first_zero,h.last_zero]

theorem Bath.last_inside (h : Bath p u v) :
    0 < cut (damp p u) (damp p v) (lastHole u v) := by
  have k := (damp_quiet _ _ _ _).mp ((h.last_zero _).mpr rfl)
  rw [damp_cut,k]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero]
  exact mul_pos (mul_pos (by linarith only [h.positions]) (sub_pos.mpr h.positions.2.2.2))
    (sq_pos_of_pos (sub_pos.mpr h.order))

theorem Bath.factor (h : Bath p u v) :
    cut (damp p u) (damp p v) (firstHole u v) =
    ((u-v)/(u+v))^2*((p*(1+u*v)-1)*(p*(1+u*v)-u*v)) := by
  have k := h.pos.ne'
  rw [damp_cut,firstHole,jump]
  field_simp
  ring

theorem Bath.transition (h : Bath p u v) :
    0 < cut (damp p u) (damp p v) (firstHole u v) ↔ 1 < p*(1+u*v) := by
  have a := h.fast.trans h.order
  have l : u*v < 1 := (mul_le_of_le_one_right a.le (h.order.trans h.slow).le).trans_lt h.slow
  have w : 0 < p*(1+u*v)-u*v := by
    linarith only [l,mul_le_mul_of_nonneg_right h.warm (show 0 ≤ 1+u*v from
      add_nonneg zero_le_one (mul_nonneg a.le h.fast.le))]
  rw [h.factor,mul_pos_iff_of_pos_left (sq_pos_of_pos (div_pos (sub_pos.mpr h.order) h.pos)),
    mul_pos_iff_of_pos_right w,sub_pos]

end Probe
