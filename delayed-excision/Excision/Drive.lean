module

public import Excision.Game

/-! The outward segment and its endpoint reserve. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

theorem velocity_bounds (h : ready p R E) (hd : 0 < d) :
    0 ≤ velocity p R E d ∧ velocity p R E d ≤ p.cap :=
  ⟨le_min p.speed (div_nonneg (sub_nonneg.mpr h.2.2) hd.le),min_le_left _ _⟩

theorem drive_cap (h : ready p R E) (hd : 0 < d) :
    motion p E d (segment p R E d) := by
  refine ⟨by simp [segment],?_⟩
  intro a b _ u _
  obtain ⟨v,k⟩ := velocity_bounds h hd
  have eq : segment p R E d b-segment p R E d a = velocity p R E d*(b-a) := by
    unfold segment
    ring
  rw [eq, abs_of_nonneg (mul_nonneg v (sub_nonneg.mpr u))]
  exact mul_le_mul_of_nonneg_right k (sub_nonneg.mpr u)

theorem drive_mono (h : ready p R E) (hd : 0 < d) : Monotone (segment p R E d) := by
  intro a b l
  unfold segment
  linarith only [mul_le_mul_of_nonneg_left l (velocity_bounds h hd).1]

theorem endpoint (p : Limits) (R E : ℝ) (hd : 0 < d) :
    segment p R E d d = min (E+p.cap*d) (upper p R) := by
  have a := (div_mul_cancel₀ (upper p R - E) hd.ne')
  unfold segment velocity
  rcases le_total p.cap ((upper p R-E)/d) with h|h
  · rw [min_eq_left h]
    rw [min_eq_left (by linarith [(le_div_iff₀ hd).mp h] : E+p.cap*d ≤ upper p R)]
  · rw [min_eq_right h, min_eq_right (by linarith [(div_le_iff₀ hd).mp h] :
      upper p R ≤ E+p.cap*d)]
    linarith

theorem drive_upper (p : Limits) (R E : ℝ) (hd : 0 < d) :
    segment p R E d d ≤ upper p R := by
  rw [endpoint p R E hd]
  exact min_le_right _ _

theorem drive_reserve (h : slot p T d) (k : loss p*T ≤ room p R E)
    (z : cost p*d+loss p*(T-d) ≤ width p R) :
    lower p R+cost p*d+loss p*(T-d) ≤ segment p R E d d := by
  rw [endpoint p R E h.1]
  unfold room at k
  unfold width at z
  apply le_min
  · linarith only [k,hold_cost p T d,mul_le_mul_of_nonneg_right (gain_cap p) h.1.le]
  · linarith only [z]

theorem drive_safe (h : ready p R E) (g : slot p T d) (k : loss p*T ≤ room p R E)
    (z : cost p*d+loss p*(T-d) ≤ width p R) :
    guards p R d (segment p R E d) := by
  apply (stage_iff h.1).mpr
  intro t a b
  refine ⟨?_,(drive_mono h g.1 b).trans (drive_upper p R E g.1)⟩
  have e := drive_reserve g k z
  have y := mul_nonneg (loss_nn p) (sub_nonneg.mpr g.2.1)
  unfold segment at e ⊢
  apply le_of_mul_le_mul_left _ g.1
  linarith only [mul_le_mul_of_nonneg_left (show lower p R+cost p*d ≤
      E+velocity p R E d*d by linarith only [e,y]) a,
    mul_le_mul_of_nonneg_left h.2.1 (sub_nonneg.mpr b)]

theorem drive_next (g : slot p T d) (k : loss p*T ≤ room p R E)
    (z : cost p*d+loss p*(T-d) ≤ width p R) {H : ℝ → ℝ} (q : compatible p R H) :
    ready p (H d) (segment p R E d d) ∧
    loss p*(T-d) ≤ room p (H d) (segment p R E d d) := by
  obtain ⟨a,b⟩ := horizon_bounds q g.1.le
  have l := lower_mono p b
  rw [lower_grows] at l
  have e := drive_reserve g k z
  have y := mul_nonneg (loss_nn p) (sub_nonneg.mpr g.2.1)
  unfold room
  exact ⟨⟨q.1.positive _, by linarith only [l,e,y],
    (drive_upper p R E g.1).trans (upper_mono p a)⟩,by linarith only [l,e]⟩

end Excision
