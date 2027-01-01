module

public import Halo.Annulus
public import Halo.Spacing
public import Halo.Minimax

/-! A necessary and sufficient radial step for a prescribed per-shell relative error. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

variable {k : ℝ}

theorem bottom_pos (s : Cell u k) : 0 < bottom u k :=
  (annular_pos (f := near u k) s (shelf_profile s.low)).trans_eq (near_value s)

theorem bottom_top (s : Cell u k) : bottom u k ≤ top u k :=
  (near_value s).symm.trans_le
    (annular_interval (f := near u k) s (shelf_profile s.low) (near_plateau s le_rfl)).2

theorem shell_identity (u k t : ℝ) :
    (1+t)*bottom u k-(1-t)*top u k = 2*slack t k (u^3) := by
  unfold bottom top slack slopeTerm
  ring

theorem step_guarantee (s : Cell u k) (h : Tolerance t) (m : cutoff t ≤ u^3)
    (p : Profile L f) (e : f u = k^2) :
    loss (center (bottom u k) (top u k)) (annular u f) ≤ t := by
  have w : u^3*k^3 ≤ 1 := by
    rw [mul_comm,← mul_pow]
    exact pow_le_one₀ (mul_nonneg (zero_le_one.trans s.ratio) s.inner.le) s.compatible
  have b := bottom_pos s
  have r : risk (bottom u k) (top u k) ≤ t := by
    rw [risk,div_le_iff₀ (add_pos b (b.trans_le (bottom_top s)))]
    linarith only [shell_identity u k t,sufficient_slack h s.ratio m w]
  exact (center_bound b (annular_interval s p e)).trans r

theorem step_failure (z : 0 < u) (l : u < 1) (h : Tolerance t) (m : u^3 < cutoff t)
    (x : ℝ) :
    ∃ f, Profile (adversary t) f ∧ f u = (adversary t)^2 ∧
      t < loss x (annular u f) := by
  have s : Cell u (adversary t) :=
    ⟨z,l,(adversary_gt h).le,adversary_compatible h m⟩
  have b := bottom_pos s
  have r : t < risk (bottom u (adversary t)) (top u (adversary t)) := by
    rw [risk,lt_div_iff₀ (add_pos b (b.trans_le (bottom_top s)))]
    linarith only [shell_identity u (adversary t) t,adversary_fails h m]
  rcases contact_lower b (bottom_top s) x with v|v
  · exact ⟨near u _,shelf_profile s.low,near_plateau s le_rfl,
      by rw [near_value s]; exact r.trans_le v⟩
  · exact ⟨far _,shelf_profile s.high,far_plateau s le_rfl,
      by rw [far_value s]; exact r.trans_le v⟩

theorem optimal_step (z : 0 < u) (l : u < 1) (h : Tolerance t) :
    (∃ rule : ℝ → ℝ, ∀ k, Cell u k → ∀ L f, Profile L f → f u = k^2 →
      loss (rule k) (annular u f) ≤ t) ↔ cutoff t ≤ u^3 := by
  constructor
  · rintro ⟨rule,j⟩
    by_contra! m
    obtain ⟨f,p,e,a⟩ := step_failure z l h m (rule (adversary t))
    exact a.not_ge (j _ ⟨z,l,(adversary_gt h).le,adversary_compatible h m⟩ _ _ p e)
  · exact fun m => ⟨fun k => center (bottom u k) (top u k),
      fun _ s _ _ p e => step_guarantee s h m p e⟩

theorem one_percent : cutoff (1/100) ≤ ((981:ℝ)/1000)^3 ∧
    ((980:ℝ)/1000)^3 < cutoff (1/100) := by
  norm_num [cutoff]

end Halo
