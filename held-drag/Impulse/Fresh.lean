module

public import Impulse.Stages
public import Impulse.Sharp
public import Impulse.Turn

/-! Sampling at the force stage or subtracting the stored half impulse. -/

@[expose] public section

noncomputable section
namespace Impulse.Fresh

open Stages Window
variable {m : ℕ}

theorem reconstructed (r : ℝ) (b : Body m) (u y : V m) (hc : b.cache = kick r y) :
    b.vel - u - r • y = mid b - u := by
  rw [sampled_slip b r y u hc, sample, add_sub_cancel_right]

theorem one {p n : ℝ} {x d : V m} (hn : 0 ≤ n) (hp : Passive p x d) :
    Q (advance n x d) + n*(2*p-n)*Q d ≤ Q x := by
  unfold Passive at hp
  rw [advance,norm_sub,norm_scale,dot_scaleR]
  linarith only [mul_le_mul_of_nonneg_left hp hn]

theorem exact {p B : ℝ} (hp : 0 < p) (hb : 1 ≤ B) :
    Safe B 0 p ↔ B ≤ 2*p := by
  simpa using safe_iff hb (le_refl (0:ℝ)) zero_le_one hp

theorem contraction (k : ℕ) (z : Resistance.Plane) :
    Q (z - Example.K k z) ≤ (27/28)^2 * Q z := by
  have hb := Resistance.sector (b := Example.b) (Example.fixed_spectrum k)
    le_rfl (by norm_num [Example.a,Example.b]) z
  have hl := norm_nonneg (Example.K k z-(55/28:ℝ) • z)
  unfold Band Example.a Example.b at hb
  rw [norm_sub,dot_scaleR,norm_scale] at hb
  rw [norm_sub,dot_scaleR,norm_scale,dot_sym (Example.K k z)] at hl
  rw [norm_sub]
  linarith only [hb,hl]

theorem corrected {X : ℕ → Resistance.Plane}
    (hx : ∀ k, X (k+1) = X k - Example.K k (X k)) (k : ℕ) :
    Q (X k) ≤ ((27/28)^2)^k * Q (X 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hx k,pow_succ',mul_assoc]
    exact (contraction k _).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

end Impulse.Fresh
