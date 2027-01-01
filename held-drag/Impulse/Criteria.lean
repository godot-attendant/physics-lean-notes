module

public import Impulse.Boundary
public import Impulse.Decay

/-! Complete boundedness and decay tests in the open nominal stability region. -/

@[expose] public section

noncomputable section
namespace Impulse.Contrast

variable {m : ℕ} {n r a b w : ℝ}

def Bounded (n r a b : ℝ) := ∀ (m : ℕ) (X Y : ℕ → V m),
  Moves (fun _ => n) X Y →
  (∀ k, Band a b (sample r (X k) (Y k)) (Y (k+1))) →
  ∃ L : ℝ, ∀ k, Q (X k) ≤ L

def Decays (n r a b : ℝ) := ∀ (m : ℕ) (X Y : ℕ → V m),
  Moves (fun _ => n) X Y →
  (∀ k, Band a b (sample r (X k) (Y k)) (Y (k+1))) →
  ∀ ε : ℝ, 0 < ε → ∃ K, ∀ k, K ≤ k → Q (X k) < ε

def coeff (n r a w : ℝ) := (n*diag r a w) / (n*det n r a w)

theorem coeff_pos (h : Active n r a w) : 0 < coeff n r a w :=
  div_pos (mul_pos h.hn (diag_pos h.toCenter))
    (mul_pos h.hn (det_pos h.toCenter (radius_pos h)))

theorem control (h : Active n r a w) (x y : V m) :
    Q x ≤ coeff n r a w * storage n r a w x y := by
  rw [coeff, div_mul_eq_mul_div, le_div_iff₀ (mul_pos h.hn
    (det_pos h.toCenter (radius_pos h))),right_square,mul_comm (Q x)]
  exact le_add_of_nonneg_left (norm_nonneg _)

theorem monotone_storage (h : Active n r a w) (hg : b^2 ≤ radiusSq n r a w)
    {X Y : ℕ → V m} (hm : Moves (fun _ => n) X Y)
    (hd : ∀ k, Band a b (sample r (X k) (Y k)) (Y (k+1))) :
    Antitone (fun k => storage n r a w (X k) (Y k)) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [hm k]
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg h.hn.le (sub_nonneg.mpr hg))
    (norm_nonneg _))).trans (dissipates h.toCenter (hd k))

theorem bounded_iff (h : Active n r a w) (ha : b^2 < a^2) :
    Bounded n r a b ↔ b^2 ≤ radiusSq n r a w := by
  constructor
  · intro hs
    by_contra! hn
    obtain ⟨R,hr,hw⟩ := outside h ha hn
    obtain ⟨X,Y,hm,hd,hg⟩ := Orbit.grows h.hn hr hw ha
    obtain ⟨L,hL⟩ := hs 2 X Y hm hd
    obtain ⟨k,hk⟩ := hg L
    exact (hL k).not_gt hk
  intro hg m X Y hm hd
  refine ⟨coeff n r a w * storage n r a w (X 0) (Y 0),fun k => ?_⟩
  exact (control h (X k) (Y k)).trans (mul_le_mul_of_nonneg_left
    (monotone_storage h hg hm hd (Nat.zero_le k)) (coeff_pos h).le)

theorem decay_iff (h : Active n r a w) (ha : b^2 < a^2) :
    Decays n r a b ↔ b^2 < radiusSq n r a w := by
  constructor
  · intro hs
    by_contra! hn
    obtain ⟨X,Y,hm,hd,hx⟩ := Orbit.run_band (edge h ha hn) ha
    obtain ⟨K,hK⟩ := hs 2 X Y hm hd (n^2) (sq_pos_of_pos h.hn)
    have hk := hK K le_rfl
    rw [hx, one_pow,mul_one,mul_one] at hk
    exact lt_irrefl _ hk
  intro hg m X Y hm hd ε hε
  let C := coeff n r a w * storage n r a w (X 0) (Y 0)
  have hc := coeff_pos h
  have hp : 0 ≤ C := mul_nonneg hc.le (nonnegative h.toCenter (radius_pos h) _ _)
  have hi := rate_interval h.toCenter hg
  obtain ⟨K,hK⟩ := exists_pow_lt_of_lt_one
    (div_pos hε (show 0 < C+1 by linarith)) hi.2
  have hk := (lt_div_iff₀ (show 0 < C+1 by linarith)).mp hK
  refine ⟨2*K,fun k he => ?_⟩
  have hs := (monotone_storage h hg.le hm hd he).trans
    (exponential h.toCenter hg hm hd K)
  have he' := (control h (X k) (Y k)).trans (mul_le_mul_of_nonneg_left hs hc.le)
  have hv := pow_pos hi.1 K
  unfold C at hk
  linarith only [he',hk,hv]

end Impulse.Contrast
