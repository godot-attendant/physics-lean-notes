module

public import Impulse.Limit
public import Impulse.Orbit

/-! A single inverse spectrum realizes the entire rotating trajectory. -/

@[expose] public section

noncomputable section
namespace Impulse.Orbit

open Resistance

def Witness (n r a b R : ℝ) :=
  ∃ (t : ℝ) (f : ℕ → Plane → Plane) (X Y : ℕ → Plane),
    0 ≤ t ∧ t ≤ b^2 ∧
    (∀ k, Spectrum a t (f k)) ∧
    (∀ k, f k (sample r (X k) (Y k)) = Y (k+1)) ∧
    Moves (fun _ => n) X Y ∧
    ∀ k, Q (X k) = n^2 * R * R^k

theorem build {n r a b c R : ℝ}
    (hR : 0 < R) (hc : c^2 ≤ R) (hg : 0 < gap c R)
    (ha : b^2 < a^2)
    (hcst : cost n r a c R ≤ b^2 * (gap c R*R)) :
    Witness n r a b R := by
  let s := Real.sqrt (R-c^2)
  have hs : c^2 + s^2 = R := by
    unfold s
    rw [Real.sq_sqrt (sub_nonneg.mpr hc)]
    ring
  let t := cost n r a c R/(gap c R*R)
  have hd := mul_pos hg hR
  have ht : t ≤ b^2 := (div_le_iff₀ hd).mpr hcst
  have h0 := norm_nonneg (sample r (x n c s 0) (y c s 0) - a • y c s (0+1))
  rw [error n r a hs,pow_zero,mul_one] at h0
  have hex (k : ℕ) : ∃ f, Spectrum a t f ∧
      f (sample r (x n c s k) (y c s k)) = y c s (k+1) := by
    apply realize (ht.trans_lt ha)
    · rw [y_norm hs]
      exact mul_pos hg (pow_pos hR _)
    · rw [error n r a hs,y_norm hs,pow_succ]
      unfold t
      field_simp
  choose f hf he using hex
  exact ⟨t,f,x n c s, y c s, div_nonneg h0 hd.le, ht, hf, he,
    dynamics n c s, x_norm n hs⟩

theorem run_band {n r a b R : ℝ} (hw : Witness n r a b R) (ha : b^2 < a^2) :
    ∃ X Y : ℕ → Plane, Moves (fun _ => n) X Y ∧
      (∀ k, Band a b (sample r (X k) (Y k)) (Y (k+1))) ∧
      ∀ k, Q (X k) = n^2 * R * R^k := by
  obtain ⟨t,f,X,Y,_,ht,hs,hf,hm,hx⟩ := hw
  refine ⟨X,Y,hm,?_,hx⟩
  intro k
  have hu := sector (hs k) ht ha (sample r (X k) (Y k))
  rwa [hf k] at hu

theorem grows {n r a b R : ℝ} (hn : 0 < n) (hR : 1 < R)
    (hw : Witness n r a b R) (ha : b^2 < a^2) :
    ∃ X Y : ℕ → Plane, Moves (fun _ => n) X Y ∧
      (∀ k, Band a b (sample r (X k) (Y k)) (Y (k+1))) ∧
      ∀ L : ℝ, ∃ k, L < Q (X k) := by
  obtain ⟨X,Y,hm,hb,hx⟩ := run_band hw ha
  refine ⟨X,Y,hm,hb,fun L => ?_⟩
  have hr : 0 < R := lt_trans zero_lt_one hR
  obtain ⟨k,h⟩ := divergence hR (show 0 < n^2*R by positivity) L
  exact ⟨k,by rwa [hx]⟩

end Impulse.Orbit
