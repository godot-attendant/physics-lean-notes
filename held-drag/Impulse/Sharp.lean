module

public import Impulse.Window
public import Impulse.Witness

/-! Exact worst-case boundary, even for a common pair of principal drag values. -/

@[expose] public section

noncomputable section
namespace Impulse.Window

open Orbit Resistance

theorem choose_band {n r p c R : ℝ} (hj : p*(gap c R*R) < work n r c R) :
    ∃ b, 0 < b ∧ cost n r (p+b) c R ≤ b^2 * (gap c R*R) := by
  let J := work n r c R - p*(gap c R * R)
  have hJ : 0 < J := sub_pos.mpr hj
  let b := (|cost n r p c R|+1)/(2*J)
  have hb : 0 < b := by unfold b; positivity
  have he : b*(2*J) = |cost n r p c R|+1 :=
    div_mul_cancel₀ _ (by positivity)
  have hu : cost n r (p+b) c R - b^2 * (gap c R*R) =
      cost n r p c R - b*(2*J) := by
    unfold J cost
    ring
  exact ⟨b,hb,by linarith only [hu,he,le_abs_self (cost n r p c R)]⟩

theorem violation {B r p : ℝ} (h : 2*p < B+2*r) :
    ∃ c R, 1 < R ∧ c^2 ≤ R ∧ 0 < gap c R ∧ p*(gap c R*R) < work B r c R := by
  let F := fun t : ℝ => B*(1+t^2) + r*(2+t)*(1-t) - p*(2+t)*(1+t^2)
  have h0 : 0 < F 0 := by unfold F; linarith only [h]
  obtain ⟨t,ht,hf⟩ := perturb (f := F) (by unfold F; fun_prop) h0
  refine ⟨1-t,1+t^2,by nlinarith,by nlinarith,?_,?_⟩
  · unfold gap
    nlinarith
  · have hv : 0 < t*F t := mul_pos ht hf
    unfold F at hv
    unfold work gap
    linarith only [hv]

theorem sharp {B r p : ℝ} (hp : 0 < p) (h : 2*p < B+2*r) :
    ∃ b R, 0 < b ∧ 1 < R ∧ Witness B r (p+b) b R := by
  obtain ⟨c,R,hR,hc,hg,hj⟩ := violation h
  obtain ⟨b,hb,hcost⟩ := choose_band hj
  exact ⟨b,R,hb,hR,build (zero_lt_one.trans hR) hc hg
    (by nlinarith) hcost⟩

def Safe (B r p : ℝ) :=
  ∀ (m : ℕ) (n : ℕ → ℝ) (X Y : ℕ → V m),
    (∀ k, 1 ≤ n k) → (∀ k, n k ≤ B) → Moves n X Y →
    (∀ k, Passive p (sample r (X k) (Y k)) (Y (k+1))) →
    ∃ L : ℝ, ∀ k, Q (X k) ≤ L

theorem safe_iff {B r p : ℝ} (hB : 1 ≤ B) (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (hp : 0 < p) :
    Safe B r p ↔ B+2*r ≤ 2*p := by
  constructor
  · intro hs
    by_contra! h
    obtain ⟨b,R,hb,hR,hw⟩ := sharp hp h
    obtain ⟨X,Y,hm,hu,hl⟩ := grows (zero_lt_one.trans_le hB) hR hw (by nlinarith)
    have hp' (k : ℕ) : Passive p (sample r (X k) (Y k)) (Y (k+1)) := by
      simpa using (hu k).passive hb.le
    obtain ⟨L,hL⟩ := hs 2 (fun _ => B) X Y (fun _ => hB) (fun _ => le_rfl) hm hp'
    obtain ⟨k,hk⟩ := hl L
    exact (hL k).not_gt hk
  · intro h m n X Y hn hu hm hd
    exact ⟨energy B r (X 0) (Y 0), bounded hr (fun k => hr1.trans (hn k)) hu h hd hm⟩

end Impulse.Window
