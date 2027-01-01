module

public import Impulse.Decay
public import Impulse.Stages

/-! Quantitative equivalence of the sampled and drift slips. -/

@[expose] public section

noncomputable section
namespace Impulse.Observables

variable {m : ℕ} {n : ℕ → ℝ} {X Y : ℕ → V m} {r p : ℝ}

def readout (r : ℝ) (X Y : ℕ → V m) (k : ℕ) := sample r (X k) (Y k)
def controls (X Z : ℕ → V m) :=
  ∃ C : ℝ, 0 < C ∧ ∀ k, Q (Z (k+1)) ≤ C*(Q (X k)+Q (X (k+1)))
def bounded (X : ℕ → V m) := ∃ L, ∀ k, Q (X k) ≤ L
def vanishes (X : ℕ → V m) := ∀ ε : ℝ, 0 < ε → ∃ j, ∀ k, j ≤ k → Q (X k) < ε

theorem majorizes (hm : Moves n X Y) (hn : ∀ k, 1 ≤ n k) (r : ℝ) :
    controls X (readout r X Y) := by
  refine ⟨2+4*r^2,by positivity,fun k => ?_⟩
  have ht : n k • Y (k+1) = X k-X (k+1) := by
    rw [hm k,advance,sub_sub_cancel]
  have h1 : Q (Y (k+1)) ≤ Q (X k-X (k+1)) := by
    rw [← ht,norm_scale]
    exact le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [hn k])
  have h2 := norm_nonneg (X k+X (k+1))
  rw [norm_add] at h2
  rw [norm_sub] at h1
  have h3 := Contrast.sum_norm (X (k+1)) (r • Y (k+1))
  rw [norm_scale] at h3
  unfold readout sample
  have h4 : Q (Y (k+1)) ≤ 2*(Q (X k)+Q (X (k+1))) := by linarith only [h1,h2]
  linarith only [h3,mul_le_mul_of_nonneg_left h4 (sq_nonneg r),norm_nonneg (X k)]

theorem gain_bound {s d : V m} (hp : 0 < p) (hd : Passive p s d) :
    p^2*Q d ≤ Q s := by
  unfold Passive at hd
  have h := norm_nonneg (s-p • d)
  rw [norm_sub,norm_scale,dot_scaleR] at h
  linarith only [h,mul_le_mul_of_nonneg_left hd hp.le]

theorem recovers (hp : 0 < p)
    (hd : ∀ k, Passive p (sample r (X k) (Y k)) (Y (k+1))) :
    controls (readout r X Y) X := by
  refine ⟨(2*p^2+2*r^2)/p^2,by positivity,fun k => ?_⟩
  have h1 := Contrast.sum_norm (sample r (X (k+1)) (Y (k+1))) ((-r) • Y (k+1))
  have he : sample r (X (k+1)) (Y (k+1)) + (-r) • Y (k+1) = X (k+1) := by
    simp [sample]
  rw [he,norm_scale,neg_sq] at h1
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hp)]
  unfold readout
  have h2 := mul_le_mul_of_nonneg_left (gain_bound hp (hd k)) (sq_nonneg r)
  have h3 := mul_nonneg (sq_nonneg p) (norm_nonneg (sample r (X k) (Y k)))
  have h4 := mul_nonneg (sq_nonneg r) (norm_nonneg (sample r (X (k+1)) (Y (k+1))))
  linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg p),h2,h3,h4]

theorem bounded_of (h : controls X Y) (hx : bounded X) : bounded Y := by
  obtain ⟨C,hc,hb⟩ := h
  obtain ⟨L,hl⟩ := hx
  refine ⟨max (Q (Y 0)) (C*(L+L)),?_⟩
  rintro (_|k)
  · exact le_max_left _ _
  exact (hb k).trans ((mul_le_mul_of_nonneg_left (add_le_add (hl k) (hl (k+1))) hc.le).trans
    (le_max_right _ _))

theorem vanishes_of (h : controls X Y) (hx : vanishes X) : vanishes Y := by
  obtain ⟨C,hc,hb⟩ := h
  intro ε hε
  obtain ⟨j,hj⟩ := hx (ε/(2*C)) (by positivity)
  refine ⟨j+1,?_⟩
  rintro (_|k) hk
  · omega
  have ha := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp (hj k (by omega))
  have hd := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp (hj (k+1) (by omega))
  linarith only [ha,hd,hb k]

theorem equivalent (hm : Moves n X Y) (hn : ∀ k, 1 ≤ n k) (hp : 0 < p)
    (hd : ∀ k, Passive p (sample r (X k) (Y k)) (Y (k+1))) :
    (bounded X ↔ bounded (readout r X Y)) ∧ (vanishes X ↔ vanishes (readout r X Y)) := by
  have hs := majorizes hm hn r
  have hr := recovers hp hd
  exact ⟨⟨bounded_of hs,bounded_of hr⟩,⟨vanishes_of hs,vanishes_of hr⟩⟩

theorem fluid_identity (M F : ℝ) (w u : V m) :
    (M+F) • u = Stages.momentum M F w u - M • (w-u) := by
  funext i
  simp [Stages.momentum]
  ring

end Impulse.Observables
