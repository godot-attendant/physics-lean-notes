module

public import Excision.Flow

/-! Monopole normalization and the exact comoving speed at a radial boundary. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

def rawError (S Sd L Ld G Y : ℝ) := Sd*(L-G/Y)/S-Ld
def weighted (H E h u : ℝ) := u - E*h/H

variable {H h u x Y K G δ : ℝ}

theorem relative_error (hH : 0 < H) (hK : 0 < K) (hY : 0 < Y) (G E h u : ℝ) :
    Y * rawError (K*H) (K*h) ((G-E)/Y) (-u/Y) G Y = weighted H E h u := by
  unfold rawError weighted
  field_simp
  ring

theorem comoving (x H E h u : ℝ) :
    char x u - weighted H E h u * Real.sqrt (1+x) = char x (E*h/H) := by
  unfold char weighted
  ring

theorem comoving_positive {F J : ℝ → ℝ} (a : Trend (influx p.rate) F)
    (q : linked F J) (e : 0 < E) (b : E ≤ p.hi*J t) (h0 : 0 ≤ h) (u : ℝ) :
    margin p ≤ speed F t E u - weighted (J t) E h u * Real.sqrt (1+F (t+E)/E) := by
  have hJ : 0 < J t := by rw [← q t]; exact a.positive _
  rw [speed,comoving]
  exact (flow_bound a q e b (div_nonneg (mul_nonneg e.le h0) hJ.le)).2

theorem never_trigger (hH : 0 < H) (hK : 0 < K) (hY : 0 < Y)
    (a : |weighted H E h u| ≤ Y*δ) (G : ℝ) :
    |rawError (K*H) (K*h) ((G-E)/Y) (-u/Y) G Y| ≤ δ := by
  apply le_of_mul_le_mul_left _ hY
  rw [← relative_error hH hK hY G E h u,abs_mul,abs_of_pos hY] at a
  exact a

end Excision
