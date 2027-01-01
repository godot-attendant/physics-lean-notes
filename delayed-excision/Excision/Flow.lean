module

public import Excision.Rays
public import Excision.Strategy

/-! A positive state-independent characteristic margin for the constructed schedule. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

def floorRatio (p : Limits) := influx p.rate + (1-influx p.rate)/p.hi
def margin (p : Limits) := char (floorRatio p) 0

variable {F H : ℝ → ℝ} {u : ℝ}

theorem floor_gt (p : Limits) : 1 < floorRatio p := by
  have c := (influx_range p.growing.le).2
  rw [floorRatio, ← sub_lt_iff_lt_add']
  apply (lt_div_iff₀ (hi_pos p)).mpr
  nlinarith [p.interior]

theorem strict_margin (p : Limits) : 0 < margin p := static_margin (floor_gt p)

theorem mass_lower (a : Trend (influx p.rate) F) (q : linked F H)
    (h : E ≤ H t) : H t-influx p.rate*(H t-E) ≤ F (t+E) := by
  have b := a.rise (t+E) (t+H t) (by linarith)
  rw [q t] at b
  linarith only [b]

theorem trapped (a : Trend (influx p.rate) F) (q : linked F H) (e : 0 < E)
    (h : E ≤ p.hi*H t) : floorRatio p ≤ F (t+E)/E := by
  have r : 0 < H t := by rw [← q t]; exact a.positive _
  have b : E ≤ H t := by nlinarith [p.interior]
  have l := mass_lower a q b
  have k : E/p.hi ≤ H t := (div_le_iff₀ (hi_pos p)).mpr (by linarith only [h])
  have c := mul_le_mul_of_nonneg_left k (sub_nonneg.mpr (influx_range p.growing.le).2.le)
  rw [floorRatio,le_div_iff₀ e,add_mul,div_mul_eq_mul_div]
  rw [← mul_div_assoc] at c
  linarith only [c,l]

theorem flow_bound (a : Trend (influx p.rate) F) (q : linked F H) (e : 0 < E)
    (h : E ≤ p.hi*H t) (u0 : 0 ≤ u) :
    0 < margin p ∧ margin p ≤ speed F t E u := by
  exact ⟨strict_margin p,char_mono (by linarith [floor_gt p]) (trapped a q e h) u0⟩

theorem guard_outflow (h : ready p R E) (hd : 0 < d)
    (z : guards p R d (segment p R E d)) (a : Trend (influx p.rate) F)
    (q : linked F H) (hh : compatible p R H) (ht : 0 ≤ t) (l : t ≤ d) :
    0 < margin p ∧ margin p ≤ speed F (p.lag+t) (segment p R E d t) (velocity p R E d) := by
  obtain ⟨b,c⟩ := z H hh t ht l
  have g := (mul_pos p.positive (hh.1.positive _)).trans_le b
  exact flow_bound a q g c (velocity_bounds h hd).1

theorem outgoing_test (a : Trend (influx p.rate) F) (q : linked F H)
    (e : 0 < E) (h : E ≤ p.hi*H t) (u0 : 0 ≤ u)
    (k : metricT (F (t+E)/E) 1 s = 0) : s < u := by
  obtain ⟨i,j⟩ := flow_bound a q e h u0
  exact leaves_grid (div_pos (a.positive _) e) (i.trans_le j) k

end Excision
