module

public import Excision.Vaidya

/-! Radial null directions and the sign convention for the inner boundary. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

def metricV (x dv dr : ℝ) := -(1-x)*dv^2+2*dv*dr
def metricT (x dt dr : ℝ) := -(1-x)*dt^2+2*x*dt*dr+(1+x)*dr^2

def outgoing (x : ℝ) := (1-x)/(1+x)
def lapse (x : ℝ) := 1/Real.sqrt (1+x)
def shift (x : ℝ) := x/(1+x)
def char (x u : ℝ) := (1+u)*Real.sqrt (1+x)-2/Real.sqrt (1+x)
def speed (F : ℝ → ℝ) (t E u : ℝ) := char (F (t+E)/E) u

variable {x u v : ℝ}

theorem sliced_metric (x dt dr : ℝ) : metricV x (dt+dr) dr = metricT x dt dr := by
  unfold metricV metricT
  ring

theorem radial_null (x v : ℝ) :
    metricT x 1 v = (v+1)*((1+x)*v-(1-x)) := by
  unfold metricT
  ring

theorem null_speeds (hx : 0 < x) :
    metricT x 1 v = 0 ↔ v = -1 ∨ v = outgoing x := by
  rw [radial_null,mul_eq_zero,outgoing,eq_div_iff (by linarith : 1+x ≠ 0)]
  constructor <;> rintro (z|z)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

theorem ordered_speeds (hx : 0 < x) : -1 < outgoing x := by
  exact (lt_div_iff₀ (by linarith : 0 < 1+x)).mpr (by linarith)

theorem metric_3plus1 (hx : 0 < x) (dt dr : ℝ) :
    metricT x dt dr = -(lapse x)^2*dt^2 + (1+x)*(dr+shift x*dt)^2 := by
  have z : 0 < 1+x := by linarith
  unfold lapse shift metricT
  rw [div_pow,Real.sq_sqrt z.le]
  field_simp
  ring

theorem normal_form (hx : 0 < x) (u : ℝ) :
    -lapse x + (shift x+u)*Real.sqrt (1+x) = char x u := by
  have z : 0 < 1+x := by linarith
  have h := Real.sqrt_pos.mpr z
  have e := Real.sq_sqrt z.le
  unfold lapse shift char
  field_simp
  rw [e]
  ring

theorem relative_ray (hx : 0 < x) (u : ℝ) :
    char x u = Real.sqrt (1+x)*(u-outgoing x) := by
  have z : 0 < 1+x := by linarith
  have h := Real.sqrt_pos.mpr z
  have e := Real.sq_sqrt z.le
  unfold char outgoing
  field_simp
  rw [e]
  ring

theorem leaves_grid (hx : 0 < x) (h : 0 < char x u) (q : metricT x 1 v = 0) :
    v < u := by
  rw [relative_ray hx u] at h
  have z := sub_pos.mp (pos_of_mul_pos_right h (Real.sqrt_nonneg _))
  rcases (null_speeds hx).mp q with rfl|rfl
  · exact (ordered_speeds hx).trans z
  · exact z

theorem char_mono {z : ℝ} (hx : 0 < x) (l : x ≤ z) (u0 : 0 ≤ u) :
    char x 0 ≤ char z u := by
  have p : 0 < 1+x := by linarith
  have q := Real.sqrt_pos.mpr p
  have k := Real.sqrt_le_sqrt (show 1+x ≤ 1+z by linarith)
  have a := mul_nonneg u0 (q.le.trans k)
  have b := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) q k
  unfold char
  linarith only [a,b,k]

theorem static_margin (h : 1 < x) : 0 < char x 0 := by
  have z : 0 < 1+x := by linarith
  rw [char,sub_pos,div_lt_iff₀ (Real.sqrt_pos.mpr z)]
  linarith [Real.sq_sqrt z.le]

end Excision
