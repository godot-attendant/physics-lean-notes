module

public import Halo.Kernel
public import Halo.Range

/-! Perspective bias is absolutely bounded at fixed mass, uniformly in the density cap. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

def yshell (f : ℝ → ℝ) (x : ℝ) := x^2*f x
def delta (u f : ℝ → ℝ) (x : ℝ) := 3*x^2*(f x)^2*(u x-1)
def oneW (_ : ℝ) : ℝ := 1
def bias (u : ℝ) (f : ℝ → ℝ) := first oneW (delta (fun x => omega (u*x)) f)
def distortion (u : ℝ) := u^2/(1-u^2)

theorem flatW : Response oneW := ⟨continuousOn_const,fun _ _ => zero_le_one⟩

theorem cont_y (p : Profile L f) : ContinuousOn (yshell f) unit :=
  (continuousOn_id.pow 2).mul p.continuous

theorem mean_y (f : ℝ → ℝ) : first oneW (yshell f) = mass f/3 := by
  have k : mass f = first oneW (fun x => 3*yshell f x) := by
    unfold mass first
    apply intervalIntegral.integral_congr
    intro x _
    simp only [shell,yshell,oneW]
    ring
  rw [k,first_scale]
  ring

theorem first_const (t : ℝ) : first oneW (fun _ => t) = t := by simp [first,oneW]

theorem delta_cont (j : Exterior u) (p : Profile L f) :
    ContinuousOn (delta (fun x => omega (u*x)) f) unit := by
  have c : ContinuousOn (fun x => omega (u*x)) unit := by
    apply ((perspective_cont j).div_const 3).congr
    intro x _
    simp only [perspective]
    ring
  exact ((continuousOn_const.mul (continuousOn_id.pow 2)).mul
    (p.continuous.pow 2)).mul (c.sub continuousOn_const)

theorem bias_decomp (j : Exterior u) (p : Profile L f) :
    second (detector u) f = light f+bias u f := by
  let B := fun x => 3*x^2*(f x)^2
  have c : ContinuousOn B unit :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).mul (p.continuous.pow 2)
  have k : light f = first oneW B := by simp [light,second,first,B,shell,oneW]
  rw [k,bias,← first_add flatW c (delta_cont j p)]
  unfold second first
  apply intervalIntegral.integral_congr
  intro x _
  simp only [detector,radial,perspective,B,oneW,delta]
  ring

theorem local_bias (j : Exterior u) (p : Profile L f) (hx : x ∈ unit) :
    u^2*(yshell f x)^2 ≤ delta (fun x => omega (u*x)) f x ∧
    delta (fun x => omega (u*x)) f x ≤ distortion u*yshell f x := by
  have z := j.child hx
  have t := omega_control z
  have a : (u*x)^2 ≤ u^2 :=
    pow_le_pow_left₀ z.1 (mul_le_of_le_one_right j.1 hx.2) 2
  have k := div_le_div_of_nonneg_left (sq_nonneg (u*x))
    (sub_pos.mpr j.square) (sub_le_sub_left a 1)
  have v : 0 ≤ 3*x^2*(f x)^2 := by positivity
  constructor
  · unfold delta yshell
    linarith only [mul_le_mul_of_nonneg_left t.1 v]
  · have q : omega (u*x) ≤ 1+(u*x)^2/(1-u^2)/3 :=
      t.2.trans (add_le_add_right (div_le_div_of_nonneg_right k (by norm_num : (0:ℝ) ≤ 3)) _)
    have e : delta (fun x => omega (u*x)) f x ≤ distortion u*(yshell f x)^2 := by
      unfold delta distortion yshell
      rw [div_eq_mul_inv _ (1-u^2)] at q ⊢
      linarith only [mul_le_mul_of_nonneg_left q v]
    have m : 0 ≤ yshell f x := mul_nonneg (sq_nonneg _) (zero_le_one.trans (p.floor hx))
    have n : 0 ≤ distortion u := div_nonneg (sq_nonneg _) (sub_nonneg.mpr j.square.le)
    exact e.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one m (p.radial hx)
      (show (2:ℕ) ≠ 0 by decide)) n)

theorem bias_upper (j : Exterior u) (p : Profile L f) :
    bias u f ≤ distortion u*(mass f/3) := by
  rw [← mean_y,← first_scale]
  exact first_mono flatW (delta_cont j p) ((cont_y p).const_mul _) (fun _ hx => (local_bias j p hx).2)

theorem bias_lower (j : Exterior u) (p : Profile L f) :
    u^2*(mass f/3)^2 ≤ bias u f := by
  let v := mass f/3
  have a : ContinuousOn (fun x => 2*u^2*v*yshell f x) unit := (cont_y p).const_mul _
  have b : ContinuousOn (fun _ : ℝ => u^2*v^2) unit := continuousOn_const
  have c : ContinuousOn (fun x => delta (fun x => omega (u*x)) f x+u^2*v^2) unit :=
    (delta_cont j p).add b
  have h : first oneW (fun x => 2*u^2*v*yshell f x) ≤
      first oneW (fun x => delta (fun x => omega (u*x)) f x+u^2*v^2) := by
    apply first_mono flatW a c
    intro x hx
    linarith only [(local_bias j p hx).1,sq_nonneg (u*(yshell f x-v))]
  rw [first_scale,mean_y,first_add flatW (delta_cont j p) b,first_const] at h
  unfold v at h
  unfold bias
  linarith only [h]

end Halo
