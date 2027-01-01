module

public import Alloy.Square
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Local density overlap and a mean-value certificate for nonlinear embedding. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

open Set

def mixed (F : ℝ → ℝ) (x s t : ℝ) := F (x+s+t) - F (x+s) - F (x+t) + F x

theorem single_cell (a b c d x s t : ℝ) :
    mixed (fun u => a+b*u+c*u^2+d*u^3) x s t =
      s*t*(2*c+6*d*(x+(s+t)/2)) := by
  unfold mixed
  ring

theorem mixed_affine (F : ℝ → ℝ) (x s t a b : ℝ) :
    mixed (fun u => F u + a + b*u) x s t = mixed F x s t := by
  unfold mixed
  ring

theorem mixed_zero (F : ℝ → ℝ) (x : ℝ) (h : s=0 ∨ t=0) : mixed F x s t=0 := by
  rcases h with h|h <;> rw [mixed,h] <;> simp

theorem mixed_control (F G : ℝ → ℝ) (x s t L : ℝ)
    (ha : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt F (G (x+s+u*t)) (x+s+u*t))
    (hb : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt F (G (x+u*t)) (x+u*t))
    (hg : ∀ u ∈ Ioo (0:ℝ) 1, |G (x+s+u*t) - G (x+u*t)| ≤ L*|s|) :
    |mixed F x s t| ≤ L*|s| * |t| := by
  let f := fun u : ℝ => F (x+s+u*t) - F (x+u*t)
  let g := fun u : ℝ => G (x+s+u*t)*t - G (x+u*t)*t
  have deriv (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : HasDerivAt f (g u) u := by
    have d : HasDerivAt (fun y => y*t) t u := by simpa using (hasDerivAt_id' u).mul_const t
    exact ((ha u hu).comp u (d.const_add (x+s))).sub ((hb u hu).comp u (d.const_add x))
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun y hy => (deriv y hy).continuousAt.continuousWithinAt)
    (fun y hy => deriv y (Ioo_subset_Icc_self hy))
  simp only [f,g,one_mul,zero_mul,add_zero,sub_zero,div_one] at e
  have eq : mixed F x s t=(G (x+s+u*t) - G (x+u*t))*t := by
    unfold mixed
    linarith only [e]
  rw [eq,abs_mul]
  exact mul_le_mul_of_nonneg_right (hg u hu) (abs_nonneg _)

theorem cluster_control {ι : Type*} (I : Finset ι) (F : ι → ℝ → ℝ) (x s t L : ι → ℝ)
    (h : ∀ i ∈ I, |mixed (F i) (x i) (s i) (t i)| ≤ L i*|s i| * |t i|) :
    |∑ i ∈ I, mixed (F i) (x i) (s i) (t i)| ≤ ∑ i ∈ I, L i*|s i| * |t i| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

end Alloy
