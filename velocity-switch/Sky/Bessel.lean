module

public import Sky.Series
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Identification with the derivative of the spherical Bessel power series near the test frequency. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

def besselCoef (m n : ℕ) := (-1:ℝ)^n / (oddProd m * (rise m n : ℝ))
def besselTerm (m n : ℕ) (x : ℝ) := besselCoef m n * x^(m+2*n)
def dTerm (m n : ℕ) (x : ℝ) :=
  besselCoef m n * ((↑(m+2*n):ℝ)*x^(m+2*n-1))
def spherical (m : ℕ) (x : ℝ) := ∑' n, besselTerm m n x
def dSeries (m : ℕ) (x : ℝ) := ∑' n, dTerm m n x

def guard32 (m n : ℕ) :=
  (32:ℝ)^(m-1)/(oddProd m:ℝ) * (1024^n*(m+2*(n:ℝ))/(rise m n:ℝ))

abbrev band := Set.Ioo (-32:ℝ) 32

theorem major_nonneg (m n : ℕ) : 0 ≤ guard32 m n := by unfold guard32; positivity

theorem major_ratio (m : ℕ) (v : 64 ≤ n) :
    guard32 m (n+1) ≤ (1/2:ℝ)*guard32 m n := by
  unfold guard32
  rw [mul_left_comm (1/2:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [rise]
  have p : 0 < (rise m n : ℝ) := by exact_mod_cast rise_pos m n
  have k : 0 < (factor m n : ℝ) := by exact_mod_cast factor_pos m n
  have a : (64:ℝ) ≤ n := by exact_mod_cast v
  have t : (4096:ℝ) ≤ factor m n := by
    unfold factor
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have z : 0 ≤ (m:ℝ)+2*n := by positivity
  rw [pow_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp
  linarith only [a,mul_le_mul_of_nonneg_right t z,Nat.cast_nonneg (α := ℝ) m]

theorem major_summable (m : ℕ) : Summable (guard32 m) := by
  refine summable_of_ratio_norm_eventually_le (by norm_num : (1/2:ℝ)<1)
    (Filter.eventually_atTop.2 ⟨64,fun i hi => ?_⟩)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (major_nonneg _ _),
    abs_of_nonneg (major_nonneg _ _)]
  exact major_ratio m hi

theorem d_bound (p : 1 ≤ m) (n : ℕ) (x : ℝ) (hx : x ∈ band) :
    ‖dTerm m n x‖ ≤ guard32 m n := by
  have k : |x| ≤ 32 := (abs_lt.mpr hx).le
  rw [dTerm,besselCoef,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_nonneg (by positivity : 0 ≤ oddProd m*(rise m n:ℝ)),
    abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_pow]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) k _) (Nat.cast_nonneg _))
    (by positivity)).trans_eq ?_
  rw [show m+2*n-1=m-1+2*n by omega,pow_add,pow_mul]
  unfold guard32
  push_cast
  rw [show (32:ℝ)^2=1024 by norm_num]
  ring

theorem differential (p : 1 ≤ m) (v : x ∈ band) :
    HasDerivAt (spherical m) (dSeries m x) x := by
  refine hasDerivAt_tsum_of_isPreconnected (g := besselTerm m) (g' := dTerm m)
    (major_summable m) isOpen_Ioo isPreconnected_Ioo (fun n y _ =>
      (hasDerivAt_pow (m+2*n) y).const_mul _) (d_bound p)
    (show (0:ℝ) ∈ band by norm_num [band]) ?_ v
  have e : (fun n => besselTerm m n 0) = (fun _ : ℕ => (0:ℝ)) := by
    funext n
    simp [besselTerm,zero_pow (by omega : m+2*n ≠ 0)]
  rw [e]
  exact summable_zero

theorem d_cont (p : 1 ≤ m) : ContinuousOn (dSeries m) band :=
  continuousOn_tsum (f := dTerm m)
    (fun _ => continuousOn_const.mul (continuousOn_const.mul (continuousOn_id.pow _)))
    (major_summable m) (d_bound p)

theorem d_at (p : 1 ≤ m) : dSeries m 28 = amplitude m := by
  rw [amplitude,← tsum_mul_left,dSeries]
  apply tsum_congr
  intro n
  rw [dTerm,besselCoef,atom,show m+2*n-1 = m-1+2*n by omega,pow_add,pow_mul,
    show (-784:ℝ) = -1*28^2 by norm_num,mul_pow]
  push_cast
  ring

theorem spherical_derivative (p : 1 ≤ m) : HasDerivAt (spherical m) (amplitude m) 28 := by
  rw [← d_at p]
  exact differential p (by norm_num [band])

end Sky
