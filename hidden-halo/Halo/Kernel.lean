module

public import Halo.Weighted
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A nonsingular integral representation of the inverse-square flux weight. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

def Exterior (u : ℝ) : Prop := 0 ≤ u ∧ u < 1

def kernel (z t : ℝ) := 1/(1-z^2*t^2)

def omega (z : ℝ) := ∫ t in (0:ℝ)..1, kernel z t

def perspective (u x : ℝ) := 3*omega (u*x)
def detector (u : ℝ) := radial (perspective u)

theorem Exterior.child (p : Exterior u) (hx : x ∈ unit) : Exterior (u*x) :=
  ⟨mul_nonneg p.1 hx.1,(mul_le_of_le_one_right p.1 hx.2).trans_lt p.2⟩

theorem Exterior.square (p : Exterior u) : u^2 < 1 := by
  simpa using pow_lt_pow_left₀ p.2 p.1 (show (2:ℕ) ≠ 0 by decide)

theorem kernel_denom (p : Exterior z) (h : t^2 ≤ 1) : 0 < 1-z^2*t^2 :=
  sub_pos.mpr ((mul_le_of_le_one_right (sq_nonneg _) h).trans_lt p.square)

theorem kernel_cont (p : Exterior z) : ContinuousOn (kernel z) unit :=
  continuousOn_const.div
    (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2)))
    (fun _ h => (kernel_denom p (pow_le_one₀ h.1 h.2)).ne')

theorem perspective_cont (p : Exterior u) : ContinuousOn (perspective u) unit := by
  let F := fun x t : ℝ => 1/(1-min ((u*x)^2*t^2) (u^2))
  have a : Continuous (Function.uncurry F) := by
    have k : Continuous (fun z : ℝ × ℝ => (u*z.1)^2*z.2^2) :=
      ((continuous_fst.const_mul u).pow 2).mul (continuous_snd.pow 2)
    exact continuous_const.div (continuous_const.sub (k.inf continuous_const))
      (fun _ => (sub_pos.mpr ((min_le_right _ _).trans_lt p.square)).ne')
  have b := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := MeasureTheory.volume) a 0 1
  apply ((b.const_mul 3).continuousOn).congr
  intro x hx
  apply congrArg ((3:ℝ) * ·)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  have v : (u*x)^2*t^2 ≤ u^2 :=
    (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans
      (pow_le_pow_left₀ (p.child hx).1 (mul_le_of_le_one_right p.1 hx.2) 2)
  simp only [kernel,F,min_eq_left v]

theorem omega_zero : omega 0 = 1 := by
  simp [omega,kernel]

theorem integrate_simple (z : ℝ) :
    (∫ t in (0:ℝ)..1, (1+z*t^2)) = 1+z/3 := by
  rw [intervalIntegral.integral_add (intervalIntegrable_const)
    (ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (show ContinuousOn (fun t => z*t^2) unit from continuousOn_const.mul (continuousOn_id.pow 2))),
    intervalIntegral.integral_const_mul,integral_pow,intervalIntegral.integral_const]
  norm_num
  ring

theorem omega_control (p : Exterior z) :
    1+z^2/3 ≤ omega z ∧ omega z ≤ 1+z^2/(1-z^2)/3 := by
  have c := (kernel_cont p).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
  have simple (v : ℝ) : ContinuousOn (fun t => 1+v*t^2) unit :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2))
  constructor
  · rw [← integrate_simple]
    apply intervalIntegral.integral_mono_on zero_le_one
      ((simple _).intervalIntegrable_of_Icc zero_le_one) c
    intro t ht
    have v := kernel_denom p (pow_le_one₀ ht.1 ht.2)
    change 1+z^2*t^2 ≤ 1/(1-z^2*t^2)
    rw [le_div_iff₀ v]
    linarith only [sq_nonneg (z^2*t^2)]
  · rw [← integrate_simple]
    apply intervalIntegral.integral_mono_on zero_le_one c
      ((simple _).intervalIntegrable_of_Icc zero_le_one)
    intro t ht
    have u := pow_le_one₀ ht.1 ht.2 (n := 2)
    have v := kernel_denom p u
    have w := sub_pos.mpr p.square
    change 1/(1-z^2*t^2) ≤ 1+z^2/(1-z^2)*t^2
    field_simp
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg (z^2)) (sq_nonneg t))
      (sub_nonneg.mpr u)]

theorem omega_floor (p : Exterior z) : 1 ≤ omega z :=
  (le_add_of_nonneg_right (by positivity : 0 ≤ z^2/3)).trans (omega_control p).1

theorem perspective_response (p : Exterior u) : Response (perspective u) :=
  ⟨perspective_cont p,fun _ hx => mul_nonneg (by norm_num)
    (zero_le_one.trans (omega_floor (p.child hx)))⟩

theorem detector_response (p : Exterior u) : Response (detector u) :=
  radial_response (perspective_response p)

end Halo
