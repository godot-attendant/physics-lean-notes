module

public import Sky.Bessel
public import Sky.Witness
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A nonzero frequency interval for the actual derivative kernel and continuous band powers. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

def oneLine (x : ℝ) (i : ℕ) := (2*i+1:ℝ)*(deriv (spherical i) x)^2

def testLine (x : ℝ) :=
  signal (angular (oneLine x) 200) (angular (oneLine x) 20) boundary squaredHeight 1

theorem oneLine_cont (p : 1 ≤ i) : ContinuousOn (fun x => oneLine x i) band := by
  have v : ContinuousOn (deriv (spherical i)) band :=
    (d_cont p).congr (fun _ hx => (differential p hx).deriv)
  exact continuousOn_const.mul (v.pow 2)

theorem testLine_cont : ContinuousOn testLine band := by
  have e : testLine = fun x => ∑ i ∈ Finset.range 200,
      oneLine x (i+1) * modeResponse 20 boundary squaredHeight (i+1) :=
    funext fun x => split_sum (oneLine x) (by decide : (20:ℕ) ≤ 200) _ _
  rw [e]
  exact continuousOn_finsetSum _ (fun _ _ => (oneLine_cont (by omega)).mul continuousOn_const)

theorem testLine_negative : testLine 28 < -219/10000 := by
  have v (n : ℕ) : angular (oneLine 28) n = angular shellWeight n := by
    funext t
    apply Finset.sum_congr rfl
    intro i _
    rw [oneLine,shellWeight,(spherical_derivative (by omega : 1 ≤ i+1)).deriv]
  rw [testLine,v,v]
  exact verified_signal

theorem open_test :
    ∃ δ > (0:ℝ), ∀ y, |y-28| < δ → y ∈ band ∧ testLine y < -21/1000 := by
  have q : band ∈ nhds (28:ℝ) := isOpen_Ioo.mem_nhds (by norm_num [band])
  have v := (testLine_cont.continuousAt q).eventually_lt
    (continuousAt_const (y := (-21/1000:ℝ))) (by linarith only [testLine_negative])
  obtain ⟨δ,z,hw⟩ := Metric.eventually_nhds_iff.mp ((Filter.eventually_mem_set.mpr q).and v)
  exact ⟨δ,z,fun y h => hw (by rwa [Real.dist_eq])⟩

theorem broadband :
    ∃ δ > (0:ℝ), ∀ a b : ℝ, a ≤ b → 28-δ < a → b < 28+δ →
    ∀ w : ℝ → ℝ, ContinuousOn w (Set.Icc a b) → (∀ x ∈ Set.Icc a b, 0 ≤ w x) →
    (∫ x in a..b, testLine x * w x) ≤ (-21/1000)*(∫ x in a..b, w x) := by
  obtain ⟨δ,z,p⟩ := open_test
  refine ⟨δ,z,?_⟩
  intro a b ab ha hb w cw nw
  have v (x : ℝ) (h : x ∈ Set.Icc a b) : x ∈ band ∧ testLine x < -21/1000 :=
    p x (abs_lt.mpr ⟨by linarith only [h.1,ha],by linarith only [h.2,hb]⟩)
  have ct := testLine_cont.mono (show Set.Icc a b ⊆ band from fun x h => (v x h).1)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on ab ((ct.mul cw).intervalIntegrable_of_Icc ab)
    ((continuousOn_const.mul cw).intervalIntegrable_of_Icc ab)
    (fun x h => mul_le_mul_of_nonneg_right (v x h).2.le (nw x h))

end Sky
