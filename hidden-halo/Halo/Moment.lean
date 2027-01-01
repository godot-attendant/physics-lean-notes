module

public import Halo.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Moment comparisons with a common linear tracer and a nonnegative radial response. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

open MeasureTheory

def first (W f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, W x*f x
def second (W f : ℝ → ℝ) := first W (fun x => (f x)^2)
def deviation (W f g : ℝ → ℝ) := second W (fun x => f x - g x)

structure Response (W : ℝ → ℝ) : Prop where
  continuous : ContinuousOn W unit
  nonneg : ∀ x ∈ unit, 0 ≤ W x

def shell (x : ℝ) := 3*x^2
def mass := first shell
def light := second shell

theorem volume_response : Response shell :=
  ⟨continuousOn_const.mul (continuousOn_id.pow 2),fun x _ => by unfold shell; positivity⟩

theorem integrable (r : Response W) (p : ContinuousOn f unit) :
    IntervalIntegrable (fun x => W x*f x) volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one (r.continuous.mul p)

theorem first_nonneg (r : Response W) (q : ∀ x ∈ unit, 0 ≤ f x) :
    0 ≤ first W f := by
  apply intervalIntegral.integral_nonneg zero_le_one
  exact fun x h => mul_nonneg (r.nonneg x h) (q x h)

theorem deviation_nn (r : Response W) (f g : ℝ → ℝ) : 0 ≤ deviation W f g :=
  first_nonneg r (fun _ _ => sq_nonneg _)

theorem first_mono (r : Response W) (p : ContinuousOn f unit) (q : ContinuousOn g unit)
    (l : ∀ x ∈ unit, f x ≤ g x) : first W f ≤ first W g :=
  intervalIntegral.integral_mono_on zero_le_one (integrable r p) (integrable r q)
    (fun x h => mul_le_mul_of_nonneg_left (l x h) (r.nonneg x h))

theorem first_add (r : Response W) (p : ContinuousOn f unit) (q : ContinuousOn g unit) :
    first W (fun x => f x+g x) = first W f + first W g := by
  simp only [first,mul_add]
  exact intervalIntegral.integral_add (integrable r p) (integrable r q)

theorem first_scale (W f : ℝ → ℝ) (t : ℝ) :
    first W (fun x => t*f x) = t*first W f := by
  unfold first
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  ring

theorem compared (r : Response W) (p : ContinuousOn f unit) (q : ContinuousOn g unit)
    (e : first W f = first W g)
    (z : ∀ x ∈ unit, 0 ≤ (f x-g x)*(g x-t)) :
    second W g + deviation W f g ≤ second W f := by
  have a : ContinuousOn (fun x => 2*t*f x) unit := continuousOn_const.mul p
  have b : ContinuousOn (fun x => 2*t*g x) unit := continuousOn_const.mul q
  have c : ContinuousOn (fun x => (g x)^2) unit := q.pow 2
  have d : ContinuousOn (fun x => (f x)^2) unit := p.pow 2
  have j : ContinuousOn (fun x => (f x-g x)^2) unit := (p.sub q).pow 2
  have cj : ContinuousOn (fun x => (g x)^2+(f x-g x)^2) unit := c.add j
  have l : first W (fun x => (g x)^2+(f x-g x)^2+2*t*f x) ≤
      first W (fun x => (f x)^2+2*t*g x) := by
    refine first_mono r ((c.add j).add a) (d.add b) ?_
    intro x hx
    linarith only [z x hx]
  rw [first_add r cj a, first_add r c j, first_add r d b,first_scale,first_scale,e] at l
  exact le_of_add_le_add_right l

end Halo
