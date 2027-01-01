module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Continuous densities on the unit ball, normalized at the resolved edge. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

abbrev unit := Set.Icc (0:ℝ) 1

structure Profile (L : ℝ) (f : ℝ → ℝ) : Prop where
  valid : 1 ≤ L
  continuous : ContinuousOn f unit
  edge : f 1 = 1
  ceiling : ∀ x ∈ unit, f x ≤ L^2
  decreasing : AntitoneOn f unit
  slope : MonotoneOn (fun x => x^2*f x) unit

theorem zero_unit : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩
theorem one_unit : (1:ℝ) ∈ unit := ⟨zero_le_one,le_rfl⟩

theorem Profile.pos (p : Profile L f) : 0 < L := lt_of_lt_of_le zero_lt_one p.valid

theorem Profile.floor (p : Profile L f) (r : x ∈ unit) : 1 ≤ f x :=
  p.edge ▸ p.decreasing r one_unit r.2

theorem Profile.radial (p : Profile L f) (r : x ∈ unit) : x^2*f x ≤ 1 := by
  have l : x^2*f x ≤ 1^2*f 1 := p.slope r one_unit r.2
  simpa [p.edge] using l

theorem Profile.wing (p : Profile L f) (r : x ∈ unit) (a : 0 < x) : f x ≤ 1/x^2 :=
  (le_div_iff₀ (by positivity : 0 < x^2)).mpr (by rw [mul_comm]; exact p.radial r)

theorem Profile.crossing (p : Profile L f) (hb : b ∈ unit) :
    ∃ t ∈ unit, t^2*f t = b^2 := by
  have c : ContinuousOn (fun x => x^2*f x) unit :=
    (continuousOn_id.pow 2).mul p.continuous
  have l : b^2 ∈ Set.Icc ((0:ℝ)^2*f 0) (1^2*f 1) := by
    rw [p.edge,one_pow,one_mul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]
    exact ⟨sq_nonneg _,pow_le_one₀ hb.1 hb.2⟩
  exact intermediate_value_Icc zero_le_one c l

theorem cap_positive (p : 1 ≤ L) : 0 < L := zero_lt_one.trans_le p

theorem cap_at_least (p : 1 ≤ L) : 1 ≤ L^2 := one_le_pow₀ p

theorem flat (p : 1 ≤ L) : Profile L (fun _ => 1) := by
  refine ⟨p,continuousOn_const,rfl,fun _ _ => cap_at_least p,fun _ _ _ _ _ => le_rfl,?_⟩
  intro x hx y _ l
  simpa using pow_le_pow_left₀ hx.1 l 2

end Halo
