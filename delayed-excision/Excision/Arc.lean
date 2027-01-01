module

public import Excision.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-! Two rate bounds for the normalized horizon and their consequences on a smooth arc. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

variable {k g x a b z : ℝ} {h : ℝ → ℝ} {forward : Prop}


structure Arc (k g : ℝ) (forward : Prop) (h : ℝ → ℝ) (T : ℝ) : Prop where
  duration : 0 ≤ T
  positive : ∀ x ∈ Set.Icc 0 T, 0 < h x
  continuous : ContinuousOn h (Set.Icc 0 T)
  slope : ∀ x ∈ Set.Ioo 0 T, ∃ v : ℝ, HasDerivAt h v x ∧ v ≤ g ∧ v ≤ k*h x ∧
    (forward → 0 ≤ v)

theorem linear_estimate (l : a ≤ b) (c : ContinuousOn h (Set.Icc a b))
    (q : ∀ x ∈ Set.Ioo a b, ∃ v : ℝ, HasDerivAt h v x ∧ v ≤ g) :
    h b-h a ≤ g*(b-a) := by
  let f := fun t => h t-g*t
  have u : ContinuousOn f (Set.Icc a b) := c.sub (continuousOn_const.mul continuousOn_id)
  have w (x) (hx : x ∈ interior (Set.Icc a b)) :
      ∃ v : ℝ, HasDerivAt f v x ∧ v ≤ 0 := by
    rw [interior_Icc] at hx
    obtain ⟨v,d,r⟩ := q x hx
    exact ⟨_,d.sub ((hasDerivAt_id' x).const_mul g),by linarith⟩
  have m := antitoneOn_of_deriv_nonpos (convex_Icc a b) u
    (fun x hx => (w x hx).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun x hx => (w x hx).choose_spec.1.deriv.symm ▸ (w x hx).choose_spec.2)
  have j := m (Set.left_mem_Icc.mpr l) (Set.right_mem_Icc.mpr l) l
  unfold f at j
  linarith

theorem arc_estimates (q : Arc k g forward h T)
    (l : 0 ≤ a) (m : a ≤ b) (u : b ≤ T) :
    h b-h a ≤ g*(b-a) ∧ Real.log (h b)-Real.log (h a) ≤ k*(b-a) := by
  have c := q.continuous.mono (Set.Icc_subset_Icc l u)
  have s (x) (hx : x ∈ Set.Ioo a b) : x ∈ Set.Ioo 0 T :=
    ⟨l.trans_lt hx.1,hx.2.trans_le u⟩
  constructor
  · apply linear_estimate m c
    intro x hx
    obtain ⟨v,d,z,_⟩ := q.slope x (s x hx)
    exact ⟨v,d,z⟩
  · apply linear_estimate (h := fun x => Real.log (h x)) m
    · exact c.log (fun x hx => (q.positive _ (Set.Icc_subset_Icc l u hx)).ne')
    intro x hx
    have hp := q.positive _ (Set.Ioo_subset_Icc_self (s x hx))
    obtain ⟨v,d,_,z,_⟩ := q.slope x (s x hx)
    exact ⟨_,d.log hp.ne',(div_le_iff₀ hp).mpr z⟩

end Excision
